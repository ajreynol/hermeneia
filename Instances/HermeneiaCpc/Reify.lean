import Lean
import Mathlib.Tactic.NormNum
import HermeneiaCpc.Reflect

/-!
# Reading a goal into `BForm`s, for any producer

The front half of the `telos` and `kairos` tactics. After `intros` (and, if the
goal is not `False`, `Classical.byContradiction`), every hypothesis that is a
proposition is read into a `BForm` (`Tm .prop`): `∧ ∨ ¬ → ↔ True False`,
`= ≠ < ≤ > ≥` on `Int` and `ℝ`, `+ - *` and negation on `Int` and `ℝ`, integer
literals, the cast `Int → ℝ`, and function symbols. Any other proposition is a
Boolean atom, any other integer or real term an atom of its sort. Atoms share
one index space, so a producer can name atom `i` `p{i}`, `x{i}` or `r{i}`
without clashes.

**Real numerals** are never unfolded by the kernel: a numeral `c` (`2`, `0.5`)
is an atom with the proved fact `c = ↑k`, or `c * ↑d = ↑n` for a fraction
(`norm_num`). Likewise `x / c` for a nonzero numeral `c` is an atom with
`x / c * c = x`, and a cast `ℕ → ℝ` an atom with `↑n = ↑(↑n : ℤ)`. Division by
anything else is a function symbol, so its value at zero is never assumed.

**Function symbols** are heads of any arity whose type is a non-dependent arrow
over `Prop`, `Int` and `Nat` arguments, ending in `Prop`, `Bool`, `Int` or
`Nat`. A `Nat` argument is passed as its integer cast and read back by
`Int.toNat`; a `Nat` result is cast to `Int`, with `0 ≤` as a fact; a `Bool`
result is a predicate through `= true`.

**Uninterpreted sorts.** Any other type `U : Type` (not a type class) met in
an equality or in a function symbol's signature is an uninterpreted sort:
its terms are atoms and applications, compared by `=` only. An `if` at such a
type is an atom with its two cases as facts.

**Quantifiers** are instantiated in Lean, never sent to a producer: `∃`
hypotheses are opened (a Skolem function under `∀`), a negated quantifier
becomes its dual, and each `∀` hypothesis or hint lemma (`telos [h, lemma]`)
is instantiated with the goal's terms — local constants, closed subterms of
the facts, `0`, `1`, `true`, `false`, `True`, `False` — for up to three
rounds, the producer tried after each. The instances are Lean proofs.

Nothing here is trusted: `refute`'s conclusion is checked by the kernel
against the hypotheses themselves (`AllHold` must unfold to them).
-/

open Lean Meta Elab Tactic

namespace Hermeneia.Cpc.Reflect

/-- The Lean type of a function symbol's argument. -/
inductive ArgKind where
  | prop
  | int
  | nat
  | real
  | usort (j : Nat)
deriving BEq, Inhabited

/-- The Lean type of a function symbol's result. -/
inductive ResKind where
  | prop
  | bool
  | int
  | nat
  | real
  | usort (j : Nat)
deriving BEq, Inhabited

def ArgKind.gs : ArgKind → GS
  | .prop => .prop
  | .int | .nat => .num .int
  | .real => .num .real
  | .usort j => .usort j

def ResKind.gs : ResKind → GS
  | .prop | .bool => .prop
  | .int | .nat => .num .int
  | .real => .num .real
  | .usort j => .usort j

structure Atoms where
  exprs : Array Expr := #[]
  sorts : Array GS := #[]
  /-- Proofs of facts about atoms, added when the atom is first met: `0 ≤ ↑n`
  for a natural number, the two branches of an `if`, division identities. Each
  is read like a hypothesis. -/
  facts : Array Expr := #[]
  /-- Function symbols: the head, its arguments' types and its result's. -/
  funcs : Array Expr := #[]
  funArgs : Array (Array ArgKind) := #[]
  funRes : Array ResKind := #[]
  /-- `Nat`-valued applications whose `0 ≤` fact has been added. -/
  natApps : Array Expr := #[]
  /-- Uninterpreted sorts: the Lean type of sort `j`, and a term of it. -/
  utys : Array Expr := #[]
  uwit : Array Expr := #[]

abbrev ReifyM := StateRefT Atoms MetaM

/-- The atom of `e`, and whether it is new. -/
def atomIdx' (e : Expr) (srt : GS) : ReifyM (Nat × Bool) := do
  let s ← get
  for h : i in [:s.exprs.size] do
    if s.sorts[i]! == srt then
      if s.exprs[i] == e then return (i, false)
      if ← withReducible (isDefEq s.exprs[i] e) then return (i, false)
  set { s with exprs := s.exprs.push e, sorts := s.sorts.push srt }
  return (s.exprs.size, true)

def atomIdx (e : Expr) (srt : GS) : ReifyM Nat := return (← atomIdx' e srt).1

def funIdx (g : Expr) (ks : Array ArgKind) (r : ResKind) : ReifyM Nat := do
  let s ← get
  for h : i in [:s.funcs.size] do
    if s.funRes[i]! == r && s.funArgs[i]! == ks then
      if s.funcs[i] == g then return i
      if ← withReducible (isDefEq s.funcs[i] g) then return i
  set { s with funcs := s.funcs.push g, funArgs := s.funArgs.push ks, funRes := s.funRes.push r }
  return s.funcs.size

/-- A type read as an uninterpreted sort: a closed type in `Type` that is not
a proposition, a function type, or one of the types the reader interprets. -/
def isUserTy (t : Expr) : MetaM Bool := do
  let t ← whnfR t
  if t.hasLooseBVars || t.hasMVar || t.isForall || t.isProp then return false
  if t.isConstOf ``Int || t.isConstOf ``Nat || t.isConstOf ``Real then return false
  -- an instance argument is not a term of the goal
  if (← isClass? t).isSome then return false
  match ← whnfR (← inferType t) with
  | .sort (.succ .zero) => return true
  | _ => return false

/-- The index of uninterpreted sort `ty`, registering it, with `wit` a term of
it. -/
def sortIdx (ty wit : Expr) : ReifyM Nat := do
  let s ← get
  for h : j in [:s.utys.size] do
    if s.utys[j] == ty then return j
    if ← withReducible (isDefEq s.utys[j] ty) then return j
  set { s with utys := s.utys.push ty, uwit := s.uwit.push wit }
  return s.utys.size

/-- A kind before its uninterpreted sort, if any, is registered. -/
inductive RawKind where
  | arg (k : ArgKind)
  | res (k : ResKind)
  | user (ty : Expr)

def argKind? (t : Expr) : MetaM (Option RawKind) := do
  let t ← whnfR t
  if t.isProp then return some (.arg .prop)
  if t.isConstOf ``Int then return some (.arg .int)
  if t.isConstOf ``Nat then return some (.arg .nat)
  if t.isConstOf ``Real then return some (.arg .real)
  if ← isUserTy t then return some (.user t)
  return none

def resKind? (t : Expr) : MetaM (Option RawKind) := do
  let t ← whnfR t
  if t.isProp then return some (.res .prop)
  if t.isConstOf ``Bool then return some (.res .bool)
  if t.isConstOf ``Int then return some (.res .int)
  if t.isConstOf ``Nat then return some (.res .nat)
  if t.isConstOf ``Real then return some (.res .real)
  if ← isUserTy t then return some (.user t)
  return none

/-- The argument kinds and result kind of a type that is `k` non-dependent
arrows. -/
def arrowKinds? (ty : Expr) (k : Nat) : MetaM (Option (Array RawKind × RawKind)) := do
  let mut t ← whnfR ty
  let mut ks := #[]
  for _ in [:k] do
    match t with
    | .forallE _ d b _ =>
      if b.hasLooseBVars then return none
      match ← argKind? d with
      | some a => ks := ks.push a; t ← whnfR b
      | none => return none
    | _ => return none
  match ← resKind? t with
  | some r => return some (ks, r)
  | none => return none

/-- `e` as a function symbol applied to as many arguments as possible, with a
result of one of the kinds `want`. -/
def appHead? (e : Expr) (want : List ResKind) :
    ReifyM (Option (Nat × Array ArgKind × ResKind × Array Expr)) := do
  let args := e.getAppArgs
  let fn := e.getAppFn
  for k' in [:args.size] do
    let k := args.size - k'
    let g := mkAppN fn (args.extract 0 (args.size - k))
    let ty ← try inferType g catch _ => continue
    match ← arrowKinds? ty k with
    | some (rks, rr) =>
      let r? : Option ResKind ← match rr with
        | .res r => pure (some r)
        | .user t => do pure (some (.usort (← sortIdx t e)))
        | .arg _ => pure none
      let some r := r? | continue
      unless want.contains r do continue
      let fargs := args.extract (args.size - k) args.size
      let mut ks := #[]
      for h : i in [:rks.size] do
        match rks[i] with
        | .arg a => ks := ks.push a
        | .user t => ks := ks.push (.usort (← sortIdx t fargs[i]!))
        | .res _ => pure ()
      return some (← funIdx g ks r, ks, r, fargs)
    | none => pure ()
  return none

/-- The uninterpreted sort of `ty`, if it is one, with `wit` a term of it. -/
def userSort? (ty wit : Expr) : ReifyM (Option Nat) := do
  if ← isUserTy ty then return some (← sortIdx (← whnfR ty) wit) else return none

def addFact (pf : Expr) : ReifyM Unit := modify fun s => { s with facts := s.facts.push pf }

/-- Truncated subtraction, as two cases over `Int`. -/
theorem natSub_cases (a b : Nat) :
    ((b : Int) ≤ (a : Int) ∧ ((a - b : Nat) : Int) = (a : Int) - (b : Int)) ∨
    ((a : Int) < (b : Int) ∧ ((a - b : Nat) : Int) = 0) := by omega

/-- Division by a positive constant, as `omega` reads it. -/
theorem divmod_facts (a k : Int) (hk : 0 < k) :
    k * (a / k) + a % k = a ∧ 0 ≤ a % k ∧ a % k < k :=
  ⟨Int.mul_ediv_add_emod a k, Int.emod_nonneg a (by omega), Int.emod_lt_of_pos a hk⟩

def natCast (e : Expr) : Expr :=
  mkAppN (mkConst ``Nat.cast [Level.zero]) #[mkConst ``Int, mkConst ``instNatCastInt, e]

def isNatTy (ty : Expr) : Bool := ty.isConstOf ``Nat

def natLit? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[ty, n, _]) => if isNatTy ty then n.rawNatLit? <|> n.nat? else none
  | _ => e.rawNatLit?

def isIntTy (ty : Expr) : Bool := ty.isConstOf ``Int

/-- A literal `n : Int` (`OfNat.ofNat Int n _`, or `Int.ofNat n`). -/
def intLit? (e : Expr) : Option Int :=
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[ty, n, _]) => if isIntTy ty then (n.rawNatLit? <|> n.nat?).map Int.ofNat else none
  | (``Int.ofNat, #[n]) => (n.rawNatLit? <|> n.nat?).map Int.ofNat
  | _ => none

abbrev ITm := Tm (.num .int)
abbrev RTm := Tm (.num .real)

def isRealTy (ty : Expr) : Bool := ty.isConstOf ``Real

/-- Prove `ty` by `norm_num`. -/
def proveNormNum (ty : Expr) : MetaM Expr := do
  let mv ← mkFreshExprMVar ty
  let gs ← Lean.Elab.Term.TermElabM.run' <|
    Lean.Elab.Tactic.run mv.mvarId! (Lean.Elab.Tactic.evalTactic (← `(tactic| norm_num)))
  unless gs.isEmpty do throwError "norm_num did not prove {ty}"
  instantiateMVars mv

/-- The value of a closed real numeral expression: numerals and decimals under
`-`, `+`, `*` and `/` by a nonzero value. -/
partial def realLit? (e : Expr) : Option Rat :=
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``Neg.neg, #[ty, _, a]) => if isRealTy ty then (realLit? a).map (- ·) else none
  | (``HAdd.hAdd, #[ty, _, _, _, a, b]) =>
    if isRealTy ty then do return (← realLit? a) + (← realLit? b) else none
  | (``HSub.hSub, #[ty, _, _, _, a, b]) =>
    if isRealTy ty then do return (← realLit? a) - (← realLit? b) else none
  | (``HMul.hMul, #[ty, _, _, _, a, b]) =>
    if isRealTy ty then do return (← realLit? a) * (← realLit? b) else none
  | (``HDiv.hDiv, #[ty, _, _, _, a, b]) =>
    if isRealTy ty then do
      let d ← realLit? b
      if d == 0 then none else return (← realLit? a) / d
    else none
  | (``OfNat.ofNat, #[ty, n, _]) =>
    if isRealTy ty then (n.rawNatLit? <|> n.nat?).map (fun k => (k : Rat)) else none
  | (``OfScientific.ofScientific, #[ty, _, m, b, x]) =>
    if !isRealTy ty then none else do
      let m ← m.rawNatLit? <|> m.nat?
      let x ← x.rawNatLit? <|> x.nat?
      let neg := b.isConstOf ``Bool.true
      some (if neg then (m : Rat) / (10 ^ x : Nat) else ((m * 10 ^ x : Nat) : Rat))
  | _ => none

/-- `(k : ℝ)`, as `Int.cast`, the way `Tm.num .real k` denotes. -/
def realOfInt (k : Int) : MetaM Expr :=
  mkAppOptM ``Int.cast #[mkConst ``Real, none, Lean.toExpr k]

mutual

/-- A natural-number term `e`, read as the integer `castE = ↑e`. Casts of `+`,
`*`, successor, literals, `/` and `%` are definitionally the integer operations,
so no proof step is needed; a `Nat`-valued function symbol is cast; anything
else is an integer atom with `0 ≤ ↑e`. -/
partial def reifyN (e castE : Expr) : ReifyM ITm := do
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[ty, _, _, _, a, b]) =>
    if isNatTy ty then return .add .int (← reifyN a (natCast a)) (← reifyN b (natCast b))
  | (``HMul.hMul, #[ty, _, _, _, a, b]) =>
    if isNatTy ty then return .mul .int (← reifyN a (natCast a)) (← reifyN b (natCast b))
  | (``Nat.succ, #[a]) => return .add .int (← reifyN a (natCast a)) (.num .int 1)
  | (``HDiv.hDiv, #[ty, _, _, _, a, b]) =>
    if isNatTy ty && (natLit? b).any (· > 0) then
      return ← reifyI (← mkAppM ``HDiv.hDiv #[natCast a, mkIntLit ((natLit? b).getD 0)])
  | (``HMod.hMod, #[ty, _, _, _, a, b]) =>
    if isNatTy ty && (natLit? b).any (· > 0) then
      return ← reifyI (← mkAppM ``HMod.hMod #[natCast a, mkIntLit ((natLit? b).getD 0)])
  | (``HSub.hSub, #[ty, _, _, _, a, b]) =>
    if isNatTy ty then
      let (i, new) ← atomIdx' castE (.num .int)
      if new then
        addFact (mkApp (mkConst ``Int.natCast_nonneg) e)
        addFact (mkApp2 (mkConst ``natSub_cases) a b)
      return .atom (.num .int) i
  | _ => pure ()
  match natLit? e with
  | some k => return .num .int k
  | none =>
    match ← appHead? e [.nat] with
    | some (f, ks, _, args) =>
      unless (← get).natApps.contains e do
        modify fun s => { s with natApps := s.natApps.push e }
        addFact (mkApp (mkConst ``Int.natCast_nonneg) e)
      return .app f (.num .int) (← reifyArgs ks args)
    | none =>
      let (i, new) ← atomIdx' castE (.num .int)
      if new then addFact (mkApp (mkConst ``Int.natCast_nonneg) e)
      return .atom (.num .int) i

partial def reifyI (e : Expr) : ReifyM ITm := do
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``Nat.cast, #[ty, _, n]) => if isIntTy ty then return ← reifyN n e
  | (``Int.ofNat, #[n]) => if (intLit? e).isNone then return ← reifyN n e
  | (``ite, #[ty, c, inst, a, b]) =>
    if isIntTy ty then
      let (i, new) ← atomIdx' e (.num .int)
      if new then
        addFact (← withLocalDeclD `h c fun h => do
          mkLambdaFVars #[h] (← mkAppOptM ``ite_eq_left #[c, inst, h, ty, a, b]))
        addFact (← withLocalDeclD `h (mkNot c) fun h => do
          mkLambdaFVars #[h] (← mkAppOptM ``ite_eq_right #[c, inst, h, ty, a, b]))
      return .atom (.num .int) i
  | (``HDiv.hDiv, #[ty, _, _, _, a, k]) =>
    if isIntTy ty && (intLit? k).any (· > 0) then
      let (i, new) ← atomIdx' e (.num .int)
      if new then addFact (← divFact a k)
      return .atom (.num .int) i
  | (``HMod.hMod, #[ty, _, _, _, a, k]) =>
    if isIntTy ty && (intLit? k).any (· > 0) then
      let (i, new) ← atomIdx' e (.num .int)
      if new then addFact (← divFact a k)
      return .atom (.num .int) i
  | (``HAdd.hAdd, #[ty, _, _, _, a, b]) =>
    if isIntTy ty then return .add .int (← reifyI a) (← reifyI b)
  | (``HSub.hSub, #[ty, _, _, _, a, b]) =>
    if isIntTy ty then return .sub .int (← reifyI a) (← reifyI b)
  | (``HMul.hMul, #[ty, _, _, _, a, b]) =>
    if isIntTy ty then return .mul .int (← reifyI a) (← reifyI b)
  | (``Neg.neg, #[ty, _, a]) =>
    -- `-3` stays negation of `3`: both producers write it so
    if isIntTy ty then return .neg .int (← reifyI a)
  | _ => pure ()
  match intLit? e with
  | some k => return .num .int k
  | none =>
    match ← appHead? e [.int] with
    | some (f, ks, _, args) => return .app f (.num .int) (← reifyArgs ks args)
    | none => return .atom (.num .int) (← atomIdx e (.num .int))

/-- A real term. -/
partial def reifyR (e : Expr) : ReifyM RTm := do
  let e := e.consumeMData
  if let some q := realLit? e then
    let (i, new) ← atomIdx' e (.num .real)
    if new then
      let ty ← if q.den == 1 then mkEq e (← realOfInt q.num)
        else mkEq (← mkAppM ``HMul.hMul #[e, ← realOfInt q.den]) (← realOfInt q.num)
      addFact (← proveNormNum ty)
    return .atom (.num .real) i
  match e.getAppFnArgs with
  | (``Int.cast, #[ty, _, z]) =>
    if isRealTy ty then
      match intLit? z with
      | some k => return .num .real k
      | none => return .toReal (← reifyI z)
  | (``Nat.cast, #[ty, _, n]) =>
    if isRealTy ty then
      let (i, new) ← atomIdx' e (.num .real)
      if new then
        addFact (← mkEqSymm (← mkAppOptM ``Int.cast_natCast #[mkConst ``Real, none, n]))
      return .atom (.num .real) i
  | (``ite, #[ty, c, inst, a, b]) =>
    if isRealTy ty then
      let (i, new) ← atomIdx' e (.num .real)
      if new then
        addFact (← withLocalDeclD `h c fun h => do
          mkLambdaFVars #[h] (← mkAppOptM ``ite_eq_left #[c, inst, h, ty, a, b]))
        addFact (← withLocalDeclD `h (mkNot c) fun h => do
          mkLambdaFVars #[h] (← mkAppOptM ``ite_eq_right #[c, inst, h, ty, a, b]))
      return .atom (.num .real) i
  | (``HDiv.hDiv, #[ty, _, _, _, a, c]) =>
    if isRealTy ty && (realLit? c).any (· ≠ 0) then
      let (i, new) ← atomIdx' e (.num .real)
      if new then
        let hc ← proveNormNum (mkNot (← mkEq c (← realOfInt 0)))
        let hc ← mkExpectedTypeHint hc (← mkAppM ``Ne #[c, ← mkAppOptM ``OfNat.ofNat
          #[mkConst ``Real, mkRawNatLit 0, none]])
        addFact (← mkAppM ``div_mul_cancel₀ #[a, hc])
      return .atom (.num .real) i
  | (``HAdd.hAdd, #[ty, _, _, _, a, b]) =>
    if isRealTy ty then return .add .real (← reifyR a) (← reifyR b)
  | (``HSub.hSub, #[ty, _, _, _, a, b]) =>
    if isRealTy ty then return .sub .real (← reifyR a) (← reifyR b)
  | (``HMul.hMul, #[ty, _, _, _, a, b]) =>
    if isRealTy ty then return .mul .real (← reifyR a) (← reifyR b)
  | (``Neg.neg, #[ty, _, a]) =>
    if isRealTy ty then return .neg .real (← reifyR a)
  | _ => pure ()
  match ← appHead? e [.real] with
  | some (f, ks, _, args) => return .app f (.num .real) (← reifyArgs ks args)
  | none => return .atom (.num .real) (← atomIdx e (.num .real))

/-- A term of uninterpreted sort `j`. -/
partial def reifyU (j : Nat) (e : Expr) : ReifyM (Tm (.usort j)) := do
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``ite, #[ty, c, inst, a, b]) =>
    let (i, new) ← atomIdx' e (.usort j)
    if new then
      addFact (← withLocalDeclD `h c fun h => do
        mkLambdaFVars #[h] (← mkAppOptM ``ite_eq_left #[c, inst, h, ty, a, b]))
      addFact (← withLocalDeclD `h (mkNot c) fun h => do
        mkLambdaFVars #[h] (← mkAppOptM ``ite_eq_right #[c, inst, h, ty, a, b]))
    return .atom (.usort j) i
  | _ => pure ()
  match ← appHead? e [.usort j] with
  | some (f, ks, _, args) => return .app f (.usort j) (← reifyArgs ks args)
  | none => return .atom (.usort j) (← atomIdx e (.usort j))

partial def reifyArgs (ks : Array ArgKind) (args : Array Expr) : ReifyM Args := do
  let mut out := Args.nil
  for i' in [:args.size] do
    let i := args.size - 1 - i'
    let a := args[i]!
    out ← match ks[i]! with
      | .prop => pure (.cons .prop (← reifyB a) out)
      | .int => pure (.cons (.num .int) (← reifyI a) out)
      | .nat => pure (.cons (.num .int) (← reifyN a (natCast a)) out)
      | .real => pure (.cons (.num .real) (← reifyR a) out)
      | .usort j => pure (.cons (.usort j) (← reifyU j a) out)
  return out

partial def divFact (a k : Expr) : ReifyM Expr := do
  let pos ← mkDecideProof (← mkAppM ``LT.lt #[mkIntLit 0, k])
  return mkApp3 (mkConst ``divmod_facts) a k pos

partial def reifyB (e : Expr) : ReifyM BForm := do
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``And, #[a, b]) => return .and (← reifyB a) (← reifyB b)
  | (``Or, #[a, b]) => return .or (← reifyB a) (← reifyB b)
  | (``Not, #[a]) => return .not (← reifyB a)
  | (``Iff, #[a, b]) => return .iff (← reifyB a) (← reifyB b)
  | (``True, #[]) => return .tt
  | (``False, #[]) => return .ff
  | (``Eq, #[ty, a, b]) =>
    if isIntTy ty then return .eq .int (← reifyI a) (← reifyI b)
    if isRealTy ty then return .eq .real (← reifyR a) (← reifyR b)
    if ty.isConstOf ``Bool && b.isConstOf ``Bool.true then
      if let some (f, ks, _, args) ← appHead? a [.bool] then
        return .app f .prop (← reifyArgs ks args)
    if let some j ← userSort? ty a then return .ueq j (← reifyU j a) (← reifyU j b)
  | (``Ne, #[ty, a, b]) =>
    if isIntTy ty then return .not (.eq .int (← reifyI a) (← reifyI b))
    if isRealTy ty then return .not (.eq .real (← reifyR a) (← reifyR b))
    if let some j ← userSort? ty a then return .not (.ueq j (← reifyU j a) (← reifyU j b))
  | (``LT.lt, #[ty, _, a, b]) =>
    if isIntTy ty then return .lt .int (← reifyI a) (← reifyI b)
    if isRealTy ty then return .lt .real (← reifyR a) (← reifyR b)
  | (``LE.le, #[ty, _, a, b]) =>
    if isIntTy ty then return .le .int (← reifyI a) (← reifyI b)
    if isRealTy ty then return .le .real (← reifyR a) (← reifyR b)
  | (``GT.gt, #[ty, _, a, b]) =>
    if isIntTy ty then return .lt .int (← reifyI b) (← reifyI a)
    if isRealTy ty then return .lt .real (← reifyR b) (← reifyR a)
  | (``GE.ge, #[ty, _, a, b]) =>
    if isIntTy ty then return .le .int (← reifyI b) (← reifyI a)
    if isRealTy ty then return .le .real (← reifyR b) (← reifyR a)
  | _ => pure ()
  if e.isArrow then
    let a := e.bindingDomain!
    let b := e.bindingBody!
    if (← isProp a) && (← isProp b) then return .imp (← reifyB a) (← reifyB b)
  match ← appHead? e [.prop] with
  | some (f, ks, _, args) => return .app f .prop (← reifyArgs ks args)
  | none => return .atom .prop (← atomIdx e .prop)

end

/-! ## Back to expressions -/

def NS.toExpr : NS → Expr
  | .int => mkConst ``NS.int
  | .real => mkConst ``NS.real

def GS.toExpr : GS → Expr
  | .prop => mkConst ``GS.prop
  | .num n => mkApp (mkConst ``GS.num) n.toExpr
  | .usort j => mkApp (mkConst ``GS.usort) (mkNatLit j)

mutual
def Tm.toExpr : {s : GS} → Tm s → Expr
  | _, .atom s i => mkApp2 (mkConst ``Tm.atom) s.toExpr (mkNatLit i)
  | _, .tt => mkConst ``Tm.tt
  | _, .ff => mkConst ``Tm.ff
  | _, .not f => mkApp (mkConst ``Tm.not) f.toExpr
  | _, .and f g => mkApp2 (mkConst ``Tm.and) f.toExpr g.toExpr
  | _, .or f g => mkApp2 (mkConst ``Tm.or) f.toExpr g.toExpr
  | _, .imp f g => mkApp2 (mkConst ``Tm.imp) f.toExpr g.toExpr
  | _, .iff f g => mkApp2 (mkConst ``Tm.iff) f.toExpr g.toExpr
  | _, .eq n a b => mkApp3 (mkConst ``Tm.eq) n.toExpr a.toExpr b.toExpr
  | _, .ueq j a b => mkApp3 (mkConst ``Tm.ueq) (mkNatLit j) a.toExpr b.toExpr
  | _, .lt n a b => mkApp3 (mkConst ``Tm.lt) n.toExpr a.toExpr b.toExpr
  | _, .le n a b => mkApp3 (mkConst ``Tm.le) n.toExpr a.toExpr b.toExpr
  | _, .num n k => mkApp2 (mkConst ``Tm.num) n.toExpr (Lean.toExpr k)
  | _, .add n a b => mkApp3 (mkConst ``Tm.add) n.toExpr a.toExpr b.toExpr
  | _, .sub n a b => mkApp3 (mkConst ``Tm.sub) n.toExpr a.toExpr b.toExpr
  | _, .mul n a b => mkApp3 (mkConst ``Tm.mul) n.toExpr a.toExpr b.toExpr
  | _, .neg n a => mkApp2 (mkConst ``Tm.neg) n.toExpr a.toExpr
  | _, .toReal a => mkApp (mkConst ``Tm.toReal) a.toExpr
  | _, .app f s args => mkApp3 (mkConst ``Tm.app) (mkNatLit f) s.toExpr args.toExpr

def Args.toExpr : Args → Expr
  | .nil => mkConst ``Args.nil
  | .cons s a rest => mkApp3 (mkConst ``Args.cons) s.toExpr a.toExpr rest.toExpr
end

def hypsToExpr (hs : List BForm) : Expr :=
  let bf := mkApp (mkConst ``Tm) (mkConst ``GS.prop)
  hs.foldr (fun f acc => mkApp3 (mkConst ``List.cons [Level.zero]) bf f.toExpr acc)
    (mkApp (mkConst ``List.nil [Level.zero]) bf)

/-! ## The tactic skeleton -/

/-- What the front end hands a producer: the reified hypotheses and their
expression, and the atoms. -/
structure Goal where
  hyps : List BForm
  hypsE : Expr
  atoms : Atoms

/-- Prove `c = true` (a closed Boolean) by `native_decide`. -/
def nativeDecide (c : Expr) : TacticM Expr := do
  let ty ← mkEq c (mkConst ``Bool.true)
  let mv ← mkFreshExprMVar ty
  let gs ← Tactic.run mv.mvarId! (evalTactic (← `(tactic| native_decide)))
  unless gs.isEmpty do throwError "native_decide left goals"
  instantiateMVars mv

/-- Function `j` as a function of its argument list: `fun l => g (l[0] …) …`,
with each argument read back at its kind and the result wrapped at its. -/
def funLambda (U : Expr) (wit : Array Expr) (g : Expr) (ks : Array ArgKind) (r : ResKind) :
    Expr :=
  let gval := mkApp (mkConst ``GVal) U
  let dflt := mkApp2 (mkConst ``GVal.int) U (Lean.toExpr (0 : Int))
  let nth (k : Nat) : Expr :=
    mkAppN (mkConst ``List.getD [Level.zero]) #[gval, .bvar 0, mkNatLit k, dflt]
  let arg (k : Nat) : Expr := match ks[k]! with
    | .prop => mkApp2 (mkConst ``GVal.toProp) U (nth k)
    | .int => mkApp2 (mkConst ``GVal.toInt) U (nth k)
    | .nat => mkApp (mkConst ``Int.toNat) (mkApp2 (mkConst ``GVal.toInt) U (nth k))
    | .real => mkApp2 (mkConst ``GVal.toReal) U (nth k)
    | .usort j => mkApp4 (mkConst ``GVal.toU) U (mkNatLit j) wit[j]! (nth k)
  let body := mkAppN g ((List.range ks.size).map arg).toArray
  let body := match r with
    | .prop | .int | .real | .usort _ => body
    | .nat => natCast body
    | .bool => mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) body (mkConst ``Bool.true)
  mkLambda `l .default (mkApp (mkConst ``List [Level.zero]) gval) body

def GS.renameSorts (π : Nat → Nat) : GS → GS
  | .usort j => .usort (π j)
  | s => s

mutual
def Tm.renameSorts (π : Nat → Nat) : {s : GS} → Tm s → Tm (s.renameSorts π)
  | _, .atom s i => .atom (s.renameSorts π) i
  | _, .tt => .tt
  | _, .ff => .ff
  | _, .not f => .not (f.renameSorts π)
  | _, .and f g => .and (f.renameSorts π) (g.renameSorts π)
  | _, .or f g => .or (f.renameSorts π) (g.renameSorts π)
  | _, .imp f g => .imp (f.renameSorts π) (g.renameSorts π)
  | _, .iff f g => .iff (f.renameSorts π) (g.renameSorts π)
  | _, .eq n a b => .eq n (a.renameSorts π) (b.renameSorts π)
  | _, .ueq j a b => .ueq (π j) (a.renameSorts π) (b.renameSorts π)
  | _, .lt n a b => .lt n (a.renameSorts π) (b.renameSorts π)
  | _, .le n a b => .le n (a.renameSorts π) (b.renameSorts π)
  | _, .num n k => .num n k
  | _, .add n a b => .add n (a.renameSorts π) (b.renameSorts π)
  | _, .sub n a b => .sub n (a.renameSorts π) (b.renameSorts π)
  | _, .mul n a b => .mul n (a.renameSorts π) (b.renameSorts π)
  | _, .neg n a => .neg n (a.renameSorts π)
  | _, .toReal a => .toReal (a.renameSorts π)
  | _, .app f s args => .app f (s.renameSorts π) (args.renameSorts π)

def Args.renameSorts (π : Nat → Nat) : Args → Args
  | .nil => .nil
  | .cons s a rest => .cons (s.renameSorts π) (a.renameSorts π) (rest.renameSorts π)
end

def ArgKind.renameSorts (π : Nat → Nat) : ArgKind → ArgKind
  | .usort j => .usort (π j)
  | k => k

def ResKind.renameSorts (π : Nat → Nat) : ResKind → ResKind
  | .usort j => .usort (π j)
  | k => k

/-- Renumber the uninterpreted sorts: sort `j` becomes `π j`, for `π`
injective with values below `size`. Unused numbers get a placeholder sort. -/
def Goal.renameSorts (g : Goal) (π : Nat → Nat) (size : Nat) : Goal :=
  let hyps := g.hyps.map (Tm.renameSorts π)
  let a := g.atoms
  let place (xs : Array Expr) (dflt : Expr) : Array Expr := Id.run do
    let mut out := Array.replicate size dflt
    for h : j in [:xs.size] do out := out.set! (π j) xs[j]
    return out
  { hyps, hypsE := hypsToExpr hyps
    atoms := { a with
      sorts := a.sorts.map (·.renameSorts π)
      funArgs := a.funArgs.map (·.map (·.renameSorts π))
      funRes := a.funRes.map (·.renameSorts π)
      utys := place a.utys (mkConst ``PUnit [Level.one])
      uwit := place a.uwit (mkConst ``PUnit.unit [Level.one]) } }

/-! ## Quantifiers: instantiated in Lean

A hypothesis `∀ x, φ x` over data is not read: it is **instantiated**, by
terms of the goal, and each instance `h t` — a Lean proof — is read like any
other fact. The producers see only quantifier-free formulas, and nothing about
instantiation is trusted: a useless instance costs time, never soundness.
Existential hypotheses are opened first (`cases`, or `choose` under `∀`), and a
negated `∃` goal becomes a `∀` hypothesis. -/

/-- Whether `ty`, a proposition, starts with a binder over data (a term, a
type, or an instance), rather than being an implication. -/
def isQuant (ty : Expr) (unfold : Bool := false) : MetaM Bool := do
  let ty ← if unfold then whnfD ty else whnfR ty
  match ty with
  | .forallE _ d _ _ => return !(← isProp d)
  | _ => return false

/-- Closed subterms of `e` whose type is data (in `Type`, not a type class),
or a proposition, with their types. -/
partial def collectTerms (e : Expr) : StateRefT (Array (Expr × Expr)) MetaM Unit := do
  match e with
  | .mdata _ b => collectTerms b
  | .app f a => collectTerms f; collectTerms a; visit e
  | .lam _ d b _ | .forallE _ d b _ => collectTerms d; collectTerms b
  | .fvar .. | .const .. | .lit .. => visit e
  | _ => pure ()
where
  visit (e : Expr) : StateRefT (Array (Expr × Expr)) MetaM Unit := do
    if e.hasLooseBVars || e.hasMVar then return
    let ty ← try inferType e catch _ => return
    let ty ← instantiateMVars ty
    if ty.isForall then return
    let ok ← if ty.isProp then pure (!(← isProp e) || false) else do
      match ← whnfR (← inferType ty) with
      | .sort (.succ .zero) => pure (← isClass? ty).isNone
      | _ => pure false
    if ok && !((← get).any (·.1 == e)) then modify (·.push (e, ty))

/-- Default instances for the interpreted types: `0`, `1`, `true`, `false`,
`True`, `False`. -/
def defaultTerms : MetaM (Array (Expr × Expr)) := do
  let mut out := #[(mkConst ``Bool.true, mkConst ``Bool), (mkConst ``Bool.false, mkConst ``Bool),
    (mkConst ``True, mkSort .zero), (mkConst ``False, mkSort .zero)]
  for T in [mkConst ``Nat, mkConst ``Int, mkConst ``Real] do
    for k in [0, 1] do
      out := out.push (← mkNumeral T k, T)
  return out

/-- The candidate instances: closed subterms of `es`, and the defaults. -/
def gatherTerms (es : Array Expr) : MetaM (Array (Expr × Expr)) := do
  let ((), out) ← (es.forM collectTerms).run (← defaultTerms)
  return out

/-- Instances of the proof `pf` of a quantified formula: every binder over data
replaced by a term of its type among `cands`, a type among `tys`, or a
synthesized instance; up to `cap` instances, each without metavariables. -/
partial def instances (pf : Expr) (cands : Array (Expr × Expr)) (tys : Array Expr) (cap : Nat)
    (unfold : Bool) : MetaM (Array Expr) := do
  let acc ← IO.mkRef (#[] : Array Expr)
  let rec go (pf ty : Expr) (top : Bool) : MetaM Unit := do
    if (← acc.get).size ≥ cap then return
    let ty ← instantiateMVars ty
    let ty' ← if unfold then whnfD ty else whnfR ty
    let leaf : MetaM Unit := do
      unless top do
        let pf ← instantiateMVars pf
        unless pf.hasMVar || pf.hasLevelMVar do acc.modify (·.push pf)
    match ty' with
    | .forallE _ d b bi =>
      if ← isProp d then leaf; return
      if bi.isInstImplicit then
        match ← (try synthInstance? d catch _ => pure none) with
        | some i => go (mkApp pf i) (b.instantiate1 i) false
        | none => pure ()
        return
      -- a binder over types (not `Prop`, whose instances are propositions)
      let isTy := d.isSort && !d.isProp
      let opts ← if isTy then tys.mapM fun T => return (T, d) else pure cands
      for (c, cty) in opts do
        if (← acc.get).size ≥ cap then return
        let s ← saveState
        try
          let ok ← if isTy then isDefEq (← inferType c) d
            else withReducible (isDefEq cty d)
          if ok then go (mkApp pf c) (b.instantiate1 c) false
        finally restoreState s
    | _ => leaf
  go pf (← inferType pf) true
  acc.get

/-- Skolemize `h : ∀ x̄, ∃ y, φ x̄ y`: a local definition
`sk := fun x̄ => Classical.choose (h x̄)` and `hsk : ∀ x̄, φ x̄ (sk x̄)`. -/
def skolemize (g : MVarId) (h : Expr) : MetaM (Option MVarId) := g.withContext do
  let ty ← instantiateMVars (← inferType h)
  let r ← forallTelescopeReducing ty fun xs body => do
    let body ← whnfR body
    unless body.isAppOfArity ``Exists 2 do return none
    let hx := mkAppN h xs
    let skVal ← mkLambdaFVars xs (← mkAppM ``Classical.choose #[hx])
    return some skVal
  let some skVal := r | return none
  let skTy ← inferType skVal
  let g ← g.define (← mkFreshUserName `sk) skTy skVal
  let (sk, g) ← g.intro1P
  g.withContext do
    let (specTy, specVal) ← forallTelescopeReducing ty fun xs body => do
      let body ← whnfR body
      let p := body.appArg!
      let specTy ← mkForallFVars xs (mkApp p (mkAppN (.fvar sk) xs)).headBeta
      let specVal ← mkLambdaFVars xs (← mkAppM ``Classical.choose_spec #[mkAppN h xs])
      return (specTy, specVal)
    let g ← g.assert (← mkFreshUserName `hsk) specTy specVal
    let (_, g) ← g.intro1P
    return some g

/-- Open existential hypotheses: `∃ x, φ` by `cases`, `∀ y, ∃ x, φ` by a
Skolem function, and conjunctions holding either. -/
def openExists : TacticM Unit := do
  let mut skolemized : Array FVarId := #[]
  for _ in [:30] do
    if (← getGoals).isEmpty then return
    let g ← getMainGoal
    let mut done := true
    for d in ← g.withContext getLCtx do
      if d.isImplementationDetail || skolemized.contains d.fvarId then continue
      let ty ← g.withContext do whnfR (← instantiateMVars d.type)
      unless (ty.find? (·.isConstOf ``Exists)).isSome do continue
      unless ← g.withContext (isProp ty) do continue
      if ty.isAppOf ``Exists || ty.isAppOf ``And then
        let gs ← g.cases d.fvarId
        replaceMainGoal (gs.map (·.mvarId)).toList
        done := false
        break
      if ← g.withContext (isQuant ty) then
        if let some g' ← (try skolemize g d.toExpr catch _ => pure none) then
          skolemized := skolemized.push d.fvarId
          replaceMainGoal [g']
          done := false
          break
    if done then return

/-- The hint terms of `telos [h₁, …]`: a global constant with fresh universe
levels (its implicit arguments are instantiated like its other binders), or
an elaborated term. -/
def elabHints (stx : Array Syntax) : TacticM (Array Expr) := withMainContext do
  let mut out := #[]
  for t in stx do
    -- a hypothesis of the context is read anyway
    if t.isIdent && (← getLCtx).usesUserName t.getId then continue
    if t.isIdent then
      if let some c ← (try some <$> realizeGlobalConstNoOverloadWithInfo t catch _ => pure none) then
        out := out.push (← mkConstWithFreshMVarLevels c)
        continue
    -- a hint that does not elaborate is dropped: it could only have helped
    try
      let e ← Term.elabTerm t none
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      unless e.isFVar do out := out.push e
    catch _ => pure ()
  return out

/-- Run a reflective producer on the main goal. `produce g` returns a proof
of `∀ V, AllHold V g'.hyps → False`, and the goal `g'` it was stated for: `g`
itself, or `g` with its uninterpreted sorts renumbered. `hints` are extra
facts, typically lemmas to instantiate. -/
def reflectWith (produce : Goal → TacticM (Expr × Goal)) (hintStx : Array Syntax := #[]) :
    TacticM Unit := do
  evalTactic (← `(tactic| intros))
  unless (← getMainTarget).isConstOf ``False do
    evalTactic (← `(tactic| refine Classical.byContradiction fun _ => ?_))
  -- `Bool` facts to propositions, `Nat` comparisons to `Int`, `abs`/`max`/`min`
  -- to `if`, divisibility to `%`, a `Prop`-valued `if` to its two cases, a
  -- negated quantifier to its dual: rewriting with proofs, so nothing is trusted
  try evalTactic (← `(tactic| simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne,
      abs_eq_max_neg, Int.dvd_iff_emod_eq_zero, Nat.dvd_iff_mod_eq_zero, ite_prop_iff_or,
      Int.max_def, Int.min_def, max_def, min_def, eq_iff_iff, gt_iff_lt, ge_iff_le, ne_eq,
      not_exists, not_forall, exists_prop,
      ← Int.ofNat_lt, ← Int.ofNat_le, ← Int.ofNat_inj] at *))
  catch _ => pure ()
  -- `ℚ` facts to `ℝ` facts, casts pushed to the atoms: the reader reads `ℝ`
  if !(← getGoals).isEmpty then
    try evalTactic (← `(tactic| (
        simp only [← Rat.cast_lt (K := ℝ), ← Rat.cast_le (K := ℝ),
          ← Rat.cast_inj (α := ℝ)] at *
        -- not `push_cast`: it turns `↑x = 2` back into `x = 2` over `ℚ`
        try simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_neg,
          Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one, Rat.cast_intCast, Rat.cast_natCast,
          Rat.cast_ofScientific, apply_ite (Rat.cast (K := ℝ))] at *)))
    catch _ => pure ()
  openExists
  if (← getGoals).isEmpty then return
  -- after the rewriting, so that a hint naming a hypothesis finds it
  let hints ← elabHints hintStx
  let g ← getMainGoal
  g.withContext do
    let mut hs : Array (Expr × BForm) := #[]
    let mut st : Atoms := {}
    -- quantified facts, and whether their binders show only after unfolding
    let mut quants : Array (Expr × Bool) := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      unless ← isProp d.type do continue
      let ty ← instantiateMVars d.type
      if ← isQuant ty then
        -- a `∀ …, ∃ …` has been replaced by its Skolem function
        unless (ty.find? (·.isConstOf ``Exists)).isSome do quants := quants.push (d.toExpr, false)
        continue
      let (f, st') ← (reifyB ty).run st
      st := st'
      hs := hs.push (d.toExpr, f)
    for h in hints do
      let ty ← instantiateMVars (← inferType h)
      if ← isQuant ty (unfold := true) then quants := quants.push (h, true)
      else if !h.hasMVar && (← isProp ty) then st := { st with facts := st.facts.push h }
    let mut k := 0
    let mut seen : Array Expr := #[]
    for round in [:4] do
      -- the facts the reading added, read in turn (they may add more)
      while k < st.facts.size do
        let pf := st.facts[k]!
        let ty ← instantiateMVars (← inferType pf)
        let ty := ty.headBeta
        k := k + 1
        if ← isQuant ty then quants := quants.push (pf, false); continue
        let (f, st') ← (reifyB ty).run st
        st := st'
        hs := hs.push (pf, f)
      -- the first round instantiates before trying, if there is anything to
      -- instantiate; the last only tries
      if round == 0 && !quants.isEmpty then
        pure ()
      else
        try
          -- many instances make deep terms: lift the recursion limit
          withTheReader Core.Context
            (fun c => { c with maxRecDepth := max c.maxRecDepth 100000 })
            (finish g hs st produce)
          return
        catch e =>
          if quants.isEmpty || round == 3 then throw e
      -- instantiate every quantified fact with the goal's terms
      let mut srcs := #[]
      for (h, _) in hs do srcs := srcs.push (← instantiateMVars (← inferType h))
      for (h, _) in quants do srcs := srcs.push (← instantiateMVars (← inferType h))
      -- the local constants of data types, whether or not a fact mentions them
      for d in ← getLCtx do
        unless d.isImplementationDetail || (← isProp d.type) do srcs := srcs.push d.toExpr
      let cands ← gatherTerms srcs
      let tys := st.utys
      for (q, unfold) in quants do
        for pf in ← instances q cands tys 300 unfold do
          let ty := (← instantiateMVars (← inferType pf)).headBeta
          unless seen.contains ty do
            seen := seen.push ty
            st := { st with facts := st.facts.push pf }
where
  /-- Ask the producer, and close the goal with its refutation. -/
  finish (g : MVarId) (hs : Array (Expr × BForm)) (st : Atoms)
      (produce : Goal → TacticM (Expr × Goal)) : TacticM Unit := do
    let hyps := hs.toList.map (·.2)
    let hypsE := hypsToExpr hyps
    let (refuter, g') ← produce { hyps, hypsE, atoms := st }
    let hypsE := g'.hypsE
    let st := g'.atoms
    -- the assignment: atom `i` is the `i`-th term read from the goal
    let n := st.exprs.size
    let real0 ← realOfInt 0
    let table (srt : GS) (ty dflt : Expr) : MetaM Expr := do
      let l ← mkListLit ty ((List.range n).map fun i =>
        if st.sorts[i]! == srt then st.exprs[i]! else dflt)
      return mkLambda `i .default (mkConst ``Nat)
        (mkAppN (mkConst ``List.getD [Level.zero]) #[ty, l, .bvar 0, dflt])
    let vp ← table .prop (mkSort Level.zero) (mkConst ``True)
    let vz ← table (.num .int) (mkConst ``Int) (Lean.toExpr (0 : Int))
    let vr ← table (.num .real) (mkConst ``Real) real0
    -- the uninterpreted sorts' types, and their table
    let L ← mkListLit (mkSort Level.one) st.utys.toList
    let U := mkApp (mkConst ``tyAt) L
    -- function `j`, in the table of its result's sort
    let listG := mkApp (mkConst ``List [Level.zero]) (mkApp (mkConst ``GVal) U)
    let nf := st.funcs.size
    let lam (j : Nat) : Expr := funLambda U st.uwit st.funcs[j]! st.funArgs[j]! st.funRes[j]!
    let ftable (srt : GS) (ty dflt : Expr) : MetaM Expr := do
      let fty := Expr.forallE `l listG ty .default
      let f0 := mkLambda `l .default listG dflt
      let l ← mkListLit fty ((List.range nf).map fun j =>
        if st.funRes[j]!.gs == srt then lam j else f0)
      return mkLambda `i .default (mkConst ``Nat)
        (mkAppN (mkConst ``List.getD [Level.zero]) #[fty, l, .bvar 0, f0])
    let fp ← ftable .prop (mkSort Level.zero) (mkConst ``False)
    let fz ← ftable (.num .int) (mkConst ``Int) (Lean.toExpr (0 : Int))
    let fr ← ftable (.num .real) (mkConst ``Real) real0
    let mut tab := mkApp (mkConst ``UTab.nil) L
    for j' in [:st.utys.size] do
      let j := st.utys.size - 1 - j'
      let T := st.utys[j]!
      let d := st.uwit[j]!
      let rest ← mkListLit (mkSort Level.one) (st.utys.toList.drop (j + 1))
      let atoms ← mkListLit T ((List.range n).map fun i =>
        if st.sorts[i]! == .usort j then st.exprs[i]! else d)
      let fty := Expr.forallE `l listG T .default
      let fns ← mkListLit fty ((List.range nf).map fun f =>
        if st.funRes[f]!.gs == .usort j then lam f else mkLambda `l .default listG d)
      tab := mkAppN (mkConst ``UTab.cons) #[L, T, rest, d, atoms, fns, tab]
    let V := mkAppN (mkConst ``Val.ofTables) #[L, tab, vp, vz, vr, fp, fz, fr]
    -- `⟨h₁, …, trivial⟩ : AllHold V hyps`, checked by unfolding
    let mut pf := mkConst ``True.intro
    let mut pty := mkConst ``True
    for (h, _) in hs.reverse do
      let hty ← inferType h
      pf := mkApp4 (mkConst ``And.intro) hty pty h pf
      pty := mkApp2 (mkConst ``And) hty pty
    let want := mkApp2 (mkConst ``AllHold) V hypsE
    unless ← isDefEq want pty do
      throwError "the hypotheses do not match their reading (a bug in the reifier)"
    g.assign (mkApp2 refuter V (← mkExpectedTypeHint pf want))
    replaceMainGoal []

end Hermeneia.Cpc.Reflect

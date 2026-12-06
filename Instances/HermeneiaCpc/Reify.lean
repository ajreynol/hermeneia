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
deriving BEq, Inhabited

/-- The Lean type of a function symbol's result. -/
inductive ResKind where
  | prop
  | bool
  | int
  | nat
  | real
deriving BEq, Inhabited

def ArgKind.gs : ArgKind → GS
  | .prop => .prop
  | .int | .nat => .num .int
  | .real => .num .real

def ResKind.gs : ResKind → GS
  | .prop | .bool => .prop
  | .int | .nat => .num .int
  | .real => .num .real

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

def argKind? (t : Expr) : MetaM (Option ArgKind) := do
  let t ← whnfR t
  if t.isProp then return some .prop
  if t.isConstOf ``Int then return some .int
  if t.isConstOf ``Nat then return some .nat
  if t.isConstOf ``Real then return some .real
  return none

def resKind? (t : Expr) : MetaM (Option ResKind) := do
  let t ← whnfR t
  if t.isProp then return some .prop
  if t.isConstOf ``Bool then return some .bool
  if t.isConstOf ``Int then return some .int
  if t.isConstOf ``Nat then return some .nat
  if t.isConstOf ``Real then return some .real
  return none

/-- The argument kinds and result kind of a type that is `k` non-dependent
arrows. -/
def arrowKinds? (ty : Expr) (k : Nat) : MetaM (Option (Array ArgKind × ResKind)) := do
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
    | some (ks, r) =>
      if want.contains r then
        return some (← funIdx g ks r, ks, r, args.extract (args.size - k) args.size)
    | none => pure ()
  return none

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
  | (``Ne, #[ty, a, b]) =>
    if isIntTy ty then return .not (.eq .int (← reifyI a) (← reifyI b))
    if isRealTy ty then return .not (.eq .real (← reifyR a) (← reifyR b))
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
def funLambda (g : Expr) (ks : Array ArgKind) (r : ResKind) : Expr :=
  let gval := mkConst ``GVal
  let dflt := mkApp (mkConst ``GVal.int) (Lean.toExpr (0 : Int))
  let nth (k : Nat) : Expr :=
    mkAppN (mkConst ``List.getD [Level.zero]) #[gval, .bvar 0, mkNatLit k, dflt]
  let arg (k : Nat) : Expr := match ks[k]! with
    | .prop => mkApp (mkConst ``GVal.toProp) (nth k)
    | .int => mkApp (mkConst ``GVal.toInt) (nth k)
    | .nat => mkApp (mkConst ``Int.toNat) (mkApp (mkConst ``GVal.toInt) (nth k))
    | .real => mkApp (mkConst ``GVal.toReal) (nth k)
  let body := mkAppN g ((List.range ks.size).map arg).toArray
  let body := match r with
    | .prop | .int | .real => body
    | .nat => natCast body
    | .bool => mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) body (mkConst ``Bool.true)
  mkLambda `l .default (mkApp (mkConst ``List [Level.zero]) gval) body

/-- Run a reflective producer on the main goal. `produce g` returns a proof
of `∀ V, AllHold V g.hyps → False`. -/
def reflectWith (produce : Goal → TacticM Expr) : TacticM Unit := do
  evalTactic (← `(tactic| intros))
  unless (← getMainTarget).isConstOf ``False do
    evalTactic (← `(tactic| refine Classical.byContradiction fun _ => ?_))
  -- `Bool` facts to propositions, `Nat` comparisons to `Int`, `abs`/`max`/`min`
  -- to `if`, divisibility to `%`, a `Prop`-valued `if` to its two cases:
  -- rewriting with proofs, so nothing is trusted
  try evalTactic (← `(tactic| simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne,
      abs_eq_max_neg, Int.dvd_iff_emod_eq_zero, Nat.dvd_iff_mod_eq_zero, ite_prop_iff_or,
      Int.max_def, Int.min_def, max_def, min_def, eq_iff_iff, gt_iff_lt, ge_iff_le, ne_eq,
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
  if (← getGoals).isEmpty then return
  let g ← getMainGoal
  g.withContext do
    let mut hs : Array (Expr × BForm) := #[]
    let mut st : Atoms := {}
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      unless ← isProp d.type do continue
      let ty ← instantiateMVars d.type
      let (f, st') ← (reifyB ty).run st
      st := st'
      hs := hs.push (d.toExpr, f)
    -- the facts the reading added, read in turn (they may add more)
    let mut k := 0
    while k < st.facts.size do
      let pf := st.facts[k]!
      let ty ← instantiateMVars (← inferType pf)
      let (f, st') ← (reifyB ty).run st
      st := st'
      hs := hs.push (pf, f)
      k := k + 1
    let hyps := hs.toList.map (·.2)
    let hypsE := hypsToExpr hyps
    let refuter ← produce { hyps, hypsE, atoms := st }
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
    -- function `j`, in the table of its result's sort
    let listG := mkApp (mkConst ``List [Level.zero]) (mkConst ``GVal)
    let nf := st.funcs.size
    let lam (j : Nat) : Expr := funLambda st.funcs[j]! st.funArgs[j]! st.funRes[j]!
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
    let V := mkAppN (mkConst ``Val.ofTables) #[vp, vz, vr, fp, fz, fr]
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

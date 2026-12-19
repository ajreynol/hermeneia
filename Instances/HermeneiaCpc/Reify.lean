import Lean
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.CasesM
import Mathlib.Tactic.Choose
import HermeneiaCpc.Reflect
import HermeneiaCpc.Unfold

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
over `Prop`, `Int` and `Nat` arguments, ending in `Prop`, `Int` or `Nat`
(or a sort below). A `Nat` argument is passed as its integer cast and read
back by `Int.toNat`; a `Nat` result is cast to `Int`, with `0 ≤` as a fact.

**Uninterpreted sorts.** Any other type `U : Type` (not a type class) met in
an equality or in a function symbol's signature is an uninterpreted sort:
its terms are atoms and applications, compared by `=` only. An `if` at such a
type is an atom with its two cases as facts. `Bool` is read this way, with
`true ≠ false` and `t = true ∨ t = false` as facts, and its operators (`!`,
`&&`, `||`, `xor`, `!=`, `==`) as function symbols defined by facts; so is `ℚ` under a function
symbol, with the cast `ℚ → ℝ` injective as a fact.

**Quantifiers.** `∀ x : T` over `Prop`, `Int`, `ℝ`, `Nat` (as a non-negative
integer) or a user sort is a binder. Before reading, each quantified
hypothesis is put in negation normal form, its existentials moved outwards
and Skolemized (`casesm`, `choose`), so only universals at positive polarity
remain. A quantified formula the reader cannot read whole is an atom.

**Also:** `let` is unfolded, and `telos [h, …]` adds `h, …` as hypotheses.

The kernel checks that `readHyps` unfolds to the hypotheses themselves.
`readHyps_sound` turns that proof into the `AllHold` premise of `refute`.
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
  | bv (w : Nat)
deriving BEq, Inhabited

/-- The Lean type of a function symbol's result. -/
inductive ResKind where
  | prop
  | bool
  | int
  | nat
  | real
  | usort (j : Nat)
  | bv (w : Nat)
deriving BEq, Inhabited

def ArgKind.gs : ArgKind → GS
  | .prop => .prop
  | .int | .nat => .num .int
  | .real => .num .real
  | .usort j => .usort j
  | .bv w => .bv w

def ResKind.gs : ResKind → GS
  | .prop | .bool => .prop
  | .int | .nat => .num .int
  | .real => .num .real
  | .usort j => .usort j
  | .bv w => .bv w

structure Atoms where
  exprs : Array Expr := #[]
  sorts : Array GS := #[]
  /-- Where each atom is in `exprs`, so that one met again is found at once. -/
  index : Std.HashMap Expr Nat := {}
  /-- The atoms that are one variable (`varOf?`), by that variable, and the
  others: a variable is compared, up to unfolding, with these only. -/
  byVar : Std.HashMap FVarId (Array Nat) := {}
  compound : Array Nat := #[]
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
  /-- The universe of the uninterpreted sorts' types (`Sort u`): one for all. -/
  ulvl : Option Level := none
  /-- The binders being read, outermost first: each one's local and sort. -/
  bound : Array (Expr × GS) := #[]
  /-- Closed `Bool` terms whose `t = true ∨ t = false` has been added, and
  whether `∀ b, b = true ∨ b = false` has (for terms under binders). -/
  boolTerms : Array Expr := #[]
  boolAll : Bool := false
  /-- The `Bool` operators whose quantified definition has been added. -/
  boolOps : Array Name := #[]

abbrev ReifyM := StateRefT Atoms MetaM

/-- `true` and `false` differ: a fact of the sort `Bool`. -/
theorem bool_true_ne_false : true ≠ false := by decide

/-! The `Bool` operators, read as function symbols of the sort `Bool`, with
their definitions as facts. -/
theorem bool_not_spec (a : Bool) : (!a) ≠ a := by cases a <;> decide
theorem bool_and_spec (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide
theorem bool_or_spec (a b : Bool) : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide
theorem bool_xor_spec (a b : Bool) : xor a b = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide
theorem bool_bne_spec (a b : Bool) : (a != b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide
theorem bool_beq_spec (a b : Bool) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

/-- The definition of a `Bool` operator applied in `e`: the lemma, and the
operands. -/
def boolOpSpec? (e : Expr) : Option (Name × Array Expr) :=
  match e.getAppFnArgs with
  | (``Bool.not, #[a]) => some (``bool_not_spec, #[a])
  | (``Bool.and, #[a, b]) => some (``bool_and_spec, #[a, b])
  | (``Bool.or, #[a, b]) => some (``bool_or_spec, #[a, b])
  | (``Bool.xor, #[a, b]) => some (``bool_xor_spec, #[a, b])
  | (``bne, #[t, _, a, b]) => if t.isConstOf ``Bool then some (``bool_bne_spec, #[a, b]) else none
  | (``BEq.beq, #[t, _, a, b]) =>
    if t.isConstOf ``Bool then some (``bool_beq_spec, #[a, b]) else none
  | _ => none

/-- The cast `ℚ → ℝ` is injective: a fact of the sort `ℚ`, whose terms the
reader meets under that cast. -/
theorem rat_cast_inj : ∀ a b : ℚ, (a : ℝ) = (b : ℝ) → a = b :=
  fun _ _ h => Rat.cast_injective h

/-- Whether `e` mentions a variable bound by a binder being read. -/
def hasBound (e : Expr) : ReifyM Bool := do
  return (← get).bound.any fun (x, _) => e.containsFVar x.fvarId!

/-- Terms that name an atom, a function symbol or a fact must be closed: under
a binder, one that mentions the bound variable fails the reading of the
quantified formula, which is then an atom as a whole. -/
def ensureClosed (e : Expr) : ReifyM Unit := do
  if ← hasBound e then throwError "reify: a bound variable outside the fragment"

/-- `e` as bound variable of sort `s`: its de Bruijn index. -/
def boundIdx? (e : Expr) (s : GS) : ReifyM (Option Nat) := do
  unless e.isFVar do return none
  let b := (← get).bound
  for k in [:b.size] do
    let (x, t) := b[b.size - 1 - k]!
    if x == e then return if t == s then some k else none
  return none

/-- The local variable that `e` is, by itself or under a cast, if two terms of
different such variables are never equal by unfolding. So not a `let`, which
unfolds, nor a variable of a type with one constructor and no fields (`PUnit`),
whose terms are all equal. -/
def varOf? (e : Expr) : MetaM (Option FVarId) := do
  let x := match e.getAppFnArgs with
    | (``Nat.cast, #[_, _, x]) | (``Int.cast, #[_, _, x]) | (``Rat.cast, #[_, _, x])
    | (``Int.ofNat, #[x]) => x
    | _ => e
  let .fvar v := x | return none
  if ← v.isLetVar then return none
  if let .const c _ := (← whnfR (← v.getType)).getAppFn then
    if let some (.inductInfo { ctors := [k], .. }) := (← getEnv).find? c then
      if let some (.ctorInfo k) := (← getEnv).find? k then
        if k.numFields == 0 then return none
  return some v

/-- The atom of `e`, and whether it is new. Two terms that unfold to each other
are one atom. Terms of different variables never do, and are not compared: a
goal of `n` variables would cost `n²` comparisons. -/
def atomIdx' (e : Expr) (srt : GS) : ReifyM (Nat × Bool) := do
  ensureClosed e
  let s ← get
  if let some i := s.index[e]? then
    if s.sorts[i]! == srt then return (i, false)
  let v? ← varOf? e
  let others := match v? with
    | some v => s.compound ++ s.byVar.getD v #[]
    | none => Array.range s.exprs.size
  for i in others do
    if s.sorts[i]! == srt then
      if ← withReducible (isDefEq s.exprs[i]! e) then return (i, false)
  let n := s.exprs.size
  modify fun s => { s with
    exprs := s.exprs.push e, sorts := s.sorts.push srt, index := s.index.insert e n
    byVar := match v? with
      | some v => s.byVar.insert v ((s.byVar.getD v #[]).push n)
      | none => s.byVar
    compound := if v?.isNone then s.compound.push n else s.compound }
  return (n, true)

def atomIdx (e : Expr) (srt : GS) : ReifyM Nat := return (← atomIdx' e srt).1

def funIdx (g : Expr) (ks : Array ArgKind) (r : ResKind) : ReifyM Nat := do
  ensureClosed g
  let s ← get
  for h : i in [:s.funcs.size] do
    if s.funRes[i]! == r && s.funArgs[i]! == ks then
      if s.funcs[i] == g then return i
      -- instances unfolded: one function written through two instance paths
      -- (`Group.toMul …`, `Semigroup.toMul …`) is one symbol
      if ← withReducibleAndInstances (isDefEq s.funcs[i] g) then return i
  set { s with funcs := s.funcs.push g, funArgs := s.funArgs.push ks, funRes := s.funRes.push r }
  return s.funcs.size

/-- The value of a closed natural-number expression, if it evaluates. -/
def natVal? (e : Expr) : MetaM (Option Nat) := do (evalNat (← instantiateMVars e)).run

/-- The width of `BitVec w`, if `t` is one with `w` a positive numeral (up to
evaluation: `BitVec (4 + 4)` is width `8`). -/
def bvWidth? (t : Expr) : MetaM (Option Nat) := do
  let t ← whnfR t
  unless t.isAppOfArity ``BitVec 1 do return none
  match ← natVal? t.appArg! with
  | some w => return if w = 0 then none else some w
  | none => return none

/-- A type read as an uninterpreted sort: a closed type, in any universe but `Prop`, that is not
a proposition, a function type, or one of the types the reader interprets. -/
def isUserTy (t : Expr) : MetaM Bool := do
  let t ← whnfR t
  if t.hasLooseBVars || t.hasMVar || t.isForall || t.isSort then return false
  if t.isConstOf ``Int || t.isConstOf ``Nat || t.isConstOf ``Real then return false
  if (← bvWidth? t).isSome then return false
  -- an instance argument is not a term of the goal
  if (← isClass? t).isSome then return false
  -- any universe but `Prop`: all of a goal's sorts must share one (`sortIdx`)
  match ← whnfR (← inferType t) with
  | .sort l => return l.normalize != .zero
  | _ => return false

/-- A closed term of `ty`: a local of that type, or its `Nonempty` instance's
choice. -/
def closedWitness (ty : Expr) : ReifyM Expr := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← hasBound d.toExpr then continue
    if ← withReducible (isDefEq d.type ty) then return d.toExpr
  try mkAppOptM ``Classical.ofNonempty #[ty, none]
  catch _ => throwError "reify: no term of {ty}"

/-- The index of uninterpreted sort `ty`, registering it, with `wit` a term of
it. -/
def sortIdx (ty wit : Expr) : ReifyM Nat := do
  ensureClosed ty
  let s ← get
  for h : j in [:s.utys.size] do
    if s.utys[j] == ty then return j
    if ← withReducible (isDefEq s.utys[j] ty) then return j
  -- a witness must be closed; failing one, the type's `Nonempty` instance
  let wit ← if ← hasBound wit then closedWitness ty else pure wit
  let .sort l ← whnfR (← inferType ty) | throwError "reify: not a type: {ty}"
  if let some l0 := s.ulvl then
    unless ← isLevelDefEq l0 l do
      throwError "reify: uninterpreted sorts in different universes ({l0}, {l}: {ty} after {s.utys}) are not supported"
  let s ← get
  set { s with utys := s.utys.push ty, uwit := s.uwit.push wit, ulvl := some l }
  -- `Bool` is the sort with exactly the terms `true` and `false`
  if ty.isConstOf ``Bool then
    modify fun s => { s with facts := s.facts.push (mkConst ``bool_true_ne_false) }
  if ty.isConstOf ``Rat then
    modify fun s => { s with facts := s.facts.push (mkConst ``rat_cast_inj) }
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
  if let some w ← bvWidth? t then return some (.arg (.bv w))
  if ← isUserTy t then return some (.user t)
  return none

def resKind? (t : Expr) : MetaM (Option RawKind) := do
  let t ← whnfR t
  if t.isProp then return some (.res .prop)
  if t.isConstOf ``Int then return some (.res .int)
  if t.isConstOf ``Nat then return some (.res .nat)
  if t.isConstOf ``Real then return some (.res .real)
  if let some w ← bvWidth? t then return some (.res (.bv w))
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

def addFact (pf : Expr) : ReifyM Unit := do
  ensureClosed pf
  modify fun s => { s with facts := s.facts.push pf }

/-- The operator of a homogeneous bit-vector operation `@op α β γ inst a b`. -/
def bvOpOf? : Name → Option BvOp
  | ``HAnd.hAnd => some .and
  | ``HOr.hOr => some .or
  | ``HXor.hXor => some .xor
  | ``HAdd.hAdd => some .add
  | ``HSub.hSub => some .sub
  | ``HMul.hMul => some .mul
  | ``HMod.hMod => some .urem
  | ``HShiftLeft.hShiftLeft => some .shl
  | ``HShiftRight.hShiftRight => some .lshr
  | _ => none

/-- Truncated subtraction, as two cases over `Int`. -/
theorem natSub_cases (a b : Nat) :
    ((b : Int) ≤ (a : Int) ∧ ((a - b : Nat) : Int) = (a : Int) - (b : Int)) ∨
    ((a : Int) < (b : Int) ∧ ((a - b : Nat) : Int) = 0) := by omega

/-- A universal over `Nat`, as one over the non-negative integers. -/
theorem forall_nat_int {P : Nat → Prop} : (∀ n, P n) ↔ ∀ z : Int, 0 ≤ z → P z.toNat :=
  ⟨fun h z _ => h _, fun h n => by simpa using h n (Int.natCast_nonneg n)⟩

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
  if ← hasBound e then
    if e.isFVar then throwError "reify: a bound natural number"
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
  if let some i ← boundIdx? e (.num .int) then return .bvar (.num .int) i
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
  if let some i ← boundIdx? e (.num .real) then return .bvar (.num .real) i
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
  if (← get).utys[j]!.isConstOf ``Bool then
    let spec := boolOpSpec? e.consumeMData
    if ← hasBound e then
      unless (← get).boolAll do
        modify fun s => { s with boolAll := true }
        addFact (mkConst ``Bool.eq_false_or_eq_true)
      if let some (n, _) := spec then
        unless (← get).boolOps.contains n do
          modify fun s => { s with boolOps := s.boolOps.push n }
          addFact (mkConst n)
    else unless e.isConstOf ``Bool.true || e.isConstOf ``Bool.false ||
        (← get).boolTerms.contains e do
      modify fun s => { s with boolTerms := s.boolTerms.push e }
      addFact (mkApp (mkConst ``Bool.eq_false_or_eq_true) e)
      -- an operator's definition, if its instance is the one of the lemma
      if let some (n, args) := spec then
        let pf := mkAppN (mkConst n) args
        if ((← inferType pf).find? (· == e.consumeMData)).isSome then addFact pf
  if let some i ← boundIdx? e (.usort j) then return .bvar (.usort j) i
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

/-- A term of `BitVec w`. -/
partial def reifyBV (w : Nat) (e : Expr) : ReifyM (Tm (.bv w)) := do
  let e := e.consumeMData
  if let some i ← boundIdx? e (.bv w) then return .bvar (.bv w) i
  let (fn, args) := e.getAppFnArgs
  -- a numeral, `k#w`, `(k : BitVec w)` or `((k : Nat) : BitVec w)`, reduced
  -- mod `2 ^ w` as `BitVec.ofNat` does
  let lit? : MetaM (Option Nat) := do
    match fn, args with
    | ``BitVec.ofNat, #[_, k] => natVal? k
    | ``OfNat.ofNat, #[_, k, _] => natVal? k
    | ``Nat.cast, #[_, _, k] | ``NatCast.natCast, #[_, _, k] => natVal? k
    | _, _ => pure none
  if !(← hasBound e) then
    if let some k ← lit? then return .bvlit w (k % 2 ^ w)
  match fn, args with
  | n, #[α, β, _, _, a, b] =>
    if let some op := bvOpOf? n then
      if (← bvWidth? α) == some w && (← bvWidth? β) == some w then
        return .bvop op w (← reifyBV w a) (← reifyBV w b)
      -- a shift by a numeral `k : Nat`: Lean's `x <<< y` is `x <<< y.toNat`,
      -- so a shift by `k#w` is the same term by computation
      if (op == .shl || op == .lshr) && (← bvWidth? α) == some w then
        -- the amount a numeral, as a `Nat` or a bit-vector of any width (`y`
        -- standing for `y.toNat`)
        let k? : MetaM (Option Nat) := do
          if isNatTy (← whnfR β) then return ← natVal? b
          let some _ ← bvWidth? β | return none
          match b.consumeMData.getAppFnArgs with
          | (``BitVec.ofNat, #[v, k]) => return (← natVal? k).map (· % 2 ^ (← natVal? v).getD 0)
          | (``OfNat.ofNat, #[t, k, _]) =>
            let some v ← bvWidth? t | return none
            return (← natVal? k).map (· % 2 ^ v)
          | _ => return none
        if let some k ← k? then
          if !(← hasBound b) && k < 2 ^ w then
            return .bvop op w (← reifyBV w a) (.bvlit w k)
    if n == ``HAppend.hAppend then
      if let (some wa, some wb) := (← bvWidth? α, ← bvWidth? β) then
        if h : wa + wb = w then
          return .concat wa wb w h (← reifyBV wa a) (← reifyBV wb b)
  | ``Complement.complement, #[α, _, a] =>
    if (← bvWidth? α) == some w then return .bvnot w (← reifyBV w a)
  | ``Neg.neg, #[α, _, a] =>
    if (← bvWidth? α) == some w then return .bvneg w (← reifyBV w a)
  | ``BitVec.extractLsb, #[n, hi, lo, x] =>
    if let (some n, some hi, some lo) := (← natVal? n, ← natVal? hi, ← natVal? lo) then
      if 0 < n && lo ≤ hi then
        if h : hi - lo + 1 = w then
          return .extract n hi lo w h (← reifyBV n x)
  | ``BitVec.setWidth, #[n, v, x] | ``BitVec.zeroExtend, #[n, v, x] =>
    if let (some n, some v) := (← natVal? n, ← natVal? v) then
      if 0 < n && n ≤ v && v == w then return .zext n w (← reifyBV n x)
  | ``BitVec.smtUDiv, #[n, x, y] =>
    if (← natVal? n) == some w then return .bvop .udiv w (← reifyBV w x) (← reifyBV w y)
  | ``BitVec.signExtend, #[n, v, x] =>
    if let (some n, some v) := (← natVal? n, ← natVal? v) then
      if 0 < n && n ≤ v && v == w then return .sext n w (← reifyBV n x)
  | _, _ => pure ()
  match ← appHead? e [.bv w] with
  | some (f, ks, _, args) => return .app f (.bv w) (← reifyArgs ks args)
  | none => return .atom (.bv w) (← atomIdx e (.bv w))

partial def reifyArgs (ks : Array ArgKind) (args : Array Expr) : ReifyM Args := do
  let mut out := Args.nil
  for i' in [:args.size] do
    let i := args.size - 1 - i'
    let a := args[i]!
    out ← match ks[i]! with
      | .prop => pure (.cons .prop (← reifyB a) out)
      | .int => pure (.cons (.num .int) (← reifyI a) out)
      | .nat =>
        -- the argument is passed as an integer and read back by `Int.toNat`:
        -- `Int.toNat z` is `z` passed
        match a.consumeMData.getAppFnArgs with
        | (``Int.toNat, #[z]) => pure (.cons (.num .int) (← reifyI z) out)
        | _ => pure (.cons (.num .int) (← reifyN a (natCast a)) out)
      | .real => pure (.cons (.num .real) (← reifyR a) out)
      | .usort j => pure (.cons (.usort j) (← reifyU j a) out)
      | .bv w => pure (.cons (.bv w) (← reifyBV w a) out)
  return out

/-- The sort of a binder's type: `Prop`, `Int`, `ℝ`, or an uninterpreted sort. -/
partial def binderSort? (d : Expr) (x : Expr) : ReifyM (Option GS) := do
  let d ← whnfR d
  if d.isProp then return some .prop
  -- a proof binder is not a quantifier of the fragment
  if ← isProp d then return none
  if isIntTy d then return some (.num .int)
  if isRealTy d then return some (.num .real)
  if let some w ← bvWidth? d then return some (.bv w)
  if ← hasBound d then return none
  if ← isUserTy d then return some (.usort (← sortIdx d x))
  return none

/-- `∀ x : d, b` as a binder, or `none` if it is outside the fragment (then it
is an atom: nothing is lost but completeness). -/
partial def reifyAll (n : Name) (d b : Expr) : ReifyM (Option BForm) := do
  let saved ← get
  try
    withLocalDeclD n d fun x => do
      -- `x` is bound before its sort is read, so it is never a sort's witness
      modify fun st => { st with bound := st.bound.push (x, .prop) }
      let some s ← binderSort? d x | throwError "reify: binder sort"
      modify fun st => { st with bound := st.bound.pop.push (x, s) }
      let f ← reifyB (b.instantiate1 x)
      modify fun st => { st with bound := st.bound.pop }
      return some (.all s f)
  catch _ =>
    set saved
    return none

partial def divFact (a k : Expr) : ReifyM Expr := do
  let pos ← mkDecideProof (← mkAppM ``LT.lt #[mkIntLit 0, k])
  return mkApp3 (mkConst ``divmod_facts) a k pos

partial def reifyB (e : Expr) : ReifyM BForm := do
  let e := e.consumeMData
  if let .letE _ _ v b _ := e then return ← reifyB (b.instantiate1 v)
  if let some i ← boundIdx? e .prop then return .bvar .prop i
  match e.getAppFnArgs with
  | (``And, #[a, b]) => return .and (← reifyB a) (← reifyB b)
  | (``Or, #[a, b]) => return .or (← reifyB a) (← reifyB b)
  | (``Not, #[a]) => return .not (← reifyB a)
  | (``Iff, #[a, b]) => return .iff (← reifyB a) (← reifyB b)
  | (``True, #[]) => return .tt
  | (``False, #[]) => return .ff
  | (``Eq, #[ty, a, b]) =>
    if let some w ← bvWidth? ty then return .bveq w (← reifyBV w a) (← reifyBV w b)
    -- the bit-vector overflow predicates, as propositions
    if ty.isConstOf ``Bool && b.consumeMData.isConstOf ``Bool.true then
      match a.consumeMData.getAppFnArgs with
      | (``BitVec.uaddOverflow, #[n, x, y]) =>
        if let some n ← natVal? n then
          if 0 < n then return .uaddo n (← reifyBV n x) (← reifyBV n y)
      | (``BitVec.negOverflow, #[n, x]) =>
        if let some n ← natVal? n then
          if 0 < n then return .nego n (← reifyBV n x)
      | _ => pure ()
    if isIntTy ty then return .eq .int (← reifyI a) (← reifyI b)
    if isRealTy ty then return .eq .real (← reifyR a) (← reifyR b)
    if let some j ← userSort? ty a then return .ueq j (← reifyU j a) (← reifyU j b)
  | (``Ne, #[ty, a, b]) =>
    if let some w ← bvWidth? ty then return .not (.bveq w (← reifyBV w a) (← reifyBV w b))
    if isIntTy ty then return .not (.eq .int (← reifyI a) (← reifyI b))
    if isRealTy ty then return .not (.eq .real (← reifyR a) (← reifyR b))
    if let some j ← userSort? ty a then return .not (.ueq j (← reifyU j a) (← reifyU j b))
  | (``LT.lt, #[ty, _, a, b]) =>
    if let some w ← bvWidth? ty then return .bvult w (← reifyBV w a) (← reifyBV w b)
    if isIntTy ty then return .lt .int (← reifyI a) (← reifyI b)
    if isRealTy ty then return .lt .real (← reifyR a) (← reifyR b)
  | (``LE.le, #[ty, _, a, b]) =>
    if let some w ← bvWidth? ty then return .bvule w (← reifyBV w a) (← reifyBV w b)
    if isIntTy ty then return .le .int (← reifyI a) (← reifyI b)
    if isRealTy ty then return .le .real (← reifyR a) (← reifyR b)
  | (``GT.gt, #[ty, _, a, b]) =>
    if let some w ← bvWidth? ty then return .bvult w (← reifyBV w b) (← reifyBV w a)
    if isIntTy ty then return .lt .int (← reifyI b) (← reifyI a)
    if isRealTy ty then return .lt .real (← reifyR b) (← reifyR a)
  | (``GE.ge, #[ty, _, a, b]) =>
    if let some w ← bvWidth? ty then return .bvule w (← reifyBV w b) (← reifyBV w a)
    if isIntTy ty then return .le .int (← reifyI b) (← reifyI a)
    if isRealTy ty then return .le .real (← reifyR b) (← reifyR a)
  | _ => pure ()
  if e.isArrow then
    let a := e.bindingDomain!
    let b := e.bindingBody!
    if (← isProp a) && (← isProp b) then return .imp (← reifyB a) (← reifyB b)
  if let .forallE n d b _ := e then
    if let some f ← reifyAll n d b then return f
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
  | .bv w => mkApp (mkConst ``GS.bv) (mkNatLit w)

def BvOp.toExpr : BvOp → Expr
  | .and => mkConst ``BvOp.and
  | .or => mkConst ``BvOp.or
  | .xor => mkConst ``BvOp.xor
  | .add => mkConst ``BvOp.add
  | .sub => mkConst ``BvOp.sub
  | .mul => mkConst ``BvOp.mul
  | .urem => mkConst ``BvOp.urem
  | .shl => mkConst ``BvOp.shl
  | .lshr => mkConst ``BvOp.lshr
  | .udiv => mkConst ``BvOp.udiv

/-- `rfl : n = n`, standing for a width equation that holds by computation. -/
def natRefl (n : Nat) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit n)

mutual
def Tm.toExpr : {s : GS} → Tm s → Expr
  | _, .atom s i => mkApp2 (mkConst ``Tm.atom) s.toExpr (mkNatLit i)
  | _, .bvar s i => mkApp2 (mkConst ``Tm.bvar) s.toExpr (mkNatLit i)
  | _, .all s f => mkApp2 (mkConst ``Tm.all) s.toExpr f.toExpr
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
  | _, .bvlit w k => mkApp2 (mkConst ``Tm.bvlit) (mkNatLit w) (mkNatLit k)
  | _, .bveq w a b => mkApp3 (mkConst ``Tm.bveq) (mkNatLit w) a.toExpr b.toExpr
  | _, .bvult w a b => mkApp3 (mkConst ``Tm.bvult) (mkNatLit w) a.toExpr b.toExpr
  | _, .bvule w a b => mkApp3 (mkConst ``Tm.bvule) (mkNatLit w) a.toExpr b.toExpr
  | _, .bvnot w a => mkApp2 (mkConst ``Tm.bvnot) (mkNatLit w) a.toExpr
  | _, .bvneg w a => mkApp2 (mkConst ``Tm.bvneg) (mkNatLit w) a.toExpr
  | _, .bvop op w a b => mkApp4 (mkConst ``Tm.bvop) op.toExpr (mkNatLit w) a.toExpr b.toExpr
  | _, .concat w v u _ a b => mkAppN (mkConst ``Tm.concat)
      #[mkNatLit w, mkNatLit v, mkNatLit u, natRefl u, a.toExpr, b.toExpr]
  | _, .extract w hi lo u _ a => mkAppN (mkConst ``Tm.extract)
      #[mkNatLit w, mkNatLit hi, mkNatLit lo, mkNatLit u, natRefl u, a.toExpr]
  | _, .zext w v a => mkApp3 (mkConst ``Tm.zext) (mkNatLit w) (mkNatLit v) a.toExpr
  | _, .sext w v a => mkApp3 (mkConst ``Tm.sext) (mkNatLit w) (mkNatLit v) a.toExpr
  | _, .uaddo w a b => mkApp3 (mkConst ``Tm.uaddo) (mkNatLit w) a.toExpr b.toExpr
  | _, .nego w a => mkApp2 (mkConst ``Tm.nego) (mkNatLit w) a.toExpr

def Args.toExpr : Args → Expr
  | .nil => mkConst ``Args.nil
  | .cons s a rest => mkApp3 (mkConst ``Args.cons) s.toExpr a.toExpr rest.toExpr
end

def hypsToExpr (hs : List BForm) : Expr :=
  let bf := mkApp (mkConst ``Tm) (mkConst ``GS.prop)
  hs.foldr (fun f acc => mkApp3 (mkConst ``List.cons [Level.zero]) bf f.toExpr acc)
    (mkApp (mkConst ``List.nil [Level.zero]) bf)

mutual
/-- Whether a goal term has a binder. -/
def Tm.hasAll : {s : GS} → Tm s → Bool
  | _, .all _ _ => true
  | _, .not f | _, .neg _ f | _, .toReal f => f.hasAll
  | _, .and f g | _, .or f g | _, .imp f g | _, .iff f g | _, .eq _ f g | _, .ueq _ f g
  | _, .lt _ f g | _, .le _ f g | _, .add _ f g | _, .sub _ f g | _, .mul _ f g =>
    f.hasAll || g.hasAll
  | _, .app _ _ args => args.hasAll
  | _, _ => false
def Args.hasAll : Args → Bool
  | .nil => false
  | .cons _ a rest => a.hasAll || rest.hasAll
end

/-! ## The tactic skeleton -/

/-- What the front end hands a producer: the reified hypotheses and their
expression, and the atoms. -/
structure Goal where
  hyps : List BForm
  hypsE : Expr
  atoms : Atoms

/-- The universe of the goal's uninterpreted sorts (`Sort u`): the level at
which a producer's refutation theorem (`∀ V : Val.{u}, …`) is applied. -/
def Goal.lvl (g : Goal) : Level := g.atoms.ulvl.getD Level.one

/-- Prove `c = true` (a closed Boolean) by `native_decide`. -/
def nativeDecide (c : Expr) : TacticM Expr := do
  let ty ← mkEq c (mkConst ``Bool.true)
  let mv ← mkFreshExprMVar ty
  let gs ← Tactic.run mv.mvarId! (evalTactic (← `(tactic| native_decide)))
  unless gs.isEmpty do throwError "native_decide left goals"
  instantiateMVars mv

/-- `xs`, of type `ty`, as a `Lean.RArray`: a decision tree over the index, in
which the kernel finds a place in logarithmic time (a list takes linear time,
and a reading looks up every atom it meets). Empty, it holds `dflt`. -/
def tree (ty dflt : Expr) (xs : Array Expr) : MetaM Expr :=
  if h : 0 < xs.size then (RArray.ofArray xs h).toExpr ty id
  else (RArray.leaf dflt).toExpr ty id

/-- `xs` as a function of the index, `fun i => xs[i]`. -/
def treeFun (ty dflt : Expr) (xs : Array Expr) : MetaM Expr := do
  return mkLambda `i .default (mkConst ``Nat)
    (mkApp3 (mkConst ``RArray.get [← getDecLevel ty]) ty (← tree ty dflt xs) (.bvar 0))

/-- Function `j` as a function of its argument list: `fun l => g (l[0] …) …`,
with each argument read back at its kind and the result wrapped at its. -/
def funLambda (lu : Level) (U : Expr) (tys wit : Array Expr) (g : Expr) (ks : Array ArgKind)
    (r : ResKind) : Expr :=
  let gval := mkApp (mkConst ``GVal [lu]) U
  let dflt := mkApp2 (mkConst ``GVal.int [lu]) U (Lean.toExpr (0 : Int))
  let nth (k : Nat) : Expr :=
    mkAppN (mkConst ``List.getD [lu]) #[gval, .bvar 0, mkNatLit k, dflt]
  let arg (k : Nat) : Expr := match ks[k]! with
    | .prop => mkApp2 (mkConst ``GVal.toProp [lu]) U (nth k)
    | .int => mkApp2 (mkConst ``GVal.toInt [lu]) U (nth k)
    | .nat => mkApp (mkConst ``Int.toNat) (mkApp2 (mkConst ``GVal.toInt [lu]) U (nth k))
    | .real => mkApp2 (mkConst ``GVal.toReal [lu]) U (nth k)
    | .usort j => mkApp2 (mkConst ``Box.down [lu]) tys[j]!
        (mkApp4 (mkConst ``GVal.toU [lu]) U (mkNatLit j)
          (mkApp2 (mkConst ``Box.up [lu]) tys[j]! wit[j]!) (nth k))
    | .bv w => mkApp3 (mkConst ``GVal.toBv [lu]) U (mkNatLit w) (nth k)
  let body := mkAppN g ((List.range ks.size).map arg).toArray
  let body := match r with
    | .prop | .int | .real => body
    | .usort j => mkApp2 (mkConst ``Box.up [lu]) tys[j]! body
    | .bv w => mkApp3 (mkConst ``GVal.bv [lu]) U (mkNatLit w) body
    | .nat => natCast body
    | .bool => mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) body (mkConst ``Bool.true)
  mkLambda `l .default (mkApp (mkConst ``List [lu]) gval) body

def GS.renameSorts (π : Nat → Nat) : GS → GS
  | .usort j => .usort (π j)
  | s => s

mutual
def Tm.renameSorts (π : Nat → Nat) : {s : GS} → Tm s → Tm (s.renameSorts π)
  | _, .atom s i => .atom (s.renameSorts π) i
  | _, .bvar s i => .bvar (s.renameSorts π) i
  | _, .all s f => .all (s.renameSorts π) (f.renameSorts π)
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
  | _, .bvlit w k => .bvlit w k
  | _, .bveq w a b => .bveq w (a.renameSorts π) (b.renameSorts π)
  | _, .bvult w a b => .bvult w (a.renameSorts π) (b.renameSorts π)
  | _, .bvule w a b => .bvule w (a.renameSorts π) (b.renameSorts π)
  | _, .bvnot w a => .bvnot w (a.renameSorts π)
  | _, .bvneg w a => .bvneg w (a.renameSorts π)
  | _, .bvop op w a b => .bvop op w (a.renameSorts π) (b.renameSorts π)
  | _, .concat w v u h a b => .concat w v u h (a.renameSorts π) (b.renameSorts π)
  | _, .extract w hi lo u h a => .extract w hi lo u h (a.renameSorts π)
  | _, .zext w v a => .zext w v (a.renameSorts π)
  | _, .sext w v a => .sext w v (a.renameSorts π)
  | _, .uaddo w a b => .uaddo w (a.renameSorts π) (b.renameSorts π)
  | _, .nego w a => .nego w (a.renameSorts π)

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
      utys := place a.utys (mkConst ``PUnit [g.lvl])
      uwit := place a.uwit (mkConst ``PUnit.unit [g.lvl]) } }

/-- `∃` out of a disjunction, for prenexing: the type must be inhabited. -/
theorem or_exists_prenex {α : Sort _} [Nonempty α] {b : Prop} {p : α → Prop} :
    (b ∨ ∃ x, p x) ↔ ∃ x, b ∨ p x :=
  ⟨fun h => h.elim (fun hb => let ⟨a⟩ := ‹Nonempty α›; ⟨a, .inl hb⟩)
      (fun ⟨x, hx⟩ => ⟨x, .inr hx⟩),
    fun ⟨x, h⟩ => h.elim .inl (fun h => .inr ⟨x, h⟩)⟩

theorem exists_or_prenex {α : Sort _} [Nonempty α] {b : Prop} {p : α → Prop} :
    ((∃ x, p x) ∨ b) ↔ ∃ x, p x ∨ b := by
  rw [or_comm, or_exists_prenex]; simp only [or_comm]

/-- The hypotheses that mention a quantifier, named (an inaccessible one is
given a name first). -/
def quantHyps : TacticM (Array Ident) := do
  let mut out := #[]
  for d in ← (← getMainGoal).withContext getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ← (← getMainGoal).withContext (isProp ty) do continue
    let q := ty.find? fun e => e.isAppOf ``Exists || (e.isForall && !e.isArrow)
    if q.isNone && !(ty.isForall && !ty.isArrow) then continue
    let mut n := d.userName
    if n.hasMacroScopes then
      n := (← (← getMainGoal).withContext getLCtx).getUnusedName `hq
      replaceMainGoal [← (← getMainGoal).rename d.fvarId n]
    out := out.push (mkIdent n)
  return out

/-- A hypothesis `∀ x…, ∃ y, …` to Skolemize, by its user name. -/
def skolemTarget? : TacticM (Option Name) := do
  let g ← getMainGoal
  g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      unless ty.isForall do continue
      unless ← isProp ty do continue
      let found ← forallTelescopeReducing ty fun xs body => do
        return xs.size > 0 && (← whnfR body).isAppOf ``Exists
      if found && !d.userName.hasMacroScopes then return some d.userName
      if found then
        -- an inaccessible name: give it one first
        let n := (← getLCtx).getUnusedName `hq
        let g' ← (← getMainGoal).rename d.fvarId n
        replaceMainGoal [g']
        return some n
    return none

/-- A lemma's instances at the goal's types: each leading type binder
instantiated by each candidate type in turn, each instance binder by
synthesis. A lemma without type binders is itself. Results with anything left
uninstantiated are dropped. -/
partial def monoInsts (cands : Array Expr) (e : Expr) (fuel : Nat := 3) : MetaM (Array Expr) := do
  match ← whnfR (← inferType e) with
  | .forallE _ A _ bi =>
    if (← whnfR A).isSort && !A.isProp then
      if fuel == 0 then return #[]
      let mut out := #[]
      for T in cands do
        let saved ← saveState
        try
          if ← isDefEq (← inferType T) A then
            for r in ← monoInsts cands (mkApp e T) (fuel - 1) do
              let r ← instantiateMVars r
              unless r.hasMVar do out := out.push r
        catch _ => pure ()
        saved.restore
      return out
    else if bi.isInstImplicit then
      match ← trySynthInstance A with
      | .some inst => monoInsts cands (mkApp e inst) fuel
      | _ => return #[]
    else return #[e]
  | _ => return #[e]

/-- Add a lemma named by a hint at the goal's types, if it quantifies over
types (`mul_assoc`, over any semigroup); `false` if it does not. -/
def monoHint (h : Term) : TacticM Bool := do
  unless h.raw.isIdent do return false
  let some c ← (try some <$> realizeGlobalConstNoOverloadWithInfo h.raw catch _ => pure none)
    | return false
  let g ← getMainGoal
  g.withContext do
    let e ← mkConstWithFreshMVarLevels c
    let .forallE _ A _ _ ← whnfR (← inferType e) | return false
    unless (← whnfR A).isSort && !A.isProp do return false
    -- the candidates: the goal's types
    let mut cands := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || d.isLet then continue
      if let .sort l ← whnfR d.type then
        if l.normalize != .zero then cands := cands.push d.toExpr
    let rs ← monoInsts cands e
    if rs.isEmpty then return false
    let mut g := g
    for r in rs do
      let (_, g') ← (← g.assert `hmono (← instantiateMVars (← inferType r)) r).intro1P
      g := g'
    replaceMainGoal [g]
    return true

universe u

-- The kernel checks a concrete list of terms. Using the primitive recursors
-- here avoids reducing the course-of-values recursion generated for
-- `Tm.denote` and `Args.denote` at every node. Both recursors take the same
-- cases. At a binder we defer to the original meaning with its extended
-- environment. When extending Hermeneia's goal syntax, add the corresponding
-- case here. `readTm_eq` checks it against the denotation in Reflect.lean.
section
local macro "foldReading " recFn:ident v:ident e:ident t:ident : term =>
  `(let V := $v
    let E := $e
    $recFn (motive_1 := fun s _ => s.carrier V.U)
      (motive_2 := fun _ => List (GVal V.U))
      (atom := fun s i => V.atom s i)
      (bvar := fun s i => GVal.as V.ud s (E.getD i default))
      (all := fun s body _ => (Tm.all s body).denote V E)
      (tt := ⟨True⟩)
      (ff := ⟨False⟩)
      (not := fun _ a => ⟨¬ a.down⟩)
      (and := fun _ _ a b => ⟨a.down ∧ b.down⟩)
      (or := fun _ _ a b => ⟨a.down ∨ b.down⟩)
      (imp := fun _ _ a b => ⟨a.down → b.down⟩)
      (iff := fun _ _ a b => ⟨a.down ↔ b.down⟩)
      (eq := fun _ _ _ a b => ⟨a.down = b.down⟩)
      (ueq := fun _ _ _ a b => ⟨a.down = b.down⟩)
      (lt := fun n _ _ a b => ⟨NS.lt n a.down b.down⟩)
      (le := fun n _ _ a b => ⟨NS.le n a.down b.down⟩)
      (num := fun n k => ⟨NS.ofInt n k⟩)
      (add := fun n _ _ a b => ⟨NS.add n a.down b.down⟩)
      (sub := fun n _ _ a b => ⟨NS.sub n a.down b.down⟩)
      (mul := fun n _ _ a b => ⟨NS.mul n a.down b.down⟩)
      (neg := fun n _ a => ⟨NS.neg n a.down⟩)
      (toReal := fun _ a => ⟨((a.down : Int) : ℝ)⟩)
      (app := fun f s _ args => V.fn f s args)
      (bvlit := fun w k => ⟨BitVec.ofNat w k⟩)
      (bveq := fun _ _ _ a b => ⟨a.down = b.down⟩)
      (bvult := fun _ _ _ a b => ⟨a.down < b.down⟩)
      (bvule := fun _ _ _ a b => ⟨a.down ≤ b.down⟩)
      (bvnot := fun _ _ a => ⟨~~~a.down⟩)
      (bvneg := fun _ _ a => ⟨-a.down⟩)
      (bvop := fun op _ _ _ a b => ⟨op.denote a.down b.down⟩)
      (concat := fun _ _ _ h _ _ a b => ⟨h ▸ (a.down ++ b.down)⟩)
      (extract := fun _ hi lo _ h _ a => ⟨h ▸ a.down.extractLsb hi lo⟩)
      (zext := fun _ v _ a => ⟨a.down.setWidth v⟩)
      (sext := fun _ v _ a => ⟨a.down.signExtend v⟩)
      (uaddo := fun _ _ _ a b => ⟨a.down.uaddOverflow b.down = true⟩)
      (nego := fun _ _ a => ⟨a.down.negOverflow = true⟩)
      (nil := [])
      (cons := fun s _ _ a rest => GVal.of s a :: rest)
      $t)

private noncomputable def readTm (V : Val.{u}) (E : List (GVal V.U)) {s : GS}
    (t : Tm s) : s.carrier V.U :=
  foldReading Tm.rec V E t

private noncomputable def readArgs (V : Val.{u}) (E : List (GVal V.U)) (l : Args) :
    List (GVal V.U) :=
  foldReading Args.rec V E l
end

private noncomputable def readHyps (V : Val.{u}) (hyps : List BForm) : Prop :=
  List.rec (motive := fun _ => Prop) True (fun (f : BForm) _ a => (readTm V [] f).down ∧ a) hyps

private theorem readTm_eq (V : Val.{u}) (E : List (GVal V.U)) {s : GS} (t : Tm s) :
    readTm V E t = t.denote V E := by
  induction t using Tm.rec (motive_2 := fun l => readArgs V E l = l.denote V E) <;>
    first
    | rfl
    | simp only [readTm, readArgs, Tm.denote, Args.denote] at *
      simp only [*]

private theorem readHyps_sound (V : Val.{u}) (hs : List BForm) (h : readHyps V hs) :
    AllHold V hs := by
  induction hs with
  | nil => exact True.intro
  | cons hd tl ih =>
    change (readTm V [] hd).down ∧ readHyps V tl at h
    rw [readTm_eq] at h
    exact ⟨h.1, ih h.2⟩

-- Build these two simp sets once when loading the module. The first one is
-- used on every goal. In the second we fix the target of the casts to ℝ.
attribute [hermeneia_normalize] Bool.and_eq_true Bool.or_eq_true Bool.not_eq_true'
attribute [hermeneia_normalize ←] Bool.not_eq_true
attribute [hermeneia_normalize] decide_eq_true_eq decide_eq_false_iff_not beq_iff_eq bne_iff_ne
  abs_eq_max_neg Int.dvd_iff_emod_eq_zero Nat.dvd_iff_mod_eq_zero ite_prop_iff_or
  Int.max_def Int.min_def max_def min_def eq_iff_iff gt_iff_lt ge_iff_le ne_eq
attribute [hermeneia_normalize ←] Int.ofNat_lt Int.ofNat_le Int.ofNat_inj
attribute [hermeneia_normalize] Nat.cast_ite
  BitVec.rotateLeft BitVec.rotateLeftAux BitVec.rotateRight BitVec.rotateRightAux

@[hermeneia_rat] private theorem rat_lt {p q : ℚ} : p < q ↔ (p : ℝ) < q :=
  (Rat.cast_lt (K := ℝ)).symm

@[hermeneia_rat] private theorem rat_le {p q : ℚ} : p ≤ q ↔ (p : ℝ) ≤ q :=
  (Rat.cast_le (K := ℝ)).symm

@[hermeneia_rat] private theorem rat_eq {p q : ℚ} : p = q ↔ (p : ℝ) = q :=
  (Rat.cast_inj (α := ℝ)).symm

/-- Run a reflective producer on the main goal. `produce g` returns a proof
of `∀ V, AllHold V g'.hyps → False`, and the goal `g'` it was stated for: `g`
itself, or `g` with its uninterpreted sorts renumbered. -/
def reflectWith (produce : Goal → TacticM (Expr × Goal)) (hints : Array Term := #[]) :
    TacticM Unit := do
  evalTactic (← `(tactic| intros))
  -- the hints, as hypotheses: a lemma with implicit arguments Lean cannot
  -- fill is taken whole (`@h`); one the reader cannot use is an atom. A hint
  -- naming a definition is unfolded instead, with `@[hermeneia_unfold]`'s
  let mut unfolds : Array Ident := #[]
  for h in hints do
    if h.raw.isIdent then
      if let some c ← (try some <$> realizeGlobalConstNoOverload h.raw catch _ => pure none) then
        if let some (.defnInfo d) := (← getEnv).find? c then
          unless ← isProp d.type do
            unfolds := unfolds.push (mkIdent c)
            continue
    if ← monoHint h then continue
    try evalTactic (← `(tactic| have := $h))
    catch e =>
      if h.raw.isIdent then evalTactic (← `(tactic| have := @$(⟨h.raw⟩)))
      else throw e
  -- local definitions (`let`) unfolded, so their values are read
  try evalTactic (← `(tactic| simp only [] at *)) catch _ => pure ()
  -- the definitions to unfold: the hints that name one, and the simp set
  if !(← getGoals).isEmpty then
    try evalTactic (← `(tactic| simp only [hermeneia_unfold, $[$unfolds:ident],*] at *))
    catch _ => pure ()
  if (← getGoals).isEmpty then return
  let g ← getMainGoal
  let g ← g.withContext do
    let mut g := g
    for d in ← getLCtx do
      if d.isImplementationDetail || d.isLet then continue
      if ← isProp d.type then
        g ← g.replaceLocalDeclDefEq d.fvarId (← zetaReduce (← instantiateMVars d.type))
    g.replaceTargetDefEq (← zetaReduce (← instantiateMVars (← g.getType)))
  replaceMainGoal [g]
  unless (← getMainTarget).isConstOf ``False do
    evalTactic (← `(tactic| refine Classical.byContradiction fun _ => ?_))
  -- `Bool` facts to propositions, `Nat` comparisons to `Int`, `abs`/`max`/`min`
  -- to `if`, divisibility to `%`, a `Prop`-valued `if` to its two cases, the
  -- cast `Nat → Int` into an `if`'s branches, bit-vector rotations to shifts:
  -- rewriting with proofs, so nothing is trusted
  try evalTactic (← `(tactic| simp only [hermeneia_normalize] at *))
  catch _ => pure ()
  -- quantifiers: each quantified hypothesis in negation normal form, its
  -- existentials moved outwards through `∧` and `∨`, existential hypotheses
  -- taken apart and `∀ … ∃` Skolemized (by `Classical.choose`): only
  -- universals are left, all at positive polarity, as binders
  if !(← getGoals).isEmpty then
    let hs ← quantHyps
    unless hs.isEmpty do
      try evalTactic (← `(tactic| simp only [iff_iff_implies_and_implies, imp_iff_not_or,
          not_and_or, not_or, not_imp, not_not, not_forall, not_exists, exists_prop,
          ← exists_and_left, ← exists_and_right, or_exists_prenex, exists_or_prenex]
          at $hs*))
      catch _ => pure ()
  if !(← getGoals).isEmpty then
    try evalTactic (← `(tactic| casesm* ∃ _, _)) catch _ => pure ()
    for _ in [:16] do
      let some h ← skolemTarget? | break
      let lctx ← (← getMainGoal).withContext getLCtx
      let fn := lctx.getUnusedName `sk
      let f ← `(Mathlib.Tactic.Choose.chooseBinder| $(mkIdent fn):ident)
      let hf ← `(Mathlib.Tactic.Choose.chooseBinder| $(mkIdent (lctx.getUnusedName `hsk)):ident)
      let hId := mkIdent h
      try evalTactic (← `(tactic| choose $f $hf using $hId)) catch _ => break
      try evalTactic (← `(tactic| casesm* ∃ _, _)) catch _ => pure ()
  -- a universal over `Nat` as one over the non-negative integers; under the
  -- guard, `↑z.toNat` is `z`
  if !(← getGoals).isEmpty then
    try evalTactic (← `(tactic| (
        simp only [forall_nat_int] at *
        try simp (config := { contextual := true }) only [Int.toNat_of_nonneg, Nat.cast_add,
          Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.cast_succ] at *)))
    catch _ => pure ()
  -- `ℚ` facts to `ℝ` facts, casts pushed to the atoms: the reader reads `ℝ`
  if !(← getGoals).isEmpty then
    try evalTactic (← `(tactic| (
        simp only [hermeneia_rat] at *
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
    let (refuter, g') ← produce { hyps, hypsE, atoms := st }
    let hypsE := g'.hypsE
    st := g'.atoms
    -- the assignment: atom `i` is the `i`-th term read from the goal
    let n := st.exprs.size
    let real0 ← realOfInt 0
    let table (srt : GS) (ty dflt : Expr) : MetaM Expr :=
      treeFun ty dflt ((Array.range n).map fun i =>
        if st.sorts[i]! == srt then st.exprs[i]! else dflt)
    let vp ← table .prop (mkSort Level.zero) (mkConst ``True)
    let vz ← table (.num .int) (mkConst ``Int) (Lean.toExpr (0 : Int))
    let vr ← table (.num .real) (mkConst ``Real) real0
    -- the uninterpreted sorts' types, and their table
    let lu := g'.lvl
    let L ← mkListLit (mkSort lu) st.utys.toList
    let U := mkApp (mkConst ``tyAt [lu]) L
    -- function `j`, in the table of its result's sort
    let listG := mkApp (mkConst ``List [lu]) (mkApp (mkConst ``GVal [lu]) U)
    let nf := st.funcs.size
    let lam (j : Nat) : Expr :=
      funLambda lu U st.utys st.uwit st.funcs[j]! st.funArgs[j]! st.funRes[j]!
    let ftable (srt : GS) (ty dflt : Expr) : MetaM Expr := do
      let fty := Expr.forallE `l listG ty .default
      let f0 := mkLambda `l .default listG dflt
      treeFun fty f0 ((Array.range nf).map fun j =>
        if st.funRes[j]!.gs == srt then lam j else f0)
    let fp ← ftable .prop (mkSort Level.zero) (mkConst ``False)
    let fz ← ftable (.num .int) (mkConst ``Int) (Lean.toExpr (0 : Int))
    let fr ← ftable (.num .real) (mkConst ``Real) real0
    let mut tab := mkApp (mkConst ``UTab.nil [lu]) L
    for j' in [:st.utys.size] do
      let j := st.utys.size - 1 - j'
      let T := st.utys[j]!
      let d := st.uwit[j]!
      let box (x : Expr) := mkApp2 (mkConst ``Box.up [lu]) T x
      let rest ← mkListLit (mkSort lu) (st.utys.toList.drop (j + 1))
      let atoms ← tree (mkApp (mkConst ``Box [lu]) T) (box d) ((Array.range n).map fun i =>
        box (if st.sorts[i]! == .usort j then st.exprs[i]! else d))
      let fty := Expr.forallE `l listG (mkApp (mkConst ``Box [lu]) T) .default
      let f0 := mkLambda `l .default listG (box d)
      let fns ← tree fty f0 ((Array.range nf).map fun f =>
        if st.funRes[f]!.gs == .usort j then lam f else f0)
      tab := mkAppN (mkConst ``UTab.cons [lu]) #[L, T, rest, d, atoms, fns, tab]
    -- bit-vector atoms and functions: one table of `GVal`s each, read back at
    -- each width by `GVal.toBv`, which reduces to the atom
    let gvalT := mkApp (mkConst ``GVal [lu]) U
    let gv0 := mkApp2 (mkConst ``GVal.int [lu]) U (Lean.toExpr (0 : Int))
    let vb ← treeFun gvalT gv0 ((Array.range n).map fun i => match st.sorts[i]! with
      | .bv w => mkApp3 (mkConst ``GVal.bv [lu]) U (mkNatLit w) st.exprs[i]!
      | _ => gv0)
    let fbty := Expr.forallE `l listG gvalT .default
    let fb0 := mkLambda `l .default listG gv0
    let fb ← treeFun fbty fb0 ((Array.range nf).map fun j => match st.funRes[j]! with
      | .bv _ => lam j
      | _ => fb0)
    let V := mkAppN (mkConst ``Val.ofTables [lu]) #[L, tab, vp, vz, vr, fp, fz, fr, vb, fb]
    -- `⟨h₁, …, trivial⟩ : readHyps V hyps`, checked by unfolding
    let mut pf := mkConst ``True.intro
    let mut pty := mkConst ``True
    for (h, _) in hs.reverse do
      let hty ← inferType h
      pf := mkApp4 (mkConst ``And.intro) hty pty h pf
      pty := mkApp2 (mkConst ``And) hty pty
    let want := mkApp2 (mkConst ``readHyps [lu]) V hypsE
    -- a lemma of its own, which the kernel checks here and once: it unfolds the
    -- reading much faster than `isDefEq`, and a mismatch fails the tactic rather
    -- than the theorem. `isDefEq` is tried only if the kernel does not agree
    let holds ← try
        withOptions (Elab.async.set · false) <|
          mkAuxTheorem (← instantiateMVars want) (← instantiateMVars pf) (cache := false)
      catch _ =>
        unless ← isDefEq want pty do
          throwError "the hypotheses do not match their reading (a bug in the reifier)"
        mkExpectedTypeHint pf want
    let holds := mkApp3 (mkConst ``readHyps_sound [lu]) V hypsE holds
    g.assign (mkApp2 refuter V holds)
    replaceMainGoal []

end Hermeneia.Cpc.Reflect

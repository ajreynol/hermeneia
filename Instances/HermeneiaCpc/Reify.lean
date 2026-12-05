import Lean
import HermeneiaCpc.Reflect

/-!
# Reading a goal into `BForm`s, for any producer

The front half of the `telos` and `kairos` tactics. After `intros` (and, if the
goal is not `False`, `Classical.byContradiction`), every hypothesis that is a
proposition is read into a `BForm`: `∧ ∨ ¬ → ↔ True False`, `= ≠ < ≤ > ≥` on
`Int`, `+ - *` and negation on `Int`, integer literals. Any other proposition is
a Boolean atom, any other integer term an integer atom. Atoms share one index
space, so a producer can name atom `i` `x{i}` or `p{i}` without clashes.

Nothing here is trusted: `refute`'s conclusion is checked by the kernel
against the hypotheses themselves (`AllHold` must unfold to them).
-/

open Lean Meta Elab Tactic

namespace Hermeneia.Cpc.Reflect

structure Atoms where
  exprs : Array Expr := #[]
  isProp : Array Bool := #[]
  /-- Proofs of facts about atoms, added when the atom is first met: `0 ≤ ↑n`
  for a natural number, the two branches of an `if`, division identities. Each
  is read like a hypothesis. -/
  facts : Array Expr := #[]
  /-- Function symbols: the head, its number of integer arguments, and whether
  it is a predicate (`Int → … → Prop`) rather than an integer function. -/
  funcs : Array Expr := #[]
  funArity : Array Nat := #[]
  funPred : Array Bool := #[]

abbrev ReifyM := StateRefT Atoms MetaM

/-- The atom of `e`, and whether it is new. -/
def atomIdx' (e : Expr) (prop : Bool) : ReifyM (Nat × Bool) := do
  let s ← get
  for h : i in [:s.exprs.size] do
    if s.isProp[i]! == prop then
      if s.exprs[i] == e then return (i, false)
      if ← withReducible (isDefEq s.exprs[i] e) then return (i, false)
  set { s with exprs := s.exprs.push e, isProp := s.isProp.push prop }
  return (s.exprs.size, true)

def atomIdx (e : Expr) (prop : Bool) : ReifyM Nat := return (← atomIdx' e prop).1

def funIdx (g : Expr) (k : Nat) (pred : Bool) : ReifyM Nat := do
  let s ← get
  for h : i in [:s.funcs.size] do
    if s.funPred[i]! == pred && s.funArity[i]! == k then
      if s.funcs[i] == g then return i
      if ← withReducible (isDefEq s.funcs[i] g) then return i
  set { s with funcs := s.funcs.push g, funArity := s.funArity.push k, funPred := s.funPred.push pred }
  return s.funcs.size

/-- `Int → … → Int` (or `→ Prop`), with `k` arguments. -/
def arrowTy (k : Nat) (r : Expr) : Expr := Id.run do
  let mut t := r
  for _ in [:k] do t := .forallE `a (mkConst ``Int) t .default
  return t

/-- `e` as a function symbol applied to one to three integer arguments. -/
def appHead? (e : Expr) (pred : Bool) : ReifyM (Option (Nat × Array Expr)) := do
  let args := e.getAppArgs
  let fn := e.getAppFn
  for k in [3, 2, 1] do
    if k ≤ args.size then
      let g := mkAppN fn (args.extract 0 (args.size - k))
      let want := arrowTy k (if pred then mkSort Level.zero else mkConst ``Int)
      let ok ← try withReducible (isDefEq (← inferType g) want) catch _ => pure false
      if ok then return some (← funIdx g k pred, args.extract (args.size - k) args.size)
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
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[ty, n, _]) => if isNatTy ty then n.rawNatLit? <|> n.nat? else none
  | _ => e.rawNatLit?

def isIntTy (ty : Expr) : Bool := ty.isConstOf ``Int

/-- A literal `n : Int` (`OfNat.ofNat Int n _`, or `Int.ofNat n`). -/
def intLit? (e : Expr) : Option Int :=
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[ty, n, _]) => if isIntTy ty then (n.rawNatLit? <|> n.nat?).map Int.ofNat else none
  | (``Int.ofNat, #[n]) => (n.rawNatLit? <|> n.nat?).map Int.ofNat
  | _ => none

mutual

/-- A natural-number term `e`, read as the integer `castE = ↑e`. Casts of `+`,
`*`, successor, literals, `/` and `%` are definitionally the integer operations,
so no proof step is needed; anything else is an integer atom with `0 ≤ ↑e`. -/
partial def reifyN (e castE : Expr) : ReifyM IExpr := do
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[ty, _, _, _, a, b]) =>
    if isNatTy ty then return .add (← reifyN a (natCast a)) (← reifyN b (natCast b))
  | (``HMul.hMul, #[ty, _, _, _, a, b]) =>
    if isNatTy ty then return .mul (← reifyN a (natCast a)) (← reifyN b (natCast b))
  | (``Nat.succ, #[a]) => return .add (← reifyN a (natCast a)) (.num 1)
  | (``HDiv.hDiv, #[ty, _, _, _, a, b]) =>
    if isNatTy ty && (natLit? b).any (· > 0) then
      return ← reifyI (← mkAppM ``HDiv.hDiv #[natCast a, mkIntLit ((natLit? b).getD 0)])
  | (``HMod.hMod, #[ty, _, _, _, a, b]) =>
    if isNatTy ty && (natLit? b).any (· > 0) then
      return ← reifyI (← mkAppM ``HMod.hMod #[natCast a, mkIntLit ((natLit? b).getD 0)])
  | (``HSub.hSub, #[ty, _, _, _, a, b]) =>
    if isNatTy ty then
      let (i, new) ← atomIdx' castE false
      if new then
        addFact (mkApp (mkConst ``Int.natCast_nonneg) e)
        addFact (mkApp2 (mkConst ``natSub_cases) a b)
      return .atom i
  | _ => pure ()
  match natLit? e with
  | some k => return .num k
  | none =>
    let (i, new) ← atomIdx' castE false
    if new then addFact (mkApp (mkConst ``Int.natCast_nonneg) e)
    return .atom i

partial def reifyI (e : Expr) : ReifyM IExpr := do
  match e.getAppFnArgs with
  | (``Nat.cast, #[ty, _, n]) => if isIntTy ty then return ← reifyN n e
  | (``Int.ofNat, #[n]) => if (intLit? e).isNone then return ← reifyN n e
  | (``ite, #[ty, c, inst, a, b]) =>
    if isIntTy ty then
      let (i, new) ← atomIdx' e false
      if new then
        addFact (← withLocalDeclD `h c fun h => do
          mkLambdaFVars #[h] (← mkAppOptM ``ite_eq_left #[c, inst, h, ty, a, b]))
        addFact (← withLocalDeclD `h (mkNot c) fun h => do
          mkLambdaFVars #[h] (← mkAppOptM ``ite_eq_right #[c, inst, h, ty, a, b]))
      return .atom i
  | (``HDiv.hDiv, #[ty, _, _, _, a, k]) =>
    if isIntTy ty && (intLit? k).any (· > 0) then
      let (i, new) ← atomIdx' e false
      if new then addFact (← divFact a k)
      return .atom i
  | (``HMod.hMod, #[ty, _, _, _, a, k]) =>
    if isIntTy ty && (intLit? k).any (· > 0) then
      let (i, new) ← atomIdx' e false
      if new then addFact (← divFact a k)
      return .atom i
  | (``HAdd.hAdd, #[ty, _, _, _, a, b]) => if isIntTy ty then return .add (← reifyI a) (← reifyI b)
  | (``HSub.hSub, #[ty, _, _, _, a, b]) => if isIntTy ty then return .sub (← reifyI a) (← reifyI b)
  | (``HMul.hMul, #[ty, _, _, _, a, b]) => if isIntTy ty then return .mul (← reifyI a) (← reifyI b)
  | (``Neg.neg, #[ty, _, a]) =>
    -- `-3` stays negation of `3`: both producers write it so
    if isIntTy ty then return .neg (← reifyI a)
  | _ => pure ()
  match intLit? e with
  | some k => return .num k
  | none =>
    match ← appHead? e false with
    | some (f, args) => match args.size with
      | 1 => return .app1 f (← reifyI args[0]!)
      | 2 => return .app2 f (← reifyI args[0]!) (← reifyI args[1]!)
      | _ => return .app3 f (← reifyI args[0]!) (← reifyI args[1]!) (← reifyI args[2]!)
    | none => return .atom (← atomIdx e false)

partial def divFact (a k : Expr) : ReifyM Expr := do
  let pos ← mkDecideProof (← mkAppM ``LT.lt #[mkIntLit 0, k])
  return mkApp3 (mkConst ``divmod_facts) a k pos

end

partial def reifyB (e : Expr) : ReifyM BForm := do
  match e.getAppFnArgs with
  | (``And, #[a, b]) => return .and (← reifyB a) (← reifyB b)
  | (``Or, #[a, b]) => return .or (← reifyB a) (← reifyB b)
  | (``Not, #[a]) => return .not (← reifyB a)
  | (``Iff, #[a, b]) => return .iff (← reifyB a) (← reifyB b)
  | (``True, #[]) => return .tt
  | (``False, #[]) => return .ff
  | (``Eq, #[ty, a, b]) => if isIntTy ty then return .eq (← reifyI a) (← reifyI b)
  | (``Ne, #[ty, a, b]) => if isIntTy ty then return .not (.eq (← reifyI a) (← reifyI b))
  | (``LT.lt, #[ty, _, a, b]) => if isIntTy ty then return .lt (← reifyI a) (← reifyI b)
  | (``LE.le, #[ty, _, a, b]) => if isIntTy ty then return .le (← reifyI a) (← reifyI b)
  | (``GT.gt, #[ty, _, a, b]) => if isIntTy ty then return .gt (← reifyI a) (← reifyI b)
  | (``GE.ge, #[ty, _, a, b]) => if isIntTy ty then return .ge (← reifyI a) (← reifyI b)
  | _ => pure ()
  if e.isArrow then
    let a := e.bindingDomain!
    let b := e.bindingBody!
    if (← isProp a) && (← isProp b) then return .imp (← reifyB a) (← reifyB b)
  match ← appHead? e true with
  | some (f, args) => match args.size with
    | 1 => return .papp1 f (← reifyI args[0]!)
    | 2 => return .papp2 f (← reifyI args[0]!) (← reifyI args[1]!)
    | _ => return .papp3 f (← reifyI args[0]!) (← reifyI args[1]!) (← reifyI args[2]!)
  | none => return .atom (← atomIdx e true)

/-! ## Back to expressions -/

def IExpr.toExpr : IExpr → Expr
  | .atom i => mkApp (mkConst ``IExpr.atom) (mkNatLit i)
  | .num k => mkApp (mkConst ``IExpr.num) (Lean.toExpr k)
  | .add a b => mkApp2 (mkConst ``IExpr.add) a.toExpr b.toExpr
  | .sub a b => mkApp2 (mkConst ``IExpr.sub) a.toExpr b.toExpr
  | .mul a b => mkApp2 (mkConst ``IExpr.mul) a.toExpr b.toExpr
  | .neg a => mkApp (mkConst ``IExpr.neg) a.toExpr
  | .app1 f a => mkApp2 (mkConst ``IExpr.app1) (mkNatLit f) a.toExpr
  | .app2 f a b => mkApp3 (mkConst ``IExpr.app2) (mkNatLit f) a.toExpr b.toExpr
  | .app3 f a b c => mkApp4 (mkConst ``IExpr.app3) (mkNatLit f) a.toExpr b.toExpr c.toExpr

def BForm.toExpr : BForm → Expr
  | .atom i => mkApp (mkConst ``BForm.atom) (mkNatLit i)
  | .tt => mkConst ``BForm.tt
  | .ff => mkConst ``BForm.ff
  | .not f => mkApp (mkConst ``BForm.not) f.toExpr
  | .and f g => mkApp2 (mkConst ``BForm.and) f.toExpr g.toExpr
  | .or f g => mkApp2 (mkConst ``BForm.or) f.toExpr g.toExpr
  | .imp f g => mkApp2 (mkConst ``BForm.imp) f.toExpr g.toExpr
  | .iff f g => mkApp2 (mkConst ``BForm.iff) f.toExpr g.toExpr
  | .eq a b => mkApp2 (mkConst ``BForm.eq) a.toExpr b.toExpr
  | .lt a b => mkApp2 (mkConst ``BForm.lt) a.toExpr b.toExpr
  | .le a b => mkApp2 (mkConst ``BForm.le) a.toExpr b.toExpr
  | .gt a b => mkApp2 (mkConst ``BForm.gt) a.toExpr b.toExpr
  | .ge a b => mkApp2 (mkConst ``BForm.ge) a.toExpr b.toExpr
  | .papp1 f a => mkApp2 (mkConst ``BForm.papp1) (mkNatLit f) a.toExpr
  | .papp2 f a b => mkApp3 (mkConst ``BForm.papp2) (mkNatLit f) a.toExpr b.toExpr
  | .papp3 f a b c => mkApp4 (mkConst ``BForm.papp3) (mkNatLit f) a.toExpr b.toExpr c.toExpr

def hypsToExpr (hs : List BForm) : Expr :=
  hs.foldr (fun f acc => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``BForm) f.toExpr acc)
    (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``BForm))

/-! ## The tactic skeleton -/

/-- What the front end hands a producer: the reified hypotheses and their
expression, the atoms, and a proof `pf` that will close the goal given
`refute`'s remaining arguments. -/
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

/-- Run a reflective producer on the main goal. `produce g` returns a proof
of `∀ V, AllHold V g.hyps → False`. -/
def reflectWith (produce : Goal → TacticM Expr) : TacticM Unit := do
  evalTactic (← `(tactic| intros))
  unless (← getMainTarget).isConstOf ``False do
    evalTactic (← `(tactic| refine Classical.byContradiction fun _ => ?_))
  -- `Bool` facts to propositions, `Nat` comparisons to `Int`, `max`/`min` to
  -- `if`: rewriting with proofs, so nothing is trusted
  try evalTactic (← `(tactic| simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne,
      Int.max_def, Int.min_def, gt_iff_lt, ge_iff_le, ne_eq,
      ← Int.ofNat_lt, ← Int.ofNat_le, ← Int.ofNat_inj] at *))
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
    let ints := (List.range n).map fun i =>
      if st.isProp[i]! then Lean.toExpr (0 : Int) else st.exprs[i]!
    let props := (List.range n).map fun i =>
      if st.isProp[i]! then st.exprs[i]! else mkConst ``True
    let intL ← mkListLit (mkConst ``Int) ints
    let propL ← mkListLit (mkSort Level.zero) props
    let vz := mkLambda `i .default (mkConst ``Nat)
      (mkAppN (mkConst ``List.getD [Level.zero]) #[mkConst ``Int, intL, .bvar 0, Lean.toExpr (0 : Int)])
    let vp := mkLambda `i .default (mkConst ``Nat)
      (mkAppN (mkConst ``List.getD [Level.zero]) #[mkSort Level.zero, propL, .bvar 0, mkConst ``True])
    -- function `j` as a function of its argument list: `fun l => g l[0] l[1] …`
    let listInt := mkApp (mkConst ``List [Level.zero]) (mkConst ``Int)
    let nth (k : Nat) : Expr :=
      mkAppN (mkConst ``List.getD [Level.zero]) #[mkConst ``Int, .bvar 0, mkNatLit k, Lean.toExpr (0 : Int)]
    let asList (g : Expr) (k : Nat) : Expr :=
      mkLambda `l .default listInt (mkAppN g ((List.range k).map nth).toArray)
    let fz : Expr := mkLambda `l .default listInt (Lean.toExpr (0 : Int))
    let fq : Expr := mkLambda `l .default listInt (mkConst ``False)
    let tyF := Expr.forallE `l listInt (mkConst ``Int) .default
    let tyQ := Expr.forallE `l listInt (mkSort Level.zero) .default
    let nf := st.funcs.size
    let fs := (List.range nf).map fun j =>
      if st.funPred[j]! then fz else asList st.funcs[j]! st.funArity[j]!
    let qs := (List.range nf).map fun j =>
      if st.funPred[j]! then asList st.funcs[j]! st.funArity[j]! else fq
    let fL ← mkListLit tyF fs
    let qL ← mkListLit tyQ qs
    let vf := mkLambda `i .default (mkConst ``Nat)
      (mkAppN (mkConst ``List.getD [Level.zero]) #[tyF, fL, .bvar 0, fz])
    let vq := mkLambda `i .default (mkConst ``Nat)
      (mkAppN (mkConst ``List.getD [Level.zero]) #[tyQ, qL, .bvar 0, fq])
    let V := mkApp4 (mkConst ``Val.mk) vp vz vf vq
    -- `⟨h₁, …, trivial⟩ : AllHold vp vz hyps`, checked by unfolding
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

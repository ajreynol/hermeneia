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

abbrev ReifyM := StateRefT Atoms MetaM

def atomIdx (e : Expr) (prop : Bool) : ReifyM Nat := do
  let s ← get
  for h : i in [:s.exprs.size] do
    if s.isProp[i]! == prop then
      if s.exprs[i] == e then return i
      if ← withReducible (isDefEq s.exprs[i] e) then return i
  set { s with exprs := s.exprs.push e, isProp := s.isProp.push prop }
  return s.exprs.size

def isIntTy (ty : Expr) : Bool := ty.isConstOf ``Int

/-- A literal `n : Int` (`OfNat.ofNat Int n _`, or `Int.ofNat n`). -/
def intLit? (e : Expr) : Option Int :=
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[ty, n, _]) => if isIntTy ty then (n.rawNatLit? <|> n.nat?).map Int.ofNat else none
  | (``Int.ofNat, #[n]) => (n.rawNatLit? <|> n.nat?).map Int.ofNat
  | _ => none

partial def reifyI (e : Expr) : ReifyM IExpr := do
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[ty, _, _, _, a, b]) => if isIntTy ty then return .add (← reifyI a) (← reifyI b)
  | (``HSub.hSub, #[ty, _, _, _, a, b]) => if isIntTy ty then return .sub (← reifyI a) (← reifyI b)
  | (``HMul.hMul, #[ty, _, _, _, a, b]) => if isIntTy ty then return .mul (← reifyI a) (← reifyI b)
  | (``Neg.neg, #[ty, _, a]) =>
    -- `-3` stays negation of `3`: both producers write it so
    if isIntTy ty then return .neg (← reifyI a)
  | _ => pure ()
  match intLit? e with
  | some k => return .num k
  | none => return .atom (← atomIdx e false)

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
  return .atom (← atomIdx e true)

/-! ## Back to expressions -/

def IExpr.toExpr : IExpr → Expr
  | .atom i => mkApp (mkConst ``IExpr.atom) (mkNatLit i)
  | .num k => mkApp (mkConst ``IExpr.num) (Lean.toExpr k)
  | .add a b => mkApp2 (mkConst ``IExpr.add) a.toExpr b.toExpr
  | .sub a b => mkApp2 (mkConst ``IExpr.sub) a.toExpr b.toExpr
  | .mul a b => mkApp2 (mkConst ``IExpr.mul) a.toExpr b.toExpr
  | .neg a => mkApp (mkConst ``IExpr.neg) a.toExpr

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
of `∀ vp vz, AllHold vp vz g.hyps → False`. -/
def reflectWith (produce : Goal → TacticM Expr) : TacticM Unit := do
  evalTactic (← `(tactic| intros))
  unless (← getMainTarget).isConstOf ``False do
    evalTactic (← `(tactic| refine Classical.byContradiction fun _ => ?_))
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
    -- `⟨h₁, …, trivial⟩ : AllHold vp vz hyps`, checked by unfolding
    let mut pf := mkConst ``True.intro
    let mut pty := mkConst ``True
    for (h, _) in hs.reverse do
      let hty ← inferType h
      pf := mkApp4 (mkConst ``And.intro) hty pty h pf
      pty := mkApp2 (mkConst ``And) hty pty
    let want := mkApp3 (mkConst ``AllHold) vp vz hypsE
    unless ← isDefEq want pty do
      throwError "the hypotheses do not match their reading (a bug in the reifier)"
    g.assign (mkApp3 refuter vp vz (← mkExpectedTypeHint pf want))
    replaceMainGoal []

end Hermeneia.Cpc.Reflect

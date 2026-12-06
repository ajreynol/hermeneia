import HermeneiaCpc.Reify
import TelosFull.Main

/-!
# `telos`: Telos as a decision procedure for Lean goals

The goal's hypotheses are read into `BForm`s (`HermeneiaCpc/Reify.lean`), built
as Telos nodes, and solved by Telos **inside Lean**. `checkT` — Telos answers
`unsat`, and the term Telos's soundness theorem speaks of decodes to conjuncts of
the hypotheses — is evaluated once by `native_decide`; `refuteT` turns a passing
check into `False` from the hypotheses. No external process is run.
-/

open Eo Smtm SmtEval Telos
open Hermeneia.Cpc.Reflect

namespace Hermeneia.Telos.Prover

/-- A goal sort, as a Telos type. -/
def tyOf : GS → TypeNode
  | .prop => .boolean
  | .num .int => .integer
  | .num .real => .real
  | .usort j => .sort j

/-- The Telos type of a function with these arguments and range `r`. -/
def fnType : Args → TypeNode → TypeNode
  | .nil, r => r
  | .cons s _ rest, r => .function (tyOf s) (fnType rest r)

mutual
def nodeT : {s : GS} → Tm s → Node
  | _, .atom .prop i => Node.mkVar s!"p{i}" .boolean
  | _, .atom (.num .int) i => Node.mkVar s!"x{i}" .integer
  | _, .atom (.num .real) i => Node.mkVar s!"r{i}" .real
  | _, .atom (.usort j) i => Node.mkVar s!"u{i}" (.sort j)
  | _, .tt => Node.mkTrue
  | _, .ff => Node.mkFalse
  | _, .not f => Node.mkNode .NOT #[nodeT f]
  | _, .and f g => Node.mkNode .AND #[nodeT f, nodeT g]
  | _, .or f g => Node.mkNode .OR #[nodeT f, nodeT g]
  | _, .imp f g => Node.mkNode .IMPLIES #[nodeT f, nodeT g]
  | _, .iff f g => Node.mkNode .EQUAL #[nodeT f, nodeT g]
  | _, .eq _ a b => Node.mkNode .EQUAL #[nodeT a, nodeT b]
  | _, .ueq _ a b => Node.mkNode .EQUAL #[nodeT a, nodeT b]
  | _, .lt _ a b => Node.mkNode .LT #[nodeT a, nodeT b]
  | _, .le _ a b => Node.mkNode .LEQ #[nodeT a, nodeT b]
  | _, .num .int k => .const (.integer k)
  | _, .num .real k => .const (.rational k)
  | _, .add _ a b => Node.mkNode .ADD #[nodeT a, nodeT b]
  | _, .sub _ a b => Node.mkNode .SUB #[nodeT a, nodeT b]
  | _, .mul _ a b => Node.mkNode .MULT #[nodeT a, nodeT b]
  | _, .neg _ a => Node.mkNode .NEG #[nodeT a]
  | _, .toReal a => Node.mkNode .TO_REAL #[nodeT a]
  | _, .app f s args =>
    Node.applyUF (Node.mkVar s!"f{f}" (fnType args (tyOf s))) (nodeArgs args).toArray

def nodeArgs : Args → List Node
  | .nil => []
  | .cons _ a rest => nodeT a :: nodeArgs rest
end

def script (hyps : List BForm) : Frontend.Script :=
  { decls := [], names := {}, queries := [],
    assertions := hyps.map fun f => ⟨"", .ok (nodeT f)⟩ }

/-- Base-128 digits, most significant first. -/
def digits128 (m : Nat) : List Nat :=
  if h : m = 0 then [] else digits128 (m / 128) ++ [m % 128]
termination_by m
decreasing_by omega

/-- The atom of a Telos constant: `@u.N` with `N = constId name`, inverted, and
the digits after the `x`/`p` read. Not trusted. -/
def lkT (s : native_String) : Nat :=
  let n := (s.drop 3).foldl (fun acc c => acc * 10 + (c - 48)) 0
  let chars := (digits128 (n / 2)).map (· - 1)
  (chars.drop 1).foldl (fun acc c => acc * 10 + (c - 48)) 0

/-- The name Telos gives function `f`: `@u.N`, `N = constId "f{f}"`. -/
def nmT (f : Nat) : native_String := native_string_lit s!"@u.{constId s!"f{f}"}"

def checkT (hyps : List BForm) : Bool :=
  decide (Frontend.solve (script hyps) = .ok .unsat) &&
  match Frontend.inputAssertions (script hyps) with
  | .ok as => checkCore lkT lkT nmT (__eo_to_smt (Preprocess.inputNode as).toEo) hyps
  | .error _ => false

theorem refuteT (hyps : List BForm) (hc : checkT hyps = true) :
    ∀ V : Val, AllHold V hyps → False := by
  intro V hh
  unfold checkT at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hs, hc⟩ := hc
  obtain ⟨as, has, hsat⟩ := solve_unsat_correct hs
  rw [has] at hc
  exact refute hsat lkT lkT nmT hyps hc V hh

open Lean Elab Tactic in
/-- Close the goal by Telos, run inside Lean. `telos [h₁, …]` adds facts or
lemmas to instantiate. -/
syntax (name := telosTac) "telos" (" [" term,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| telos $[[$hs,*]]?) => do
    let hints := (hs.map fun l => l.getElems.map (·.raw)).getD #[]
    reflectWith (hintStx := hints) fun g => do
      let c := mkApp (mkConst ``checkT) g.hypsE
      let ok ← try nativeDecide c catch e =>
        throwError "telos: Telos did not refute the hypotheses (or they are outside its fragment)\n{e.toMessageData}"
      return (mkApp2 (mkConst ``refuteT) g.hypsE ok, g)

end Hermeneia.Telos.Prover

#print axioms Hermeneia.Telos.Prover.refuteT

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

/-- The Telos type of a function of `k` integer arguments with range `r`. -/
def fnType : Nat → TypeNode → TypeNode
  | 0, r => r
  | k + 1, r => .function .integer (fnType k r)

def fnVar (f k : Nat) (r : TypeNode) : Node := Node.mkVar s!"f{f}" (fnType k r)

def nodeI : IExpr → Node
  | .atom i => Node.mkVar s!"x{i}" .integer
  | .num k => .const (.integer k)
  | .add a b => Node.mkNode .ADD #[nodeI a, nodeI b]
  | .sub a b => Node.mkNode .SUB #[nodeI a, nodeI b]
  | .mul a b => Node.mkNode .MULT #[nodeI a, nodeI b]
  | .neg a => Node.mkNode .NEG #[nodeI a]
  | .app1 f a => Node.applyUF (fnVar f 1 .integer) #[nodeI a]
  | .app2 f a b => Node.applyUF (fnVar f 2 .integer) #[nodeI a, nodeI b]
  | .app3 f a b c => Node.applyUF (fnVar f 3 .integer) #[nodeI a, nodeI b, nodeI c]

def nodeB : BForm → Node
  | .atom i => Node.mkVar s!"p{i}" .boolean
  | .tt => Node.mkTrue
  | .ff => Node.mkFalse
  | .not f => Node.mkNode .NOT #[nodeB f]
  | .and f g => Node.mkNode .AND #[nodeB f, nodeB g]
  | .or f g => Node.mkNode .OR #[nodeB f, nodeB g]
  | .imp f g => Node.mkNode .IMPLIES #[nodeB f, nodeB g]
  | .iff f g => Node.mkNode .EQUAL #[nodeB f, nodeB g]
  | .eq a b => Node.mkNode .EQUAL #[nodeI a, nodeI b]
  | .lt a b => Node.mkNode .LT #[nodeI a, nodeI b]
  | .le a b => Node.mkNode .LEQ #[nodeI a, nodeI b]
  | .gt a b => Node.mkNode .GT #[nodeI a, nodeI b]
  | .ge a b => Node.mkNode .GEQ #[nodeI a, nodeI b]
  | .papp1 f a => Node.applyUF (fnVar f 1 .boolean) #[nodeI a]
  | .papp2 f a b => Node.applyUF (fnVar f 2 .boolean) #[nodeI a, nodeI b]
  | .papp3 f a b c => Node.applyUF (fnVar f 3 .boolean) #[nodeI a, nodeI b, nodeI c]

def script (hyps : List BForm) : Frontend.Script :=
  { decls := [], names := {}, queries := [],
    assertions := hyps.map fun f => ⟨"", .ok (nodeB f)⟩ }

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
/-- Close the goal by Telos, run inside Lean. -/
elab "telos" : tactic => reflectWith fun g => do
  let c := mkApp (mkConst ``checkT) g.hypsE
  let ok ← try nativeDecide c catch e =>
    throwError "telos: Telos did not refute the hypotheses (or they are outside its fragment)\n{e.toMessageData}"
  return mkApp2 (mkConst ``refuteT) g.hypsE ok

end Hermeneia.Telos.Prover

#print axioms Hermeneia.Telos.Prover.refuteT

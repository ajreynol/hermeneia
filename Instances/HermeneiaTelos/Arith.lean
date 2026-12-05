import HermeneiaCpc.Fragment
import TelosFull.Main

/-!
# The Telos path on integers: no integer strictly between `x` and `x + 1`

[`docs/replay.md`](../../docs/replay.md) step R4. `x < y` and `y < x + 1` have
no integer solution, though they have rational ones, so the refutation needs
integer reasoning (Telos's branch and bound). Telos refutes them inside Lean;
`Fragment.transfer` carries that to a Lean theorem over `Int`. Unlike
`Example.lean`, no assumption is discharged by hand: the per-problem work is
the checked translation and one evaluation by `nEval`.
-/

open Eo Smtm SmtEval
open Hermeneia.Cpc
open Telos

namespace Hermeneia.Telos.Arith

def x : Node := Node.mkVar "x" .integer
def y : Node := Node.mkVar "y" .integer
def a1 : Node := Node.mkNode .LT #[x, y]
def a2 : Node := Node.mkNode .LT #[y, Node.mkNode .ADD #[x, .const (.integer 1)]]

def sc : Frontend.Script :=
  { decls := [], names := {}, queries := [],
    assertions := [⟨"(< x y)", .ok a1⟩, ⟨"(< y (+ x 1))", .ok a2⟩] }

/-- Telos answers `unsat`, inside Lean. -/
theorem solved : Frontend.solve sc = .ok .unsat := by native_decide

theorem unsat : sc.satisfiability false := solve_unsat_correct solved

/-- The front end reads the two nodes (not kernel-reducible; see
`Example.assertions`). -/
theorem assertions : Frontend.inputAssertions sc = .ok [a1, a2] := by native_decide

/-- Names of `x` and `y` as constants (`constId "x" = 242`, `constId "y" = 244`). -/
abbrev nx : native_String := native_string_lit "@u.242"
abbrev ny : native_String := native_string_lit "@u.244"

/-- An integer constant is typed `Int`, whatever its name: what Telos's typed
nil (`0` ends a sum) is computed from. -/
theorem typeof_uconst_int (s : native_String) :
    __smtx_typeof (SmtTerm.UConst s SmtType.Int) = SmtType.Int := by
  simp [__smtx_typeof, __smtx_typeof_guard_wf, __smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec, native_and, native_ite]

def eoX : Term := Term.UConst 242 (Term.UOp UserOp.Int)
def eoY : Term := Term.UConst 244 (Term.UOp UserOp.Int)
def app2 (op : UserOp) (a b : Term) : Term := Term.Apply (Term.Apply (Term.UOp op) a) b

/-- The conjunction Telos solved, as a Logos term: proved by unfolding Telos's
`Node.toEo` (the definition `TRUSTED.md` lists as specification). -/
theorem input_toEo : (Preprocess.inputNode [a1, a2]).toEo
    = app2 .and (app2 .lt eoX eoY)
        (app2 .and (app2 .lt eoY (app2 .plus eoX (app2 .plus (Term.Numeral 1) (Term.Numeral 0))))
          (app2 .and (Term.Boolean true) (app2 .and (Term.Boolean true) (Term.Boolean true)))) := by
  simp [Preprocess.inputNode, a1, a2, x, y, Node.mkNode, Node.mkVar, Node.mkTrue, Node.toEo,
    Kind.eoShape, AppShape.toEo, Arity.accepts, Nil.eval, eoRightAssocNil, eoApp2,
    Const.toEo, constId, TypeNode.toEo, typedNil, typedNilOfType, eoX, eoY, app2,
    typeof_uconst_int]

/-- The SMT term it denotes. -/
theorem toSmt :
    __eo_to_smt (Preprocess.inputNode [a1, a2]).toEo
      = SmtTerm.and (SmtTerm.lt (SmtTerm.UConst nx SmtType.Int) (SmtTerm.UConst ny SmtType.Int))
          (SmtTerm.and
            (SmtTerm.lt (SmtTerm.UConst ny SmtType.Int)
              (SmtTerm.plus (SmtTerm.UConst nx SmtType.Int)
                (SmtTerm.plus (SmtTerm.Numeral 1) (SmtTerm.Numeral 0))))
            (SmtTerm.and (SmtTerm.Boolean true)
              (SmtTerm.and (SmtTerm.Boolean true) (SmtTerm.Boolean true)))) := by
  rw [input_toEo]; rfl

theorem ny_ne_nx : ny ≠ nx := by decide

/-- **Telos's refutation, as a theorem about Lean's integers.** -/
theorem refutation : ∀ i j : Int, ¬ (i < j ∧ j < i + 1) := by
  rintro i j ⟨h1, h2⟩
  obtain ⟨as, has, hsat⟩ := unsat
  rw [assertions] at has
  cases has
  -- the assignment: `x ↦ i`, `y ↦ j`
  have hb := transfer hsat (Env.ofConsts (fun _ => false) (fun s => if s = nx then i else j))
    (b := decide (i < j) && (decide (j < i + (1 + 0)) && (true && (true && true))))
    (by rw [toSmt]; simp [nEval, valOf, Env.ofConsts, Srt.ofTy, Scalar.mk, ny_ne_nx])
  simp at hb
  omega

end Hermeneia.Telos.Arith

#print axioms Hermeneia.Telos.Arith.toSmt
#print axioms Hermeneia.Telos.Arith.refutation

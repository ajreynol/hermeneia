import HermeneiaCpc.Fragment
import KairosVerification.Soundness

/-!
# The Kairos path on integers: no integer strictly between `x` and `x + 1`

[`docs/replay.md`](../../../docs/replay.md) step R4: the query of
`HermeneiaTelos/Arith.lean`, solved by cvc5 instead ([`between.smt2`](between.smt2);
its proof [`between.cpc`](between.cpc) uses `arith`, `arith_poly_norm`,
`trans`, `cong`, `chain_resolution` and more), checked by Kairos inside Lean,
and carried into Lean by the same `Fragment.transfer`.
-/

open Eo Smtm SmtEval
open Hermeneia.Cpc

namespace Hermeneia.Kairos.Arith

def proofText : String := include_str "between.cpc"

def X : Term := Term.UConst 1 (Term.UOp UserOp.Int)
def Y : Term := Term.UConst 2 (Term.UOp UserOp.Int)
def app2 (op : UserOp) (a b : Term) : Term := Term.Apply (Term.Apply (Term.UOp op) a) b

/-- `(< x y)` -/
def A1 : Term := app2 .lt X Y
/-- `(< y (+ x 1))`, with the `0` that ends a sum -/
def A2 : Term := app2 .lt Y (app2 .plus X (app2 .plus (Term.Numeral 1) (Term.Numeral 0)))

def F : CArgList := CArgList.cons A2 (CArgList.cons A1 CArgList.nil)

/-- Parse, compare the assumptions with `[A1, A2]`, check with Kairos, check
the translation: one computation, the one `native_decide`. -/
theorem accepted :
    (match parseProof proofText with
      | .ok (as, cs) =>
          decide (as = [A1, A2]) &&
          decide (Kairos.Checker.kairos_checker_verdict (logos_assumption_arglist as) cs = some true) &&
          Kairos.Translate.kairos_check_translation as cs
      | .error _ => false) = true := by
  native_decide

theorem unsat : eo_satisfiability (argListAssumes F) false := by
  have h := accepted
  revert h
  cases parseProof proofText with
  | error _ => simp
  | ok pr =>
    obtain ⟨as, cs⟩ := pr
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨has, hK⟩, hT⟩ := h
    subst has
    exact _root_.Kairos.Soundness.correct___kairos_check _ _ hK hT

abbrev nx : native_String := native_string_lit "@u.1"
abbrev ny : native_String := native_string_lit "@u.2"

/-- The SMT term of the conjunction Kairos refuted (the assumptions in the
checker's order, then `true`). Kernel-computed. -/
theorem toSmt :
    __eo_to_smt (argListAssumes F)
      = SmtTerm.and
          (SmtTerm.lt (SmtTerm.UConst ny SmtType.Int)
            (SmtTerm.plus (SmtTerm.UConst nx SmtType.Int)
              (SmtTerm.plus (SmtTerm.Numeral 1) (SmtTerm.Numeral 0))))
          (SmtTerm.and (SmtTerm.lt (SmtTerm.UConst nx SmtType.Int) (SmtTerm.UConst ny SmtType.Int))
            (SmtTerm.Boolean true)) := by
  rfl

theorem ny_ne_nx : ny ≠ nx := by decide

/-- **cvc5's refutation, as a theorem about Lean's integers.** -/
theorem refutation : ∀ i j : Int, ¬ (i < j ∧ j < i + 1) := by
  rintro i j ⟨h1, h2⟩
  have hb := transfer unsat (Env.ofConsts (fun _ => false) (fun s => if s = nx then i else j))
    (b := decide (j < i + (1 + 0)) && (decide (i < j) && true))
    (by rw [toSmt]; simp [nEval, valOf, Env.ofConsts, Srt.ofTy, Scalar.mk, ny_ne_nx])
  simp at hb
  omega

end Hermeneia.Kairos.Arith

#print axioms Hermeneia.Kairos.Arith.toSmt
#print axioms Hermeneia.Kairos.Arith.refutation

import HermeneiaCpc.Bridge
import KairosVerification.Soundness

/-!
# The Kairos path: a cvc5 proof, checked inside Lean, carried into Lean

[`docs/replay.md`](../../../docs/replay.md) §3, step R3. The same query as the
Telos path — `p` and `(not p)` — but solved by cvc5, under lean-smt's solver
options ([`p-not-p.smt2`](p-not-p.smt2)). Its CPC proof
([`p-not-p.cpc`](p-not-p.cpc), one `chain_resolution` step) is read by Logos's
parser and checked by Kairos inside Lean, and Kairos's soundness theorem
(`correct___kairos_check`) gives Logos's `eo_satisfiability ... false`. The
bridge — the **same source file** the Telos path compiles, against this
project's Logos — carries that into Lean.

The parser is not trusted here: its output is compared with the explicit
assumptions `[P, NP]` inside the checked computation, so the theorem is about
those terms whatever the parser did. The commands are not inspected at all;
Kairos accepting them is the whole of what is needed of them.
-/

open Eo Smtm SmtEval
open Hermeneia.Cpc

namespace Hermeneia.Kairos.Example

/-- cvc5's proof, exactly as it printed it (minus the `unsat` line and the
outer parentheses). -/
def proofText : String := include_str "p-not-p.cpc"

/-- The Boolean constant `p`, as Logos's parser numbers it. -/
def P : Term := Term.UConst 1 Term.Bool

/-- Its negation. -/
def NP : Term := Term.Apply (Term.UOp UserOp.not) P

/-- The assumptions as the checker receives them (`logos_assumption_arglist`
reverses the parsed order). -/
def F : CArgList := CArgList.cons NP (CArgList.cons P CArgList.nil)

/-- **One computation, checked**: the proof parses, its assumptions are exactly
`[P, NP]`, Kairos's checker accepts it, and Kairos's translation check (proved
equal to Logos's two side conditions) passes. The one `native_decide` here. -/
theorem accepted :
    (match parseProof proofText with
      | .ok (as, cs) =>
          decide (as = [P, NP]) &&
          decide (Kairos.Checker.kairos_checker_verdict (logos_assumption_arglist as) cs = some true) &&
          Kairos.Translate.kairos_check_translation as cs
      | .error _ => false) = true := by
  native_decide

/-- Kairos's conclusion, in Logos's semantics, about the explicit assumptions. -/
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

/-! ## The native theorem: the same bridge, a second producer -/

def kp : SmtModelKey := model_key (native_string_lit "@u.1") SmtType.Bool

noncomputable def M (b : Bool) : SmtModel :=
  overrideMany default_typed_model [(kp, boolSort.encode b)]

theorem M_wf (b : Bool) : model_wf (M b) := by
  refine model_wf_overrideMany _ default_typed_model_total_typed _ ?_
  intro kv hkv _
  simp at hkv
  subst hkv
  exact ⟨boolSort.typed b, boolSort.canonical _ b⟩

theorem M_lookup (b : Bool) :
    (M b).values (model_key (native_string_lit "@u.1") SmtType.Bool) = SmtValue.Boolean b := by
  simp [M, overrideMany, override, kp, boolSort]

/-- **cvc5's refutation, as a proposition in Lean's own terms.** No hypothesis
remains; the only non-standard axiom is the `native_decide` that parsed and
checked the proof. -/
theorem refutation : ∀ b : Bool, ¬ (b = true ∧ (!b) = true) := by
  rintro b ⟨h1, h2⟩
  refine no_realizing_model unsat (M b) (M_wf b) ?_
  refine AllTrue.cons ?_ (AllTrue.cons ?_ AllTrue.nil)
  · have ht : __eo_to_smt NP
        = SmtTerm.not (SmtTerm.UConst (native_string_lit "@u.1") SmtType.Bool) := rfl
    rw [ht, eval_not, eval_uconst, M_lookup]
    simp [__smtx_model_eval_not, native_not, h2]
  · have ht : __eo_to_smt P = SmtTerm.UConst (native_string_lit "@u.1") SmtType.Bool := rfl
    rw [ht, eval_uconst, M_lookup, h1]

end Hermeneia.Kairos.Example

#print axioms Hermeneia.Kairos.Example.accepted
#print axioms Hermeneia.Kairos.Example.unsat
#print axioms Hermeneia.Kairos.Example.refutation

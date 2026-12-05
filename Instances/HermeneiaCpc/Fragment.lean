import HermeneiaCpc.Bridge
import HermeneiaCpc.Coverage

/-!
# The quantifier-free Boolean/integer fragment, once for every refutation

[`docs/replay.md`](../../docs/replay.md) step R4. `Bridge.lean`'s examples
discharged one evaluation fact per assumption by hand. This file replaces that
with three general pieces, so a refutation from **either** producer is carried
into Lean by computation alone:

1. `nativeModel ρb ρz`: a globally well-formed model for *every* native
   assignment of the Boolean and integer constants — total functions, not a
   finite override.
2. `nEval`: a native evaluator, `SmtTerm → Option NVal`, which computes a Lean
   `Bool` or `Int` for a term of the fragment and `none` for anything else
   (Hermeneia's `incomplete`). `nEval_sound` proves it agrees with Logos's
   evaluation in `nativeModel`.
3. `transfer`: if `eo_satisfiability t false` — what Logos, Kairos and Telos
   all conclude — and `nEval` computes `b` for `t`'s translation, then
   `b = false`.

The fragment is `true`/`false`, integer literals, Boolean and integer
constants, `not`, `and`, `or`, `=>`, `xor`, `=` on Booleans and on integers,
`ite`, `+`, binary and unary `-`, `*`, `<`, `<=`, `>`, `>=`. Excluded, with the
reason recorded in [`Coverage.lean`](Coverage.lean)'s generator: integer `div`
and `mod`, whose value at a zero divisor is chosen by the model.
-/

open Eo Smtm SmtEval

namespace Hermeneia.Cpc

/-! ## Native values -/

/-- The values of the fragment, natively. -/
inductive NVal where
  | bool (b : Bool)
  | int (z : Int)
deriving DecidableEq, Repr

def NVal.toSmt : NVal → SmtValue
  | .bool b => SmtValue.Boolean b
  | .int z => SmtValue.Numeral z

/-! ## Layer 1, for every assignment at once -/

/-- The model of a native assignment: a Boolean constant named `s` is `ρb s`,
an integer one `ρz s`, and everything else is `default_typed_model`'s. -/
noncomputable def nativeModel (ρb : native_String → Bool) (ρz : native_String → Int) :
    SmtModel :=
  { default_typed_model with
    values := fun k =>
      if k.ty = SmtType.Bool then SmtValue.Boolean (ρb k.name)
      else if k.ty = SmtType.Int then SmtValue.Numeral (ρz k.name)
      else default_typed_model.values k }

theorem nativeModel_wf (ρb : native_String → Bool) (ρz : native_String → Int) :
    model_wf (nativeModel ρb ρz) := by
  obtain ⟨h1, h2, h3⟩ := default_typed_model_total_typed
  refine ⟨?_, ?_, h3⟩
  · intro isVar s T hT
    by_cases hb : T = SmtType.Bool
    · subst hb; simp [nativeModel, __smtx_typeof_value]
    · by_cases hi : T = SmtType.Int
      · subst hi; simp [nativeModel, __smtx_typeof_value]
      · simp only [nativeModel, hb, hi, ite_false]; exact h1 isVar s T hT
  · intro isVar s T hT
    by_cases hb : T = SmtType.Bool
    · subst hb; simp [nativeModel, __smtx_value_canonical]
    · by_cases hi : T = SmtType.Int
      · subst hi; simp [nativeModel, __smtx_value_canonical]
      · simp only [nativeModel, hb, hi, ite_false]; exact h2 isVar s T hT

/-! ## Layer 3, as one evaluator -/

/-- The native evaluator of the fragment. `none` is Hermeneia's `incomplete`:
the term, or a subterm, is outside the fragment, and no conclusion is drawn. -/
def nEval (ρb : native_String → Bool) (ρz : native_String → Int) : SmtTerm → Option NVal
  | .Boolean b => some (.bool b)
  | .Numeral z => some (.int z)
  | .UConst s .Bool => some (.bool (ρb s))
  | .UConst s .Int => some (.int (ρz s))
  | .not x => match nEval ρb ρz x with
    | some (.bool a) => some (.bool (!a))
    | _ => none
  | .and x y => match nEval ρb ρz x, nEval ρb ρz y with
    | some (.bool a), some (.bool b) => some (.bool (a && b))
    | _, _ => none
  | .or x y => match nEval ρb ρz x, nEval ρb ρz y with
    | some (.bool a), some (.bool b) => some (.bool (a || b))
    | _, _ => none
  | .imp x y => match nEval ρb ρz x, nEval ρb ρz y with
    | some (.bool a), some (.bool b) => some (.bool (!a || b))
    | _, _ => none
  | .xor x y => match nEval ρb ρz x, nEval ρb ρz y with
    | some (.bool a), some (.bool b) => some (.bool (!(decide (a = b))))
    | _, _ => none
  | .eq x y => match nEval ρb ρz x, nEval ρb ρz y with
    | some (.bool a), some (.bool b) => some (.bool (decide (a = b)))
    | some (.int a), some (.int b) => some (.bool (decide (a = b)))
    | _, _ => none
  | .ite c x y => match nEval ρb ρz c with
    | some (.bool true) => nEval ρb ρz x
    | some (.bool false) => nEval ρb ρz y
    | _ => none
  | .plus x y => match nEval ρb ρz x, nEval ρb ρz y with
    | some (.int a), some (.int b) => some (.int (a + b))
    | _, _ => none
  | .neg x y => match nEval ρb ρz x, nEval ρb ρz y with
    | some (.int a), some (.int b) => some (.int (a - b))
    | _, _ => none
  | .mult x y => match nEval ρb ρz x, nEval ρb ρz y with
    | some (.int a), some (.int b) => some (.int (a * b))
    | _, _ => none
  | .uneg x => match nEval ρb ρz x with
    | some (.int a) => some (.int (-a))
    | _ => none
  | .lt x y => match nEval ρb ρz x, nEval ρb ρz y with
    | some (.int a), some (.int b) => some (.bool (decide (a < b)))
    | _, _ => none
  | .leq x y => match nEval ρb ρz x, nEval ρb ρz y with
    | some (.int a), some (.int b) => some (.bool (decide (a ≤ b)))
    | _, _ => none
  | .gt x y => match nEval ρb ρz x, nEval ρb ρz y with
    | some (.int a), some (.int b) => some (.bool (decide (b < a)))
    | _, _ => none
  | .geq x y => match nEval ρb ρz x, nEval ρb ρz y with
    | some (.int a), some (.int b) => some (.bool (decide (b ≤ a)))
    | _, _ => none
  | _ => none


@[simp] theorem nativeModel_lookup_bool (ρb ρz) (s : native_String) :
    native_model_lookup (nativeModel ρb ρz) s SmtType.Bool = SmtValue.Boolean (ρb s) := by
  simp [native_model_lookup, nativeModel, model_key]

@[simp] theorem nativeModel_lookup_int (ρb ρz) (s : native_String) :
    native_model_lookup (nativeModel ρb ρz) s SmtType.Int = SmtValue.Numeral (ρz s) := by
  simp [native_model_lookup, nativeModel, model_key]

/-- **`nEval` is Logos's evaluation**, in the native model of the same
assignment. -/
theorem nEval_sound (ρb : native_String → Bool) (ρz : native_String → Int) (t : SmtTerm) :
    ∀ v : NVal, nEval ρb ρz t = some v →
      __smtx_model_eval (nativeModel ρb ρz) t = v.toSmt := by
  fun_induction nEval ρb ρz t <;> intro v hv <;> (try (simp only [Option.some.injEq] at hv; subst hv)) <;>
    simp_all [__smtx_model_eval, NVal.toSmt,
      __smtx_model_eval_not, __smtx_model_eval_and, __smtx_model_eval_or,
      __smtx_model_eval_imp, __smtx_model_eval_xor, __smtx_model_eval_eq,
      __smtx_model_eval_ite, __smtx_model_eval_plus, __smtx_model_eval__,
      __smtx_model_eval_mult, __smtx_model_eval_uneg, __smtx_model_eval_lt,
      __smtx_model_eval_leq, __smtx_model_eval_gt, __smtx_model_eval_geq,
      native_not, native_and, native_or, native_veq, native_zplus, native_zneg,
      native_zmult, native_zlt, native_zleq, Int.sub_eq_add_neg]

/-- The classifier does not overclaim in the other direction: a constructor it
marks unsupported is never evaluated. Checked for all constructors at once. -/
theorem coverage_sound (ρb : native_String → Bool) (ρz : native_String → Int) :
    ∀ (t : SmtTerm) (why : String), coverage t = .unsupported why → nEval ρb ρz t = none := by
  intro t why h
  cases t <;> simp_all [coverage, nEval]

/-! ## The transfer, once -/

/--
**From any producer's conclusion to a Lean fact.** Logos, Kairos and Telos all
end at `eo_satisfiability t false`; if the native evaluator computes the Lean
Boolean `b` for `t`'s translation under an assignment, `b` is `false`. A caller
obtains `b` by computation (`nEval` reduces on a concrete term), so what is left
of a refutation is a statement about `ρb` and `ρz` in Lean's own terms.
-/
theorem transfer {t : Term} (h : eo_satisfiability t false)
    (ρb : native_String → Bool) (ρz : native_String → Int) {b : Bool}
    (hb : nEval ρb ρz (__eo_to_smt t) = some (.bool b)) : b = false := by
  have h1 := no_true_model h (nativeModel ρb ρz) (nativeModel_wf ρb ρz)
  rw [nEval_sound ρb ρz _ _ hb] at h1
  simpa [NVal.toSmt] using h1

/-! ## Outside the fragment, the answer is `incomplete`

Integer division is excluded (its value at a zero divisor is the model's
choice), and both the classifier and the evaluator say so: a refutation whose
formula uses it is not carried into Lean, rather than carried wrongly. -/

example : coverage (SmtTerm.div (.Numeral 1) (.Numeral 0))
    = .unsupported "a zero divisor's value is a model-chosen function" := rfl

example : nEval (fun _ => false) (fun _ => 0)
    (SmtTerm.lt (SmtTerm.div (.Numeral 1) (.Numeral 0)) (.Numeral 0)) = none := rfl

end Hermeneia.Cpc

#print axioms Hermeneia.Cpc.nativeModel_wf
#print axioms Hermeneia.Cpc.nEval_sound
#print axioms Hermeneia.Cpc.coverage_sound
#print axioms Hermeneia.Cpc.transfer

import HermeneiaCpc.Bridge
import HermeneiaCpc.Coverage
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# The quantifier-free fragment, once for every refutation and every sort

[`docs/replay.md`](../../docs/replay.md) step R4, made sort-indexed by
[`docs/tactics-roadmap.md`](../../docs/tactics-roadmap.md) C6. Three general
pieces carry a refutation from **any** producer into Lean by computation alone:

1. `nativeModel ρ`: a globally well-formed model for *every* native assignment
   `ρ : Env` of constants and function symbols, at every sort the fragment
   interprets.
2. `nEval ρ`: a native evaluator, `SmtTerm → Option FVal`, which computes a
   Lean value for a term of the fragment and `none` for anything else
   (Hermeneia's `incomplete`). `nEval_sound` proves it agrees with Logos's
   evaluation in `nativeModel ρ`.
3. `transfer`: if `eo_satisfiability t false` — what Logos, Kairos and Telos
   all conclude — and `nEval ρ` computes `b` for `t`'s translation, then
   `b = false`.

**Sorts are data.** `Srt` lists the sorts the fragment interprets, each with
its SMT type and its Lean carrier; `Scalar` is a value of one of them. The
environment, the model and the evaluator are written once over `Srt`, so a
new sort adds a constructor to `Srt` and `Scalar`, a case to each per-sort
lemma, and the evaluator arms for its operators — not another environment
threaded through every theorem.

**Function symbols** are constants of type `A₁ → … → Aₙ → B`, every `Aᵢ` and
`B` a fragment sort, applied by `Apply`. Logos gives a function constant the
value `Fun fid A B` and applies it by looking `fid` up in the model's table of
native functions. Here `fid` encodes the symbol's name and the arguments it has
received so far (`funCode`), so a curried application of any arity is one
table.

The fragment today is `Bool`, `Int`, `Real` and uninterpreted sorts: `true`/`false`, integer and
rational literals, constants and function symbols of those sorts, `not`, `and`,
`or`, `=>`, `xor`, `=`, `ite`, `+`, binary and unary `-`, `*`, `<`, `<=`, `>`,
`>=` (integer and real), and `to_real`. Excluded, with the reason recorded in
[`Coverage.lean`](Coverage.lean)'s generator: `div`, `mod` and real `/`, whose
value at a zero divisor is chosen by the model.

The real arms are written with Logos's own `native_r…` operations, so they are
its semantics by definition. Nothing here computes with `ℝ`: the evaluator is
for proofs only, and checks compare syntax (`Reflect.lean`).
-/

open Eo Smtm SmtEval

namespace Hermeneia.Cpc

/-! ## Sorts and scalars -/

/-- The sorts the fragment interprets. -/
inductive Srt where
  | bool
  | int
  | real
  /-- Uninterpreted sort `i` (Logos's `USort i`). Its values are identifiers,
  and the model's domain for it is every real, so the carrier is `ℝ`. -/
  | usort (i : Nat)
deriving DecidableEq, Repr, Inhabited

/-- A sort's SMT type. -/
def Srt.ty : Srt → SmtType
  | .bool => .Bool
  | .int => .Int
  | .real => .Real
  | .usort i => .USort i

/-- The fragment sort of an SMT type, if it has one. -/
def Srt.ofTy : SmtType → Option Srt
  | .Bool => some .bool
  | .Int => some .int
  | .Real => some .real
  | .USort i => some (.usort i)
  | _ => none

theorem Srt.ty_of_ofTy {T : SmtType} {s : Srt} (h : Srt.ofTy T = some s) : s.ty = T := by
  cases T <;> simp [Srt.ofTy] at h <;> subst h <;> rfl

/-- A sort's Lean carrier. -/
abbrev Srt.carrier : Srt → Type
  | .bool => Bool
  | .int => Int
  | .real => ℝ
  | .usort _ => ℝ

/-- A carrier's default value. -/
def Srt.dflt : (s : Srt) → s.carrier
  | .bool => false
  | .int => 0
  | .real => 0
  | .usort _ => 0

/-- A native value of some fragment sort. -/
inductive Scalar where
  | bool (b : Bool)
  | int (z : Int)
  | real (r : ℝ)
  | usort (i : Nat) (r : ℝ)
deriving Inhabited

def Scalar.mk : (s : Srt) → s.carrier → Scalar
  | .bool, b => .bool b
  | .int, z => .int z
  | .real, r => .real r
  | .usort i, r => .usort i r

def Scalar.srt : Scalar → Srt
  | .bool _ => .bool
  | .int _ => .int
  | .real _ => .real
  | .usort i _ => .usort i

def Scalar.toSmt : Scalar → SmtValue
  | .bool b => .Boolean b
  | .int z => .Numeral z
  | .real r => .Real r
  | .usort i r => .UValue i r

/-- A function argument, as the model's function table receives it. -/
def Scalar.ofSmt : SmtValue → Scalar
  | .Boolean b => .bool b
  | .Numeral z => .int z
  | .Real r => .real r
  | .UValue i r => .usort i r
  | _ => .bool false

@[simp] theorem Scalar.ofSmt_toSmt (v : Scalar) : Scalar.ofSmt v.toSmt = v := by
  cases v <;> rfl

/-- The default model's domain of every uninterpreted sort is every real. -/
theorem default_usortDom : default_typed_model.usortDom = default_usort_dom := rfl

theorem Scalar.mk_typed (s : Srt) (x : s.carrier) :
    __smtx_typeof_value (Scalar.mk s x).toSmt = s.ty ∧
      __smtx_value_canonical default_typed_model.usortDom (Scalar.mk s x).toSmt = true := by
  cases s <;> simp [Scalar.mk, Scalar.toSmt, Srt.ty, __smtx_typeof_value, __smtx_value_canonical,
    default_usortDom, native_usort_mem, default_usort_dom]

def Scalar.equiv : Scalar ≃ Bool ⊕ Int ⊕ ℝ ⊕ (Nat × ℝ) where
  toFun | .bool b => .inl b | .int z => .inr (.inl z) | .real r => .inr (.inr (.inl r))
        | .usort i r => .inr (.inr (.inr (i, r)))
  invFun | .inl b => .bool b | .inr (.inl z) => .int z | .inr (.inr (.inl r)) => .real r
         | .inr (.inr (.inr (i, r))) => .usort i r
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with _ | _ | _ | ⟨_, _⟩ <;> rfl

open Cardinal in
/-- A function symbol's name and arguments, with real arguments among them,
are no more than the reals: so table entries can be told apart by a real. -/
theorem funKey_card : #(native_String × List Scalar) ≤ #ℝ := by
  have hs : #Scalar ≤ 𝔠 := by
    rw [Cardinal.mk_congr Scalar.equiv]
    simp only [mk_sum, mk_prod, mk_fintype, Fintype.card_bool, mk_int, mk_nat, mk_real, lift_id]
    have hnr : ℵ₀ * 𝔠 ≤ 𝔠 := by rw [aleph0_mul_continuum]
    exact add_le_of_le aleph0_le_continuum ((nat_lt_continuum 2).le)
      (add_le_of_le aleph0_le_continuum aleph0_lt_continuum.le
        (add_le_of_le aleph0_le_continuum le_rfl hnr))
  rw [mk_real, mk_prod, lift_id, lift_id]
  calc #native_String * #(List Scalar) ≤ 𝔠 * 𝔠 := by
        apply mul_le_mul'
        · simp; exact aleph0_le_continuum
        · exact (mk_list_le_max _).trans (max_le aleph0_le_continuum hs)
    _ = 𝔠 := mul_eq_self aleph0_le_continuum

/-- An injection of function keys into the reals, chosen once. -/
noncomputable def funEmb : native_String × List Scalar ↪ ℝ :=
  Classical.choice ((Cardinal.le_def _ _).mp funKey_card)

/-! ## A native assignment -/

/-- An assignment of every constant and function symbol, at every sort. A
function symbol's value depends on its name, its arguments, and the sort of
its result. -/
structure Env where
  c : (s : Srt) → native_String → s.carrier
  f : native_String → List Scalar → (s : Srt) → s.carrier

/-- An assignment of Boolean and integer constants only; function symbols
take default values. -/
def Env.ofConsts (cb : native_String → Bool) (cz : native_String → Int) : Env where
  c | .bool, s => cb s
    | .int, s => cz s
    | .real, _ => 0
    | .usort _, _ => 0
  f _ _ s := s.dflt

/-! ## Layer 1: the model, for every assignment at once -/

/-- An injection of the reals that misses `0`. -/
noncomputable def skip0 (x : ℝ) : ℝ := if x < 0 then x else x + 1

theorem skip0_inj : Function.Injective skip0 := by
  intro x y h; unfold skip0 at h; split_ifs at h <;> linarith

theorem skip0_ne (x : ℝ) : skip0 x ≠ 0 := by
  unfold skip0; split_ifs <;> linarith

/-- The table entry of `name` applied to `args`: never `0`, which Logos reserves
for its default function. -/
noncomputable def funCode (p : native_String × List Scalar) : ModelId :=
  skip0 (funEmb p)

theorem funCode_inj : Function.Injective funCode :=
  skip0_inj.comp funEmb.injective

theorem funCode_ne_default (p) : funCode p ≠ native_default_fun_id := by
  simp only [funCode, native_default_fun_id]; exact skip0_ne _

/-- The value at type `T` of something whose scalar value at sort `s` is
`sc s`, and whose function value has table entry `code`. -/
noncomputable def valAt (sc : (s : Srt) → s.carrier) (code : ModelId) (T : SmtType)
    (fallback : SmtValue) : SmtValue :=
  match Srt.ofTy T with
  | some s => (Scalar.mk s (sc s)).toSmt
  | none => match T with
    | .FunType A B => .Fun code A B
    | _ => fallback

theorem valAt_typed (sc : (s : Srt) → s.carrier) (code : ModelId) (T : SmtType)
    (fallback : SmtValue) (h : __smtx_typeof_value fallback = T ∧
      __smtx_value_canonical default_typed_model.usortDom fallback = true) :
    __smtx_typeof_value (valAt sc code T fallback) = T ∧
      __smtx_value_canonical default_typed_model.usortDom (valAt sc code T fallback) = true := by
  unfold valAt
  split
  · rename_i s hs
    rw [← Srt.ty_of_ofTy hs]; exact Scalar.mk_typed s (sc s)
  · split
    · simp [__smtx_typeof_value, __smtx_value_canonical]
    · exact h

open Classical in
noncomputable def funApply (ρ : Env) (fid : ModelId) (A B : SmtType) (i : SmtValue) : SmtValue :=
  if h : ∃ p, funCode p = fid then
    let p := Classical.choose h
    let args := p.2 ++ [Scalar.ofSmt i]
    valAt (ρ.f p.1 args) (funCode (p.1, args)) B (default_typed_model.nativeFuns fid A B i)
  else default_typed_model.nativeFuns fid A B i

theorem funApply_code (ρ : Env) (p : native_String × List Scalar) (A B : SmtType) (i : SmtValue) :
    funApply ρ (funCode p) A B i =
      valAt (ρ.f p.1 (p.2 ++ [Scalar.ofSmt i])) (funCode (p.1, p.2 ++ [Scalar.ofSmt i])) B
        (default_typed_model.nativeFuns (funCode p) A B i) := by
  have h : ∃ q, funCode q = funCode p := ⟨p, rfl⟩
  have hq : Classical.choose h = p := funCode_inj (Classical.choose_spec h)
  simp only [funApply, h, dite_true, hq]

/-- The model of a native assignment. -/
noncomputable def nativeModel (ρ : Env) : SmtModel :=
  { default_typed_model with
    values := fun k => valAt (fun s => ρ.c s k.name) (funCode (k.name, [])) k.ty
      (default_typed_model.values k)
    nativeFuns := funApply ρ }

theorem nativeModel_wf (ρ : Env) : model_wf (nativeModel ρ) := by
  obtain ⟨h1, h2, h3, h4⟩ := default_typed_model_total_typed
  refine ⟨?_, ?_, ?_, h4⟩
  · intro isVar s T hT
    exact (valAt_typed _ _ _ _ ⟨h1 isVar s T hT, h2 isVar s T hT⟩).1
  · intro isVar s T hT
    exact (valAt_typed _ _ _ _ ⟨h1 isVar s T hT, h2 isVar s T hT⟩).2
  · intro fid A B i hwf hi
    have hd := h3 fid A B i hwf hi
    by_cases h0 : fid = native_default_fun_id
    · simpa [native_eval_fun_apply, h0, nativeModel] using hd
    · have hd' : __smtx_typeof_value (default_typed_model.nativeFuns fid A B i) = B ∧
          __smtx_value_canonical default_typed_model.usortDom
            (default_typed_model.nativeFuns fid A B i) = true := by
        simpa [native_eval_fun_apply, h0, model_fun_lookup] using hd
      simp only [native_eval_fun_apply, h0, ite_false, model_fun_lookup, nativeModel]
      unfold funApply
      split
      · exact valAt_typed _ _ _ _ hd'
      · exact hd'

/-! ## Layer 3: the evaluator -/

/-- Native values: scalars, and partial applications of function symbols. -/
inductive FVal where
  | sc (v : Scalar)
  | fn (name : native_String) (args : List Scalar) (A B : SmtType)

noncomputable def FVal.toSmt : FVal → SmtValue
  | .sc v => v.toSmt
  | .fn s args A B => SmtValue.Fun (funCode (s, args)) A B

/-- `valAt`, computed. -/
def valOf (sc : (s : Srt) → s.carrier) (name : native_String) (args : List Scalar)
    (T : SmtType) : Option FVal :=
  match Srt.ofTy T with
  | some s => some (.sc (Scalar.mk s (sc s)))
  | none => match T with
    | .FunType A B => some (.fn name args A B)
    | _ => none

theorem valOf_sound (sc : (s : Srt) → s.carrier) (name : native_String) (args : List Scalar)
    (T : SmtType) (fallback : SmtValue) (v : FVal) (h : valOf sc name args T = some v) :
    valAt sc (funCode (name, args)) T fallback = v.toSmt := by
  unfold valOf at h; unfold valAt
  split
  · rename_i s hs; rw [hs] at h; simp only [Option.some.injEq] at h; subst h; rfl
  · rename_i hs; rw [hs] at h
    split
    · simp only [Option.some.injEq] at h; subst h; rfl
    · simp at h

/-- An argument of type `A`: a scalar of that sort. -/
def argOf (A : SmtType) : FVal → Option Scalar
  | .sc v => if Srt.ofTy A = some v.srt then some v else none
  | .fn .. => none

/-- The native evaluator. `none` is Hermeneia's `incomplete`: the term, or a
subterm, is outside the fragment, and no conclusion is drawn. -/
noncomputable def nEval (ρ : Env) : SmtTerm → Option FVal
  | .Boolean b => some (.sc (.bool b))
  | .Numeral z => some (.sc (.int z))
  | .Rational q => some (.sc (.real (native_rat_to_real q)))
  | .UConst s T => valOf (fun σ => ρ.c σ s) s [] T
  | .Apply f x => match nEval ρ f, nEval ρ x with
    | some (.fn s args A B), some v => match argOf A v with
      | some a => valOf (ρ.f s (args ++ [a])) s (args ++ [a]) B
      | none => none
    | _, _ => none
  | .not x => match nEval ρ x with
    | some (.sc (.bool a)) => some (.sc (.bool (!a)))
    | _ => none
  | .and x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.bool a)), some (.sc (.bool b)) => some (.sc (.bool (a && b)))
    | _, _ => none
  | .or x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.bool a)), some (.sc (.bool b)) => some (.sc (.bool (a || b)))
    | _, _ => none
  | .imp x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.bool a)), some (.sc (.bool b)) => some (.sc (.bool (!a || b)))
    | _, _ => none
  | .xor x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.bool a)), some (.sc (.bool b)) => some (.sc (.bool (!(decide (a = b)))))
    | _, _ => none
  | .eq x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.bool a)), some (.sc (.bool b)) => some (.sc (.bool (decide (a = b))))
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.bool (decide (a = b))))
    | some (.sc (.real a)), some (.sc (.real b)) =>
      some (.sc (.bool (native_veq (.Real a) (.Real b))))
    | some (.sc (.usort i a)), some (.sc (.usort j b)) =>
      some (.sc (.bool (native_veq (.UValue i a) (.UValue j b))))
    | _, _ => none
  | .ite c x y => match nEval ρ c with
    | some (.sc (.bool true)) => match nEval ρ x with
      | some (.sc v) => some (.sc v)
      | _ => none
    | some (.sc (.bool false)) => match nEval ρ y with
      | some (.sc v) => some (.sc v)
      | _ => none
    | _ => none
  | .plus x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.int (a + b)))
    | some (.sc (.real a)), some (.sc (.real b)) => some (.sc (.real (native_rplus a b)))
    | _, _ => none
  | .neg x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.int (a - b)))
    | some (.sc (.real a)), some (.sc (.real b)) => some (.sc (.real (native_rplus a (native_rneg b))))
    | _, _ => none
  | .mult x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.int (a * b)))
    | some (.sc (.real a)), some (.sc (.real b)) => some (.sc (.real (native_rmult a b)))
    | _, _ => none
  | .uneg x => match nEval ρ x with
    | some (.sc (.int a)) => some (.sc (.int (-a)))
    | some (.sc (.real a)) => some (.sc (.real (native_rneg a)))
    | _ => none
  | .lt x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.bool (decide (a < b))))
    | some (.sc (.real a)), some (.sc (.real b)) => some (.sc (.bool (native_rlt a b)))
    | _, _ => none
  | .leq x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.bool (decide (a ≤ b))))
    | some (.sc (.real a)), some (.sc (.real b)) => some (.sc (.bool (native_rleq a b)))
    | _, _ => none
  | .gt x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.bool (decide (b < a))))
    | some (.sc (.real a)), some (.sc (.real b)) => some (.sc (.bool (native_rlt b a)))
    | _, _ => none
  | .geq x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.bool (decide (b ≤ a))))
    | some (.sc (.real a)), some (.sc (.real b)) => some (.sc (.bool (native_rleq b a)))
    | _, _ => none
  | .to_real x => match nEval ρ x with
    | some (.sc (.int a)) => some (.sc (.real (native_int_to_real a)))
    | _ => none
  | _ => none

theorem nativeModel_lookup (ρ : Env) (s : native_String) (T : SmtType) :
    native_model_lookup (nativeModel ρ) s T =
      valAt (fun σ => ρ.c σ s) (funCode (s, [])) T (default_typed_model.values (model_key s T)) := by
  simp [native_model_lookup, nativeModel, model_key]

set_option linter.unusedSimpArgs false in
theorem apply_fun_sound (ρ : Env) (s : native_String) (args : List Scalar) (A B : SmtType)
    (v : FVal) (a : Scalar) (ha : argOf A v = some a) (r : FVal)
    (hr : valOf (ρ.f s (args ++ [a])) s (args ++ [a]) B = some r) :
    __smtx_model_eval_apply (nativeModel ρ) (FVal.fn s args A B).toSmt v.toSmt = r.toSmt := by
  cases v with
  | fn => simp [argOf] at ha
  | sc w =>
    simp only [argOf] at ha
    split at ha
    · simp only [Option.some.injEq] at ha; subst ha
      cases w <;>
        simp only [FVal.toSmt, Scalar.toSmt, __smtx_model_eval_apply, native_eval_fun_apply,
          funCode_ne_default, ite_false, model_fun_lookup, nativeModel, funApply_code, Scalar.ofSmt] <;>
        exact valOf_sound _ _ _ _ _ _ hr
    · simp at ha

set_option linter.unusedSimpArgs false in
/-- **`nEval` is Logos's evaluation**, in the native model. -/
theorem nEval_sound (ρ : Env) (t : SmtTerm) :
    ∀ v : FVal, nEval ρ t = some v → __smtx_model_eval (nativeModel ρ) t = v.toSmt := by
  fun_induction nEval ρ t <;> intro v hv <;>
    (try (simp only [Option.some.injEq] at hv; subst hv)) <;>
    (try simp_all [__smtx_model_eval, FVal.toSmt, Scalar.toSmt,
      __smtx_model_eval_not, __smtx_model_eval_and, __smtx_model_eval_or,
      __smtx_model_eval_imp, __smtx_model_eval_xor, __smtx_model_eval_eq,
      __smtx_model_eval_ite, __smtx_model_eval_plus, __smtx_model_eval__,
      __smtx_model_eval_mult, __smtx_model_eval_uneg, __smtx_model_eval_lt,
      __smtx_model_eval_leq, __smtx_model_eval_gt, __smtx_model_eval_geq,
      __smtx_model_eval_to_real,
      native_not, native_and, native_or, native_veq, native_zplus, native_zneg,
      native_zmult, native_zlt, native_zleq, Int.sub_eq_add_neg])
  -- a constant
  · rename_i s T
    simp only [__smtx_model_eval, nativeModel_lookup]
    exact valOf_sound _ _ _ _ _ _ hv
  -- application of a function symbol
  · rename_i f x s args A B w _ hf a ha ihf ihx
    have h := apply_fun_sound ρ s args A B w a ha v hv
    simp only [FVal.toSmt] at h ihx
    rw [__smtx_model_eval, ihf, ihx]
    · exact h
    · rintro s dd i j rfl; simp [nEval] at hf
    · rintro s dd i rfl; simp [nEval] at hf

/-- The classifier does not overclaim in the other direction: a constructor it
marks unsupported is never evaluated. Checked for all constructors at once. -/
theorem coverage_sound (ρ : Env) :
    ∀ (t : SmtTerm) (why : String), coverage t = .unsupported why → nEval ρ t = none := by
  intro t why h
  cases t <;> simp_all [coverage, nEval]

/-! ## The transfer, once -/

/--
**From any producer's conclusion to a Lean fact.** Logos, Kairos and Telos all
end at `eo_satisfiability t false`; if the native evaluator computes the Lean
Boolean `b` for `t`'s translation under an assignment, `b` is `false`. A caller
obtains `b` by computation (`nEval` reduces on a concrete term), so what is left
of a refutation is a statement about `ρ` in Lean's own terms.
-/
theorem transfer {t : Term} (h : eo_satisfiability t false) (ρ : Env) {b : Bool}
    (hb : nEval ρ (__eo_to_smt t) = some (.sc (.bool b))) : b = false := by
  have h1 := no_true_model h (nativeModel ρ) (nativeModel_wf ρ)
  rw [nEval_sound ρ _ _ hb] at h1
  simpa [FVal.toSmt, Scalar.toSmt] using h1

/-! ## Outside the fragment, the answer is `incomplete`

Integer division is excluded (its value at a zero divisor is the model's
choice), and both the classifier and the evaluator say so: a refutation whose
formula uses it is not carried into Lean, rather than carried wrongly. -/

example : coverage (SmtTerm.div (.Numeral 1) (.Numeral 0))
    = .unsupported "a zero divisor's value is a model-chosen function" := rfl

example : nEval ⟨fun s _ => s.dflt, fun _ _ s => s.dflt⟩
    (SmtTerm.lt (SmtTerm.div (.Numeral 1) (.Numeral 0)) (.Numeral 0)) = none := rfl

end Hermeneia.Cpc

#print axioms Hermeneia.Cpc.nativeModel_wf
#print axioms Hermeneia.Cpc.nEval_sound
#print axioms Hermeneia.Cpc.coverage_sound
#print axioms Hermeneia.Cpc.transfer

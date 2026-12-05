import HermeneiaCpc.Fragment
import Mathlib.Logic.Equiv.List

/-!
# Uninterpreted functions, for every assignment at once

[`Fragment.lean`](Fragment.lean) interprets Boolean and integer constants. This
file adds **function symbols** over them: a constant of type `A₁ → … → Aₙ → B`
with every `Aᵢ` and `B` either `Bool` or `Int`, applied by `Apply`.

Logos gives a function constant the value `Fun fid A B`, and applies it by
looking `fid` up in the model's table of native functions. Here `fid` encodes
the symbol's name and the arguments it has received so far (`funCode`), so a
curried application of any arity is one table: applying `(name, args)` to `v`
either answers `ρf name (args ++ [v])` / `ρp name (args ++ [v])`, or, if more
arguments are due, is again a function `(name, args ++ [v])`.

`nativeModelF` is well formed for every `ρb ρz ρf ρp` (`nativeModelF_wf`);
`nEvalF` extends `nEval` with function constants and application, and agrees
with Logos's evaluation (`nEvalF_sound`); `transferF` is `transfer` for it.
Arguments are passed as integers, a Boolean as `0`/`1`: what matters is only
that `nEvalF` computes exactly what the model does.
-/

open Eo Smtm SmtEval

namespace Hermeneia.Cpc

/-- An argument, as an integer. -/
def argInt : SmtValue → Int
  | .Numeral z => z
  | .Boolean b => if b then 1 else 0
  | _ => 0

/-- The table entry of `name` applied to `args`: never `0`, which Logos reserves
for its default function. -/
noncomputable def funCode (p : native_String × List Int) : ModelId :=
  ((Encodable.encode p : ℕ) : ℝ) + 1

theorem funCode_inj : Function.Injective funCode := by
  intro a b h
  simp only [funCode, add_left_inj, Nat.cast_inj] at h
  exact Encodable.encode_injective h

theorem funCode_ne_default (p) : funCode p ≠ native_default_fun_id := by
  simp only [funCode, native_default_fun_id]; positivity

/-- The result of giving `name` its arguments `args`, at range `B`. -/
noncomputable def funResult (ρf : native_String → List Int → Int) (ρp : native_String → List Int → Bool)
    (name : native_String) (args : List Int) (B : SmtType) (fallback : SmtValue) : SmtValue :=
  match B with
  | .Int => .Numeral (ρf name args)
  | .Bool => .Boolean (ρp name args)
  | .FunType A' B' => .Fun (funCode (name, args)) A' B'
  | _ => fallback

open Classical in
noncomputable def funApply (ρf : native_String → List Int → Int) (ρp : native_String → List Int → Bool)
    (fid : ModelId) (A B : SmtType) (i : SmtValue) : SmtValue :=
  if h : ∃ p, funCode p = fid then
    funResult ρf ρp (Classical.choose h).1 ((Classical.choose h).2 ++ [argInt i]) B
      (default_typed_model.nativeFuns fid A B i)
  else default_typed_model.nativeFuns fid A B i

theorem funApply_code (ρf ρp) (p : native_String × List Int) (A B : SmtType) (i : SmtValue) :
    funApply ρf ρp (funCode p) A B i =
      funResult ρf ρp p.1 (p.2 ++ [argInt i]) B (default_typed_model.nativeFuns (funCode p) A B i) := by
  have h : ∃ q, funCode q = funCode p := ⟨p, rfl⟩
  have hq : Classical.choose h = p := funCode_inj (Classical.choose_spec h)
  simp only [funApply, h, dite_true, hq]

/-- The model of a native assignment of Boolean and integer constants and of
function symbols. -/
noncomputable def nativeModelF (ρb : native_String → Bool) (ρz : native_String → Int)
    (ρf : native_String → List Int → Int) (ρp : native_String → List Int → Bool) : SmtModel :=
  { default_typed_model with
    values := fun k =>
      if k.ty = SmtType.Bool then SmtValue.Boolean (ρb k.name)
      else if k.ty = SmtType.Int then SmtValue.Numeral (ρz k.name)
      else match k.ty with
        | .FunType A B => .Fun (funCode (k.name, [])) A B
        | _ => default_typed_model.values k
    nativeFuns := funApply ρf ρp }

theorem nativeModelF_wf (ρb ρz ρf ρp) : model_wf (nativeModelF ρb ρz ρf ρp) := by
  obtain ⟨h1, h2, h3, h4⟩ := default_typed_model_total_typed
  refine ⟨?_, ?_, ?_, h4⟩
  · intro isVar s T hT
    by_cases hb : T = SmtType.Bool
    · subst hb; simp [nativeModelF, __smtx_typeof_value]
    · by_cases hi : T = SmtType.Int
      · subst hi; simp [nativeModelF, __smtx_typeof_value]
      · simp only [nativeModelF, hb, hi, ite_false]
        split
        · simp [__smtx_typeof_value]
        · exact h1 isVar s T hT
  · intro isVar s T hT
    by_cases hb : T = SmtType.Bool
    · subst hb; simp [nativeModelF, __smtx_value_canonical]
    · by_cases hi : T = SmtType.Int
      · subst hi; simp [nativeModelF, __smtx_value_canonical]
      · simp only [nativeModelF, hb, hi, ite_false]
        split
        · simp [__smtx_value_canonical]
        · exact h2 isVar s T hT
  · intro fid A B i hwf hi
    have hd := h3 fid A B i hwf hi
    by_cases h0 : fid = native_default_fun_id
    · simpa [native_eval_fun_apply, h0, nativeModelF] using hd
    · have hd' : __smtx_typeof_value (default_typed_model.nativeFuns fid A B i) = B ∧
          __smtx_value_canonical default_typed_model.usortDom
            (default_typed_model.nativeFuns fid A B i) = true := by
        simpa [native_eval_fun_apply, h0, model_fun_lookup] using hd
      simp only [native_eval_fun_apply, h0, ite_false, model_fun_lookup, nativeModelF]
      unfold funApply
      split
      · unfold funResult
        split <;> simp_all [__smtx_typeof_value, __smtx_value_canonical]
      · exact hd'

/-! ## The evaluator -/

/-- Native values, with partial applications of function symbols. -/
inductive FVal where
  | bool (b : Bool)
  | int (z : Int)
  | fn (name : native_String) (args : List Int) (A B : SmtType)
deriving DecidableEq

noncomputable def FVal.toSmt : FVal → SmtValue
  | .bool b => SmtValue.Boolean b
  | .int z => SmtValue.Numeral z
  | .fn s args A B => SmtValue.Fun (funCode (s, args)) A B

/-- An argument of type `A`, as `argInt` reads it. -/
def argOf : SmtType → FVal → Option Int
  | .Int, .int z => some z
  | .Bool, .bool b => some (if b then 1 else 0)
  | _, _ => none

def resultOf (ρf : native_String → List Int → Int) (ρp : native_String → List Int → Bool)
    (s : native_String) (args : List Int) : SmtType → Option FVal
  | .Int => some (.int (ρf s args))
  | .Bool => some (.bool (ρp s args))
  | .FunType A' B' => some (.fn s args A' B')
  | _ => none

/-- `nEval`, with function constants and their application. -/
def nEvalF (ρb : native_String → Bool) (ρz : native_String → Int)
    (ρf : native_String → List Int → Int) (ρp : native_String → List Int → Bool) :
    SmtTerm → Option FVal
  | .Boolean b => some (.bool b)
  | .Numeral z => some (.int z)
  | .UConst s .Bool => some (.bool (ρb s))
  | .UConst s .Int => some (.int (ρz s))
  | .UConst s (.FunType A B) => some (.fn s [] A B)
  | .Apply f x => match nEvalF ρb ρz ρf ρp f, nEvalF ρb ρz ρf ρp x with
    | some (.fn s args A B), some v => match argOf A v with
      | some z => resultOf ρf ρp s (args ++ [z]) B
      | none => none
    | _, _ => none
  | .not x => match nEvalF ρb ρz ρf ρp x with
    | some (.bool a) => some (.bool (!a))
    | _ => none
  | .and x y => match nEvalF ρb ρz ρf ρp x, nEvalF ρb ρz ρf ρp y with
    | some (.bool a), some (.bool b) => some (.bool (a && b))
    | _, _ => none
  | .or x y => match nEvalF ρb ρz ρf ρp x, nEvalF ρb ρz ρf ρp y with
    | some (.bool a), some (.bool b) => some (.bool (a || b))
    | _, _ => none
  | .imp x y => match nEvalF ρb ρz ρf ρp x, nEvalF ρb ρz ρf ρp y with
    | some (.bool a), some (.bool b) => some (.bool (!a || b))
    | _, _ => none
  | .xor x y => match nEvalF ρb ρz ρf ρp x, nEvalF ρb ρz ρf ρp y with
    | some (.bool a), some (.bool b) => some (.bool (!(decide (a = b))))
    | _, _ => none
  | .eq x y => match nEvalF ρb ρz ρf ρp x, nEvalF ρb ρz ρf ρp y with
    | some (.bool a), some (.bool b) => some (.bool (decide (a = b)))
    | some (.int a), some (.int b) => some (.bool (decide (a = b)))
    | _, _ => none
  | .ite c x y => match nEvalF ρb ρz ρf ρp c with
    | some (.bool true) => match nEvalF ρb ρz ρf ρp x with
      | some (.bool a) => some (.bool a)
      | some (.int a) => some (.int a)
      | _ => none
    | some (.bool false) => match nEvalF ρb ρz ρf ρp y with
      | some (.bool a) => some (.bool a)
      | some (.int a) => some (.int a)
      | _ => none
    | _ => none
  | .plus x y => match nEvalF ρb ρz ρf ρp x, nEvalF ρb ρz ρf ρp y with
    | some (.int a), some (.int b) => some (.int (a + b))
    | _, _ => none
  | .neg x y => match nEvalF ρb ρz ρf ρp x, nEvalF ρb ρz ρf ρp y with
    | some (.int a), some (.int b) => some (.int (a - b))
    | _, _ => none
  | .mult x y => match nEvalF ρb ρz ρf ρp x, nEvalF ρb ρz ρf ρp y with
    | some (.int a), some (.int b) => some (.int (a * b))
    | _, _ => none
  | .uneg x => match nEvalF ρb ρz ρf ρp x with
    | some (.int a) => some (.int (-a))
    | _ => none
  | .lt x y => match nEvalF ρb ρz ρf ρp x, nEvalF ρb ρz ρf ρp y with
    | some (.int a), some (.int b) => some (.bool (decide (a < b)))
    | _, _ => none
  | .leq x y => match nEvalF ρb ρz ρf ρp x, nEvalF ρb ρz ρf ρp y with
    | some (.int a), some (.int b) => some (.bool (decide (a ≤ b)))
    | _, _ => none
  | .gt x y => match nEvalF ρb ρz ρf ρp x, nEvalF ρb ρz ρf ρp y with
    | some (.int a), some (.int b) => some (.bool (decide (b < a)))
    | _, _ => none
  | .geq x y => match nEvalF ρb ρz ρf ρp x, nEvalF ρb ρz ρf ρp y with
    | some (.int a), some (.int b) => some (.bool (decide (b ≤ a)))
    | _, _ => none
  | _ => none

@[simp] theorem nativeModelF_lookup_bool (ρb ρz ρf ρp) (s : native_String) :
    native_model_lookup (nativeModelF ρb ρz ρf ρp) s SmtType.Bool = SmtValue.Boolean (ρb s) := by
  simp [native_model_lookup, nativeModelF, model_key]

@[simp] theorem nativeModelF_lookup_int (ρb ρz ρf ρp) (s : native_String) :
    native_model_lookup (nativeModelF ρb ρz ρf ρp) s SmtType.Int = SmtValue.Numeral (ρz s) := by
  simp [native_model_lookup, nativeModelF, model_key]

@[simp] theorem nativeModelF_lookup_fun (ρb ρz ρf ρp) (s : native_String) (A B : SmtType) :
    native_model_lookup (nativeModelF ρb ρz ρf ρp) s (SmtType.FunType A B)
      = SmtValue.Fun (funCode (s, [])) A B := by
  simp [native_model_lookup, nativeModelF, model_key]

theorem apply_fun_sound (ρb ρz ρf ρp) (s : native_String) (args : List Int) (A B : SmtType)
    (v : FVal) (z : Int) (hz : argOf A v = some z) (r : FVal)
    (hr : resultOf ρf ρp s (args ++ [z]) B = some r) :
    __smtx_model_eval_apply (nativeModelF ρb ρz ρf ρp) (FVal.fn s args A B).toSmt v.toSmt = r.toSmt := by
  cases A <;> cases v <;> simp only [argOf, reduceCtorEq, Option.some.injEq] at hz <;>
    (try subst hz) <;>
    simp only [FVal.toSmt, __smtx_model_eval_apply, native_eval_fun_apply, funCode_ne_default,
      ite_false, model_fun_lookup, nativeModelF, funApply_code, argInt] <;>
    cases B <;> simp only [resultOf, Option.some.injEq, reduceCtorEq] at hr <;> subst hr <;>
    simp [funResult]

/-- **`nEvalF` is Logos's evaluation**, in the native model. -/
theorem nEvalF_sound (ρb ρz ρf ρp) (t : SmtTerm) :
    ∀ v : FVal, nEvalF ρb ρz ρf ρp t = some v →
      __smtx_model_eval (nativeModelF ρb ρz ρf ρp) t = v.toSmt := by
  fun_induction nEvalF ρb ρz ρf ρp t <;> intro v hv <;>
    (try (simp only [Option.some.injEq] at hv; subst hv)) <;>
    (try simp_all [__smtx_model_eval, FVal.toSmt,
      __smtx_model_eval_not, __smtx_model_eval_and, __smtx_model_eval_or,
      __smtx_model_eval_imp, __smtx_model_eval_xor, __smtx_model_eval_eq,
      __smtx_model_eval_ite, __smtx_model_eval_plus, __smtx_model_eval__,
      __smtx_model_eval_mult, __smtx_model_eval_uneg, __smtx_model_eval_lt,
      __smtx_model_eval_leq, __smtx_model_eval_gt, __smtx_model_eval_geq,
      native_not, native_and, native_or, native_veq, native_zplus, native_zneg,
      native_zmult, native_zlt, native_zleq, Int.sub_eq_add_neg])
  -- application of a function symbol
  rename_i f x s args A B w _ hf z hz ihf ihx
  have h := apply_fun_sound ρb ρz ρf ρp s args A B w z hz v hv
  simp only [FVal.toSmt] at h ihx
  rw [__smtx_model_eval, ihf, ihx]
  · exact h
  · rintro s dd i j rfl; simp [nEvalF] at hf
  · rintro s dd i rfl; simp [nEvalF] at hf

theorem transferF {t : Term} (h : eo_satisfiability t false)
    (ρb : native_String → Bool) (ρz : native_String → Int)
    (ρf : native_String → List Int → Int) (ρp : native_String → List Int → Bool) {b : Bool}
    (hb : nEvalF ρb ρz ρf ρp (__eo_to_smt t) = some (.bool b)) : b = false := by
  have h1 := no_true_model h (nativeModelF ρb ρz ρf ρp) (nativeModelF_wf ρb ρz ρf ρp)
  rw [nEvalF_sound ρb ρz ρf ρp _ _ hb] at h1
  simpa [FVal.toSmt] using h1

end Hermeneia.Cpc

#print axioms Hermeneia.Cpc.nativeModelF_wf
#print axioms Hermeneia.Cpc.nEvalF_sound
#print axioms Hermeneia.Cpc.transferF

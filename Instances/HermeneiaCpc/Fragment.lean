import HermeneiaCpc.Bridge
import HermeneiaCpc.Coverage
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# The fragment, once for every refutation and every sort

[`docs/replay.md`](../../docs/replay.md) step R4, made sort-indexed by
[`docs/tactics-roadmap.md`](../../docs/tactics-roadmap.md) C6. Three general
pieces carry a refutation from **any** producer into Lean by computation alone:

1. `nativeModel ρ`: a globally well-formed model for *every* native assignment
   `ρ : Env` of constants, function symbols and bound variables, at every sort
   the fragment interprets, with `ρ.dom` as the domains of the uninterpreted
   sorts.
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

The fragment today is `Bool`, `Int`, `Real`, bit-vectors and uninterpreted sorts: `true`/`false`,
integer and rational literals, constants and function symbols of those sorts, `not`, `and`,
`or`, `=>`, `xor`, `=`, `ite`, `+`, binary and unary `-`, `*`, `<`, `<=`, `>`,
`>=` (integer and real), `to_real`, and **quantifiers**: bound variables and
`exists` (Logos writes `∀` as `¬∃¬`).

**Bit-vectors** (`BitVec w`): literals, `bvnot`, `bvneg`, `bvand`, `bvor`,
`bvxor`, `bvadd`, `bvsub`, `bvmul`, `bvudiv`, `bvurem`, `bvshl`, `bvlshr`,
the unsigned comparisons, `bvuaddo`, `bvnego`, `concat`, `extract`,
`zero_extend` and `sign_extend`. Each arm returns `bvOf n z`, with `z` the very
`Int` expression Logos's evaluator computes, so one lemma (`bvOf_toSmt`) proves
them all sound; that the expression is the Lean operation is the goal side's
business (`Reflect.lean`).

**Quantifiers** range, as Logos's do, over the typed canonical values of their
sort: every Boolean, integer and real, and at uninterpreted sort `i` the
reals of the domain `ρ.dom i`. `Srt.value_inv` shows those are exactly the
scalars the domains admit; `push_bind` shows binding a variable is Logos's
`native_model_push`. `nEval` evaluates `∃` classically (it is never run), and
only when the body is Boolean at every value. Excluded, with the reason recorded in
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
  /-- Bit-vectors of width `w` (Logos's `BitVec w`, values `Binary w n`). -/
  | bv (w : Nat)
deriving DecidableEq, Repr, Inhabited

/-- A sort's SMT type. -/
def Srt.ty : Srt → SmtType
  | .bool => .Bool
  | .int => .Int
  | .real => .Real
  | .usort i => .USort i
  | .bv w => .BitVec w

/-- The fragment sort of an SMT type, if it has one. -/
def Srt.ofTy : SmtType → Option Srt
  | .Bool => some .bool
  | .Int => some .int
  | .Real => some .real
  | .USort i => some (.usort i)
  | .BitVec w => some (.bv w)
  | _ => none

theorem Srt.ty_of_ofTy {T : SmtType} {s : Srt} (h : Srt.ofTy T = some s) : s.ty = T := by
  cases T <;> simp [Srt.ofTy] at h <;> subst h <;> rfl

/-- A sort's Lean carrier. -/
abbrev Srt.carrier : Srt → Type
  | .bool => Bool
  | .int => Int
  | .real => ℝ
  | .usort _ => ℝ
  | .bv w => BitVec w

/-- A carrier's default value. -/
def Srt.dflt : (s : Srt) → s.carrier
  | .bool => false
  | .int => 0
  | .real => 0
  | .usort _ => 0
  | .bv _ => 0

/-- A native value of some fragment sort. -/
inductive Scalar where
  | bool (b : Bool)
  | int (z : Int)
  | real (r : ℝ)
  | usort (i : Nat) (r : ℝ)
  | bv (w : Nat) (x : BitVec w)
deriving Inhabited

def Scalar.mk : (s : Srt) → s.carrier → Scalar
  | .bool, b => .bool b
  | .int, z => .int z
  | .real, r => .real r
  | .usort i, r => .usort i r
  | .bv w, x => .bv w x

def Scalar.srt : Scalar → Srt
  | .bool _ => .bool
  | .int _ => .int
  | .real _ => .real
  | .usort i _ => .usort i
  | .bv w _ => .bv w

/-- A scalar's value, at its sort. -/
def Scalar.val : (x : Scalar) → x.srt.carrier
  | .bool b => b
  | .int z => z
  | .real r => r
  | .usort _ r => r
  | .bv _ x => x

@[simp] theorem Scalar.mk_val (x : Scalar) : Scalar.mk x.srt x.val = x := by cases x <;> rfl

def Scalar.toSmt : Scalar → SmtValue
  | .bool b => .Boolean b
  | .int z => .Numeral z
  | .real r => .Real r
  | .usort i r => .UValue i r
  | .bv w x => .Binary w x.toNat

/-- A function argument, as the model's function table receives it. -/
def Scalar.ofSmt : SmtValue → Scalar
  | .Boolean b => .bool b
  | .Numeral z => .int z
  | .Real r => .real r
  | .UValue i r => .usort i r
  | .Binary w n => .bv w.toNat (BitVec.ofInt w.toNat n)
  | _ => .bool false

theorem Scalar.bv_ofInt_toNat (w : Nat) (x : BitVec w) :
    ∀ m (_ : m = w), Scalar.bv m (BitVec.ofInt m (x.toNat : Int)) = Scalar.bv w x := by
  rintro m rfl; simp

@[simp] theorem Scalar.ofSmt_binary (w : Nat) (x : BitVec w) :
    Scalar.ofSmt (.Binary w x.toNat) = .bv w x :=
  Scalar.bv_ofInt_toNat w x _ (Int.toNat_natCast w)

@[simp] theorem Scalar.ofSmt_toSmt (v : Scalar) : Scalar.ofSmt v.toSmt = v := by
  cases v with
  | bv w x => exact Scalar.ofSmt_binary w x
  | _ => rfl

theorem pow2_pos (n : Nat) : (0 : Int) < 2 ^ n := by positivity

theorem native_int_pow2_nat (n : Nat) : native_int_pow2 (n : Int) = 2 ^ n := by
  simp [native_int_pow2, native_zexp_total]

/-- A bit-vector of width `n` from an integer, as Logos reduces one: modulo
`2 ^ n`. Every bit-vector arm of `nEval` returns one of these, with Logos's own
integer expression inside, so each arm is Logos's by definition. -/
def bvOf (n : Nat) (z : Int) : Scalar := .bv n (BitVec.ofInt n z)

theorem bvOf_toSmt (n : Nat) (z : Int) :
    (bvOf n z).toSmt = .Binary n (native_mod_total z (native_int_pow2 n)) := by
  simp only [bvOf, Scalar.toSmt, BitVec.toNat_ofInt, native_mod_total, native_int_pow2_nat]
  congr 1
  push_cast
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (pow2_pos n).ne')

/-- A literal `Binary w n` Logos types (`0 ≤ w`, `n` reduced), as a scalar. -/
theorem bvOf_lit {w n : Int} (h : 0 ≤ w ∧ native_mod_total n (native_int_pow2 w) = n) :
    (bvOf w.toNat n).toSmt = .Binary w n := by
  rw [bvOf_toSmt, Int.toNat_of_nonneg h.1, h.2]

/-- A bit-vector's value is reduced. -/
theorem bv_mod (w : Nat) (x : BitVec w) :
    native_mod_total (x.toNat : Int) (native_int_pow2 w) = x.toNat := by
  rw [native_int_pow2_nat, native_mod_total]
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast x.isLt)

/-- ... and stays reduced at a larger width (`zero_extend`). -/
theorem bv_mod_ext (n : Nat) (x : BitVec n) {k : Int} (hk : 0 ≤ k) :
    native_mod_total (x.toNat : Int) (native_int_pow2 (k + n)) = x.toNat := by
  have e : k + n = ((k.toNat + n : Nat) : Int) := by omega
  rw [e, native_int_pow2_nat, native_mod_total]
  apply Int.emod_eq_of_lt (by positivity)
  have := x.isLt
  have : 2 ^ n ≤ 2 ^ (k.toNat + n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast (by omega : x.toNat < 2 ^ (k.toNat + n))

/-- A value of sort `s` the domains `dom` admit: any, but at an uninterpreted
sort, an identifier in its domain. -/
def Srt.inDom (dom : Nat → Set ℝ) : (s : Srt) → s.carrier → Prop
  | .usort i, r => r ∈ dom i
  | _, _ => True

theorem Scalar.mk_typed (dom : Nat → Set ℝ) (s : Srt) (x : s.carrier) (h : s.inDom dom x) :
    __smtx_typeof_value (Scalar.mk s x).toSmt = s.ty ∧
      __smtx_value_canonical dom (Scalar.mk s x).toSmt = true := by
  cases s with
  | bv w =>
    have hm := bv_mod w x
    simp only [Scalar.mk, Scalar.toSmt, Srt.ty, __smtx_typeof_value, __smtx_value_canonical, hm]
    simp [native_ite, SmtEval.native_and, native_zleq, native_zeq, native_int_to_nat,
      SmtEval.native_int_to_nat]
  | _ => simp_all [Scalar.mk, Scalar.toSmt, Srt.ty, __smtx_typeof_value,
    __smtx_value_canonical, native_usort_mem, Srt.inDom]

/-- A value of uninterpreted sort `i` is an identifier. -/
theorem usort_value_inv {v : SmtValue} {i : Nat} (h : __smtx_typeof_value v = SmtType.USort i) :
    ∃ r, v = SmtValue.UValue i r := by
  cases v with
  | UValue j r => simp [__smtx_typeof_value] at h; exact ⟨r, by rw [h]⟩
  | NotValue | Boolean _ | Numeral _ | Real _ | Fun _ _ _ | RegLan _ =>
    simp [__smtx_typeof_value] at h
  | Binary w n =>
    cases hWidth : native_zleq 0 w <;>
      cases hMod : native_zeq n (native_mod_total n (native_int_pow2 w)) <;>
        simp [__smtx_typeof_value, native_ite, SmtEval.native_and, hWidth, hMod] at h
  | Map m =>
    exfalso
    cases typeof_map_value_shape m with
    | inl hMap => rcases hMap with ⟨A, B, hMap⟩; simp [__smtx_typeof_value, hMap] at h
    | inr hNone => simp [__smtx_typeof_value, hNone] at h
  | Set m =>
    exfalso
    cases typeof_map_value_shape m with
    | inl hMap =>
      rcases hMap with ⟨A, B, hMap⟩
      cases B <;> simp [__smtx_typeof_value, __smtx_map_to_set_type, hMap] at h
    | inr hNone => simp [__smtx_typeof_value, __smtx_map_to_set_type, hNone] at h
  | Seq ss =>
    exfalso
    cases typeof_seq_value_shape ss with
    | inl hSeq => rcases hSeq with ⟨A, hSeq⟩; simp [__smtx_typeof_value, hSeq] at h
    | inr hNone => simp [__smtx_typeof_value, hNone] at h
  | Char c =>
    cases hValid : native_char_valid c <;>
      simp [__smtx_typeof_value, SmtEval.native_ite, hValid] at h
  | DtCons s d k =>
    exfalso
    simpa [dt_cons_chain_result] using dt_cons_chain_result_of_dt_cons_value_type h
  | Apply f x =>
    exfalso
    exact apply_value_non_chain_result_impossible
      (U := SmtType.USort i) (by simp [dt_cons_chain_result]) h

/-- A canonical value of a fragment sort is a scalar the domains admit: what an
SMT quantifier ranges over. -/
theorem Srt.value_inv (dom : Nat → Set ℝ) (s : Srt) {v : SmtValue}
    (ht : __smtx_typeof_value v = s.ty) (hc : __smtx_value_canonical dom v = true) :
    ∃ (x : s.carrier) (_ : s.inDom dom x), v = (Scalar.mk s x).toSmt := by
  cases s with
  | bool => obtain ⟨b, rfl⟩ := bool_value_canonical ht; exact ⟨b, trivial, rfl⟩
  | int => obtain ⟨z, rfl⟩ := int_value_canonical ht; exact ⟨z, trivial, rfl⟩
  | real => obtain ⟨r, rfl⟩ := real_value_canonical ht; exact ⟨r, trivial, rfl⟩
  | usort i =>
    obtain ⟨r, rfl⟩ := usort_value_inv ht
    refine ⟨r, ?_, rfl⟩
    simpa [__smtx_value_canonical, native_usort_mem, Srt.inDom] using hc
  | bv w =>
    obtain ⟨n, rfl⟩ := bitvec_value_canonical ht
    have hw : native_nat_to_int w = (w : Int) := rfl
    rw [hw] at hc ⊢
    have hc' : n % (2 : Int) ^ w = n := by
      simp only [__smtx_value_canonical, native_int_pow2_nat, native_mod_total] at hc
      simpa [native_ite, native_zleq, native_zeq, eq_comm] using hc
    refine ⟨BitVec.ofInt w n, trivial, ?_⟩
    rw [Scalar.mk, ← bvOf, bvOf_toSmt, native_int_pow2_nat, native_mod_total, hc']

/-- Bit-vectors of every width are countably many. -/
instance : Countable (Σ w, BitVec w) :=
  Function.Injective.countable (f := fun p : Σ w, BitVec w => (p.1, p.2.toNat))
    (by rintro ⟨w, x⟩ ⟨v, y⟩ h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, h⟩ := h
        simp [BitVec.toNat_inj.mp h])

def Scalar.equiv : Scalar ≃ Bool ⊕ Int ⊕ ℝ ⊕ (Nat × ℝ) ⊕ (Σ w, BitVec w) where
  toFun | .bool b => .inl b | .int z => .inr (.inl z) | .real r => .inr (.inr (.inl r))
        | .usort i r => .inr (.inr (.inr (.inl (i, r)))) | .bv w x => .inr (.inr (.inr (.inr ⟨w, x⟩)))
  invFun | .inl b => .bool b | .inr (.inl z) => .int z | .inr (.inr (.inl r)) => .real r
         | .inr (.inr (.inr (.inl (i, r)))) => .usort i r | .inr (.inr (.inr (.inr ⟨w, x⟩))) => .bv w x
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with _ | _ | _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

open Cardinal in
/-- A function symbol's name and arguments, with real arguments among them,
are no more than the reals: so table entries can be told apart by a real. -/
theorem funKey_card : #(native_String × List Scalar) ≤ #ℝ := by
  have hs : #Scalar ≤ 𝔠 := by
    rw [Cardinal.mk_congr Scalar.equiv]
    have hbv : #(Σ w, BitVec w) ≤ 𝔠 := (mk_le_aleph0).trans aleph0_le_continuum
    simp only [mk_sum, mk_prod, mk_fintype, Fintype.card_bool, mk_int, mk_nat, mk_real, lift_id]
    have hnr : ℵ₀ * 𝔠 ≤ 𝔠 := by rw [aleph0_mul_continuum]
    exact add_le_of_le aleph0_le_continuum ((nat_lt_continuum 2).le)
      (add_le_of_le aleph0_le_continuum aleph0_lt_continuum.le
        (add_le_of_le aleph0_le_continuum le_rfl
          (add_le_of_le aleph0_le_continuum hnr hbv)))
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
  /-- Bound variables, by name and type. -/
  v : native_String → SmtType → Option Scalar
  /-- The identifiers of each uninterpreted sort, as Logos's `usortDom`. -/
  dom : Nat → Set ℝ
  dom_wf : usort_dom_wf dom
  c_dom : ∀ (s : Srt) (n : native_String), s.inDom dom (c s n)
  f_dom : ∀ (n : native_String) (l : List Scalar) (s : Srt), s.inDom dom (f n l s)
  v_dom : ∀ (n : native_String) (T : SmtType) (x : Scalar), v n T = some x →
    x.srt.ty = T ∧ x.srt.inDom dom (Scalar.val x)

theorem Srt.dflt_inDom (s : Srt) : s.inDom default_usort_dom s.dflt := by
  cases s <;> simp [Srt.inDom, Srt.dflt, default_usort_dom]

/-- An assignment of Boolean and integer constants only; function symbols
take default values. -/
def Env.ofConsts (cb : native_String → Bool) (cz : native_String → Int) : Env where
  c | .bool, s => cb s
    | .int, s => cz s
    | .real, _ => 0
    | .usort _, _ => 0
    | .bv _, _ => 0
  f _ _ s := s.dflt
  v _ _ := none
  dom := default_usort_dom
  dom_wf := default_usort_dom_wf
  c_dom s _ := by cases s <;> simp [Srt.inDom, default_usort_dom]
  f_dom _ _ s := s.dflt_inDom
  v_dom _ _ _ h := by simp at h

/-- Bind the variable `n` of sort `σ` to `x`. -/
def Env.bind (ρ : Env) (n : native_String) (σ : Srt) (x : σ.carrier) (h : σ.inDom ρ.dom x) :
    Env :=
  { ρ with
    v := fun n' T => if n' = n ∧ T = σ.ty then some (Scalar.mk σ x) else ρ.v n' T
    v_dom := fun n' T y hy => by
      by_cases e : n' = n ∧ T = σ.ty
      · simp only [e, and_self, ite_true, Option.some.injEq] at hy
        subst hy; obtain ⟨-, rfl⟩ := e
        cases σ <;> exact ⟨rfl, h⟩
      · simp only [e, ite_false] at hy; exact ρ.v_dom n' T y hy }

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

theorem valAt_typed (dom : Nat → Set ℝ) (sc : (s : Srt) → s.carrier) (hsc : ∀ s : Srt, s.inDom dom (sc s))
    (code : ModelId) (T : SmtType)
    (fallback : SmtValue) (h : __smtx_typeof_value fallback = T ∧
      __smtx_value_canonical dom fallback = true) :
    __smtx_typeof_value (valAt sc code T fallback) = T ∧
      __smtx_value_canonical dom (valAt sc code T fallback) = true := by
  unfold valAt
  split
  · rename_i s hs
    rw [← Srt.ty_of_ofTy hs]; exact Scalar.mk_typed dom s (sc s) (hsc s)
  · split
    · simp [__smtx_typeof_value, __smtx_value_canonical]
    · exact h

/-- The model the native one falls back on, for the domains `dom`: Logos's
choice-based model, typed and canonical at every type. -/
noncomputable def baseModel (dom : Nat → Set ℝ) (hdom : usort_dom_wf dom) : SmtModel :=
  default_typed_model_of (uc := dom) (canonical_type_inhabited_of_type_wf hdom)

theorem baseModel_values (dom : Nat → Set ℝ) (hdom : usort_dom_wf dom) (k : SmtModelKey)
    (hT : __smtx_type_wf k.ty = true) :
    __smtx_typeof_value ((baseModel dom hdom).values k) = k.ty ∧
      __smtx_value_canonical dom ((baseModel dom hdom).values k) = true := by
  classical
  have hSpec := Classical.choose_spec (canonical_type_inhabited_of_type_wf hdom k.ty hT)
  simp only [baseModel, default_typed_model_of, hT, dite_true]
  exact ⟨hSpec.1, by simpa [value_canonical] using hSpec.2⟩

theorem baseModel_funs (dom : Nat → Set ℝ) (hdom : usort_dom_wf dom) (fid : ModelId)
    (A B : SmtType) (i : SmtValue) (hB : __smtx_type_wf B = true) :
    __smtx_typeof_value ((baseModel dom hdom).nativeFuns fid A B i) = B ∧
      __smtx_value_canonical dom ((baseModel dom hdom).nativeFuns fid A B i) = true := by
  have hd := type_default_typed_canonical_of_type_wf hdom B hB
  simp only [baseModel, default_typed_model_of]
  exact ⟨hd.1, by simpa [value_canonical] using hd.2⟩

open Classical in
noncomputable def funApply (ρ : Env) (fid : ModelId) (A B : SmtType) (i : SmtValue) : SmtValue :=
  if h : ∃ p, funCode p = fid then
    let p := Classical.choose h
    let args := p.2 ++ [Scalar.ofSmt i]
    valAt (ρ.f p.1 args) (funCode (p.1, args)) B ((baseModel ρ.dom ρ.dom_wf).nativeFuns fid A B i)
  else (baseModel ρ.dom ρ.dom_wf).nativeFuns fid A B i

theorem funApply_code (ρ : Env) (p : native_String × List Scalar) (A B : SmtType) (i : SmtValue) :
    funApply ρ (funCode p) A B i =
      valAt (ρ.f p.1 (p.2 ++ [Scalar.ofSmt i])) (funCode (p.1, p.2 ++ [Scalar.ofSmt i])) B
        ((baseModel ρ.dom ρ.dom_wf).nativeFuns (funCode p) A B i) := by
  have h : ∃ q, funCode q = funCode p := ⟨p, rfl⟩
  have hq : Classical.choose h = p := funCode_inj (Classical.choose_spec h)
  simp only [funApply, h, dite_true, hq]

/-- The model of a native assignment: constants and function symbols from
`ρ`, bound variables from `ρ.v`, the domains `ρ.dom`. -/
noncomputable def nativeModel (ρ : Env) : SmtModel where
  values k :=
    if k.isVar then
      match ρ.v k.name k.ty with
      | some x => x.toSmt
      | none => (baseModel ρ.dom ρ.dom_wf).values k
    else valAt (fun s => ρ.c s k.name) (funCode (k.name, [])) k.ty
      ((baseModel ρ.dom ρ.dom_wf).values k)
  nativeFuns := funApply ρ
  usortDom := ρ.dom

theorem Scalar.typed_of (dom : Nat → Set ℝ) (x : Scalar) (h : x.srt.inDom dom x.val) :
    __smtx_typeof_value x.toSmt = x.srt.ty ∧ __smtx_value_canonical dom x.toSmt = true := by
  have := Scalar.mk_typed dom x.srt x.val h
  rwa [Scalar.mk_val] at this

theorem nativeModel_wf (ρ : Env) : model_wf (nativeModel ρ) := by
  have hval : ∀ (k : SmtModelKey), __smtx_type_wf k.ty = true →
      __smtx_typeof_value ((nativeModel ρ).values k) = k.ty ∧
        __smtx_value_canonical ρ.dom ((nativeModel ρ).values k) = true := by
    intro k hT
    have hb := baseModel_values ρ.dom ρ.dom_wf k hT
    simp only [nativeModel]
    split
    · split
      · rename_i x hx
        obtain ⟨hty, hin⟩ := ρ.v_dom _ _ _ hx
        rw [← hty]; exact Scalar.typed_of ρ.dom x hin
      · exact hb
    · exact valAt_typed ρ.dom _ (fun s => ρ.c_dom s _) _ _ _ hb
  refine ⟨fun isVar s T hT => (hval ⟨isVar, s, T⟩ hT).1,
    fun isVar s T hT => (hval ⟨isVar, s, T⟩ hT).2, ?_, ρ.dom_wf⟩
  intro fid A B i hwf hi
  have hB : __smtx_type_wf B = true := (fun_type_wf_components_of_wf hwf).2
  have hd := baseModel_funs ρ.dom ρ.dom_wf fid A B i hB
  by_cases h0 : fid = native_default_fun_id
  · have hd0 := type_default_typed_canonical_of_type_wf ρ.dom_wf B hB
    simp only [native_eval_fun_apply, h0, ite_true]
    exact ⟨hd0.1, by simpa [value_canonical, nativeModel] using hd0.2⟩
  · simp only [native_eval_fun_apply, h0, ite_false, model_fun_lookup, nativeModel]
    unfold funApply
    split
    · exact valAt_typed ρ.dom _ (fun s => ρ.f_dom _ _ s) _ _ _ hd
    · exact hd

/-- Binding a variable is Logos's `push`. -/
theorem push_bind (ρ : Env) (n : native_String) (σ : Srt) (x : σ.carrier) (h : σ.inDom ρ.dom x) :
    native_model_push (nativeModel ρ) n σ.ty (Scalar.mk σ x).toSmt = nativeModel (ρ.bind n σ x h) := by
  simp only [native_model_push, nativeModel, Env.bind]
  congr 1
  funext k
  by_cases e : k = { isVar := true, name := n, ty := σ.ty }
  · subst e; simp
  · simp only [e, ↓reduceIte]
    split
    · rename_i hv
      have : ¬ (k.name = n ∧ k.ty = σ.ty) := by
        rintro ⟨h1, h2⟩; apply e; cases k; simp_all
      simp [this]
    · rfl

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
subterm, is outside the fragment, and no conclusion is drawn.

`∃ x : σ, φ` ranges over the values of `σ` the domains admit, as Logos's
does, and is evaluated only if `φ` is Boolean at every one of them. Its value
is classical: `nEval` is a specification, never run. -/
noncomputable def nEval (ρ : Env) : SmtTerm → Option FVal
  | .Var s T => (ρ.v s T).map .sc
  | .exists s T body => match Srt.ofTy T with
    | some σ =>
      haveI := Classical.propDecidable
      if ∀ x (hx : σ.inDom ρ.dom x), ∃ b, nEval (ρ.bind s σ x hx) body = some (.sc (.bool b)) then
        some (.sc (.bool (decide (∃ x, ∃ hx : σ.inDom ρ.dom x,
          nEval (ρ.bind s σ x hx) body = some (.sc (.bool true))))))
      else none
    | none => none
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
    | some (.sc (.bv n a)), some (.sc (.bv m b)) =>
      some (.sc (.bool (native_veq (.Binary n a.toNat) (.Binary m b.toNat))))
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
  -- bit-vectors: Logos's integer expression, reduced modulo `2 ^ n` (`toSmt_ofInt`)
  | .Binary w n =>
    if 0 ≤ w ∧ native_mod_total n (native_int_pow2 w) = n then
      some (.sc (bvOf w.toNat n))
    else none
  | .bvnot x => match nEval ρ x with
    | some (.sc (.bv n a)) => some (.sc (bvOf n ((native_binary_not n a.toNat))))
    | _ => none
  | .bvneg x => match nEval ρ x with
    | some (.sc (.bv n a)) => some (.sc (bvOf n ((native_zneg a.toNat))))
    | _ => none
  | .bvand x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.bv n a)), some (.sc (.bv _ b)) =>
      some (.sc (bvOf n ((native_binary_and n a.toNat b.toNat))))
    | _, _ => none
  | .bvor x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.bv n a)), some (.sc (.bv _ b)) =>
      some (.sc (bvOf n ((native_binary_or n a.toNat b.toNat))))
    | _, _ => none
  | .bvxor x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.bv n a)), some (.sc (.bv _ b)) =>
      some (.sc (bvOf n ((native_binary_xor n a.toNat b.toNat))))
    | _, _ => none
  | .bvadd x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.bv n a)), some (.sc (.bv _ b)) =>
      some (.sc (bvOf n ((native_zplus a.toNat b.toNat))))
    | _, _ => none
  | .bvsub x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.bv n a)), some (.sc (.bv m b)) =>
      some (.sc (bvOf n
        (native_zplus a.toNat (native_mod_total (native_zneg b.toNat) (native_int_pow2 m)))))
    | _, _ => none
  | .bvmul x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.bv n a)), some (.sc (.bv _ b)) =>
      some (.sc (bvOf n ((native_zmult a.toNat b.toNat))))
    | _, _ => none
  | .bvudiv x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.bv n a)), some (.sc (.bv _ b)) =>
      some (.sc (bvOf n ((native_ite (native_zeq b.toNat 0) (native_binary_max n)
        (native_div_total a.toNat b.toNat)))))
    | _, _ => none
  | .bvurem x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.bv n a)), some (.sc (.bv _ b)) =>
      some (.sc (bvOf n ((native_ite (native_zeq b.toNat 0) a.toNat
        (native_mod_total a.toNat b.toNat)))))
    | _, _ => none
  | .bvshl x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.bv n a)), some (.sc (.bv _ b)) =>
      some (.sc (bvOf n ((native_zmult a.toNat (native_int_pow2 b.toNat)))))
    | _, _ => none
  | .bvlshr x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.bv n a)), some (.sc (.bv _ b)) =>
      some (.sc (bvOf n ((native_div_total a.toNat (native_int_pow2 b.toNat)))))
    | _, _ => none
  | .bvult x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.bv _ a)), some (.sc (.bv _ b)) => some (.sc (.bool (native_zlt a.toNat b.toNat)))
    | _, _ => none
  | .bvugt x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.bv _ a)), some (.sc (.bv _ b)) => some (.sc (.bool (native_zlt b.toNat a.toNat)))
    | _, _ => none
  | .bvule x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.bv n a)), some (.sc (.bv m b)) => some (.sc (.bool (native_zlt a.toNat b.toNat ||
        native_veq (.Binary m b.toNat) (.Binary n a.toNat))))
    | _, _ => none
  | .bvuge x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.bv n a)), some (.sc (.bv m b)) => some (.sc (.bool (native_zlt b.toNat a.toNat ||
        native_veq (.Binary n a.toNat) (.Binary m b.toNat))))
    | _, _ => none
  | .bvuaddo x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.bv n a)), some (.sc (.bv _ b)) =>
      some (.sc (.bool (native_zleq (native_int_pow2 n) (native_zplus a.toNat b.toNat))))
    | _, _ => none
  | .bvnego x => match nEval ρ x with
    | some (.sc (.bv n a)) =>
      some (.sc (.bool (native_zeq a.toNat (native_int_pow2 (native_zplus n (native_zneg 1))))))
    | _ => none
  | .concat x y => match nEval ρ x, nEval ρ y with
    | some (.sc (.bv n a)), some (.sc (.bv m b)) =>
      some (.sc (bvOf (n + m) (native_binary_concat n a.toNat m b.toNat)))
    | _, _ => none
  | .extract i j x => match nEval ρ i, nEval ρ j, nEval ρ x with
    | some (.sc (.int i)), some (.sc (.int j)), some (.sc (.bv n a)) =>
      if 0 ≤ native_zplus (native_zplus i 1) (native_zneg j) then
        some (.sc (bvOf (native_zplus (native_zplus i 1) (native_zneg j)).toNat
          (native_binary_extract n a.toNat i j)))
      else none
    | _, _, _ => none
  | .zero_extend k x => match nEval ρ k, nEval ρ x with
    | some (.sc (.int k)), some (.sc (.bv n a)) =>
      if 0 ≤ k then some (.sc (bvOf (k.toNat + n) a.toNat)) else none
    | _, _ => none
  | .sign_extend k x => match nEval ρ k, nEval ρ x with
    | some (.sc (.int k)), some (.sc (.bv n a)) =>
      if 0 ≤ k then some (.sc (bvOf (k.toNat + n) (native_binary_uts n a.toNat)))
      else none
    | _, _ => none
  | _ => none

theorem nativeModel_lookup (ρ : Env) (s : native_String) (T : SmtType) :
    native_model_lookup (nativeModel ρ) s T =
      valAt (fun σ => ρ.c σ s) (funCode (s, [])) T
        ((baseModel ρ.dom ρ.dom_wf).values (model_key s T)) := by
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
      have e := Scalar.ofSmt_toSmt w
      cases w <;>
        simp only [FVal.toSmt, Scalar.toSmt, __smtx_model_eval_apply, native_eval_fun_apply,
          funCode_ne_default, ite_false, model_fun_lookup, nativeModel, funApply_code] at e ⊢ <;>
        rw [e] <;> exact valOf_sound _ _ _ _ _ _ hr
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
      __smtx_model_eval_to_real, ↓bvOf_toSmt, ↓bvOf_lit, bv_mod_ext,
      __smtx_model_eval_bvnot, __smtx_model_eval_bvneg, __smtx_model_eval_bvand,
      __smtx_model_eval_bvor, __smtx_model_eval_bvxor, __smtx_model_eval_bvadd,
      __smtx_model_eval_bvsub, __smtx_model_eval_bvmul, __smtx_model_eval_bvudiv,
      __smtx_model_eval_bvurem, __smtx_model_eval_bvshl, __smtx_model_eval_bvlshr,
      __smtx_model_eval_bvult, __smtx_model_eval_bvugt, __smtx_model_eval_bvule,
      __smtx_model_eval_bvuge, __smtx_model_eval_bvuaddo, __smtx_model_eval_bvnego,
      __smtx_model_eval_concat, __smtx_model_eval_extract, __smtx_model_eval_zero_extend,
      __smtx_model_eval_sign_extend,
      native_not, native_and, native_or, native_veq, native_zplus, native_zneg,
      native_zmult, native_zlt, native_zleq, Int.sub_eq_add_neg])
  -- a bound variable
  · obtain ⟨a, ha, rfl⟩ := hv
    simp only [native_model_var_lookup, nativeModel, ha]
    cases a <;> rfl
  -- `∃`: Logos's ranges over typed canonical values, which are the scalars
  -- the domains admit
  · rename_i ρ s T body σ hσ hall ih
    obtain rfl := Srt.ty_of_ofTy hσ
    have key : (∃ v, __smtx_typeof_value v = σ.ty ∧
        __smtx_value_canonical (nativeModel ρ).usortDom v = true ∧
        __smtx_model_eval (native_model_push (nativeModel ρ) s σ.ty v) body = SmtValue.Boolean true) ↔
        ∃ x, ∃ hx : σ.inDom ρ.dom x, nEval (ρ.bind s σ x hx) body = some (.sc (.bool true)) := by
      constructor
      · rintro ⟨v, ht, hc, he⟩
        obtain ⟨x, hx, rfl⟩ := Srt.value_inv ρ.dom σ ht hc
        rw [push_bind ρ s σ x hx] at he
        refine ⟨x, hx, ?_⟩
        rcases hall x hx with h | h
        · rw [ih x hx _ h] at he; simp at he
        · exact h
      · rintro ⟨x, hx, h⟩
        have ht := Scalar.mk_typed ρ.dom σ x hx
        refine ⟨(Scalar.mk σ x).toSmt, ht.1, ht.2, ?_⟩
        rw [push_bind ρ s σ x hx, ih x hx _ h]
    split
    · rename_i hp; simp [key.1 hp]
    · rename_i hp; simp [mt key.2 hp]
  -- a constant
  · rename_i ρ s T
    simp only [__smtx_model_eval, nativeModel_lookup]
    exact valOf_sound _ _ _ _ _ _ hv
  -- application of a function symbol
  · rename_i ρ f x s args A B w _ hf a ha ihf ihx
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

example : nEval (Env.ofConsts (fun _ => false) (fun _ => 0))
    (SmtTerm.lt (SmtTerm.div (.Numeral 1) (.Numeral 0)) (.Numeral 0)) = none := rfl

end Hermeneia.Cpc

#print axioms Hermeneia.Cpc.nativeModel_wf
#print axioms Hermeneia.Cpc.nEval_sound
#print axioms Hermeneia.Cpc.coverage_sound
#print axioms Hermeneia.Cpc.transfer

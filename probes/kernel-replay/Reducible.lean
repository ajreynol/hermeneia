import HermeneiaKairos.Prover
open Eo SmtEval

/-! Logos's `__eo_is_closed_rec` is defined by well-founded recursion, so the kernel
cannot evaluate it. `closedS` computes the same function by structural recursion, and
`closedS_eq` proves they agree, so a goal can be rewritten into a kernel-reducible form. -/
set_option linter.internalConstructors false

/-- `__eo_is_closed_rec`'s lookup of a variable in the binder list, structurally. -/
def memS (v : Term) : Term → Term
  | Term.Stuck => Term.Stuck
  | Term.__eo_List_nil => Term.Boolean false
  | Term.Apply (Term.Apply Term.__eo_List_cons x) vs => __eo_ite (__eo_eq v x) (Term.Boolean true) (memS v vs)
  | _ => Term.Boolean true

/-- `__eo_is_closed_rec`, by structural recursion on the term. -/
def closedS : Term → Term → Term
  | Term.Stuck, _ => Term.Stuck
  | _, Term.Stuck => Term.Stuck
  | Term.Var s T, env => memS (Term.Var s T) env
  | Term.Apply (Term.Apply (Term.UOp UserOp.lambda) vs) x, env => closedS x (__eo_list_concat Term.__eo_List_cons vs env)
  | Term.Apply (Term.Apply (Term.UOp UserOp.forall) vs) x, env => closedS x (__eo_list_concat Term.__eo_List_cons vs env)
  | Term.Apply (Term.Apply (Term.UOp UserOp.exists) vs) x, env => closedS x (__eo_list_concat Term.__eo_List_cons vs env)
  | Term.Apply f x, env => __eo_and (closedS f env) (closedS x env)
  | Term.UOp1 _ x, env => closedS x env
  | Term.UOp2 _ x x2, env => __eo_and (closedS x env) (closedS x2 env)
  | Term.UOp3 _ x x2 x3, env => __eo_and (__eo_and (closedS x env) (closedS x2 env)) (closedS x3 env)
  | _, _ => Term.Boolean true

theorem closedS_var (s T env : Term) : closedS (Term.Var s T) env = memS (Term.Var s T) env := by
  cases env <;> simp [closedS, memS]

theorem memS_other (v env : Term) (h1 : env ≠ Term.Stuck) (h2 : env ≠ Term.__eo_List_nil)
    (h3 : ∀ x vs, env ≠ Term.Apply (Term.Apply Term.__eo_List_cons x) vs) : memS v env = Term.Boolean true := by
  unfold memS; split <;> simp_all

theorem closedS_eq (t env : Term) : __eo_is_closed_rec t env = closedS t env := by
  fun_induction __eo_is_closed_rec t env
  case case4 ih => simp_all (config := {zetaDelta := true}) [closedS_var, memS]
  case case12 t env hS hE hN hC _ _ _ hA hU1 hU2 hU3 =>
    cases t with
    | Var s T => rw [closedS_var, memS_other _ _ hE (hN s T rfl) (fun x vs => hC s T x vs rfl)]
    | Apply f x => exact absurd rfl (hA f x)
    | UOp1 u x => exact absurd rfl (hU1 u x)
    | UOp2 u x y => exact absurd rfl (hU2 u x y)
    | UOp3 u x y z => exact absurd rfl (hU3 u x y z)
    | Stuck => exact absurd rfl hS
    | _ => unfold closedS; split <;> simp_all
  all_goals simp_all [closedS, memS]

theorem is_closed_eq (t : Term) : __eo_is_closed t = (match t with | Term.Stuck => Term.Stuck | t => closedS t Term.__eo_List_nil) := by
  unfold __eo_is_closed; split <;> simp [closedS_eq]


namespace KR

/-! ## Fuel copies of the two merges

`__mvar_mul_mvar` and `__poly_add` merge two sorted lists, so neither recurses on
one argument, and Lean defines them by well-founded recursion, which the kernel
cannot evaluate. The copies take fuel; with fuel above the size of the arguments
they agree with the originals. -/

/-- A size that decreases on every recursive call below (they all go under `Apply`). -/
def tsize : Term → Nat
  | Term.Apply f x => tsize f + tsize x + 1
  | _ => 1

theorem tsize_pos (t : Term) : 0 < tsize t := by cases t <;> simp [tsize]

def mvarF : Nat → Term → Term → Term
  | 0, _, _ => Term.Stuck
  | n+1, a, b => match a, b with
    | Term.Stuck , _  => Term.Stuck
    | _ , Term.Stuck  => Term.Stuck
    | (Term.Apply (Term.Apply Term.__eo_List_cons a1) a2), (Term.Apply (Term.Apply Term.__eo_List_cons c1) c2) =>
      let _v0 := (Term.Apply Term.__eo_List_cons a1)
      let _v1 := (Term.Apply Term.__eo_List_cons c1)
      (__eo_ite (__eo_cmp c1 a1) (__eo_mk_apply _v0 (mvarF n a2 (Term.Apply _v1 c2))) (__eo_mk_apply _v1 (mvarF n (Term.Apply _v0 a2) c2)))
    | a2, Term.__eo_List_nil => a2
    | Term.__eo_List_nil, c2 => c2
    | _, _ => Term.Stuck

theorem mvarF_eq (a b : Term) : ∀ n, tsize a + tsize b < n → mvarF n a b = __mvar_mul_mvar a b := by
  fun_induction __mvar_mul_mvar a b with
  | case3 a1 a2 c1 c2 _ _ ih1 ih2 =>
    intro n hn
    cases n with
    | zero => omega
    | succ k =>
      simp only [mvarF]
      rw [ih1 k (by simp (config := {zetaDelta := true}) only [tsize] at hn ⊢; omega),
          ih2 k (by simp (config := {zetaDelta := true}) only [tsize] at hn ⊢; omega)]
  | _ =>
    intro n hn
    cases n with
    | zero => omega
    | succ k => simp_all [mvarF]

def mvarT (a b : Term) : Term := mvarF (tsize a + tsize b + 1) a b
theorem mvarT_eq : mvarT = __mvar_mul_mvar := by
  funext a b; exact mvarF_eq a b _ (by omega)

def polyAddF : Nat → Term → Term → Term
  | 0, _, _ => Term.Stuck
  | n+1, a, b => match a, b with
    | Term.Stuck , _  => Term.Stuck
    | _ , Term.Stuck  => Term.Stuck
    | (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_poly) (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_mon) a1) c1)) p1), (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_poly) (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_mon) a2) c2)) p2) =>
      let _v0 := (Term.Apply (Term.UOp UserOp._at__at_mon) a1)
      let _v1 := (Term.Apply (Term.UOp UserOp._at__at_poly) (Term.Apply _v0 c1))
      let _v2 := (Term.Apply (Term.UOp UserOp._at__at_poly) (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_mon) a2) c2))
      let _v3 := (polyAddF n p1 p2)
      let _v4 := (__eo_add c1 c2)
      (__eo_ite (__eo_eq a1 a2) (__eo_ite (__eo_eq _v4 (Term.Rational (native_mk_rational 0 1))) _v3 (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp._at__at_poly) (__eo_mk_apply _v0 _v4)) _v3)) (__eo_ite (__eo_cmp a2 a1) (__eo_mk_apply _v1 (polyAddF n p1 (Term.Apply _v2 p2))) (__eo_mk_apply _v2 (polyAddF n (Term.Apply _v1 p1) p2))))
    | (Term.UOp UserOp._at__at_poly_zero), p => p
    | p, (Term.UOp UserOp._at__at_poly_zero) => p
    | _, _ => Term.Stuck

theorem polyAddF_eq (a b : Term) : ∀ n, tsize a + tsize b < n → polyAddF n a b = __poly_add a b := by
  fun_induction __poly_add a b with
  | case3 a1 c1 p1 a2 c2 p2 _ _ _ _ _ ih1 ih2 ih3 =>
    intro n hn
    cases n with
    | zero => omega
    | succ k =>
      simp only [polyAddF]
      rw [ih1 k (by simp (config := {zetaDelta := true}) only [tsize] at hn ⊢; omega),
          ih2 k (by simp (config := {zetaDelta := true}) only [tsize] at hn ⊢; omega),
          ih3 k (by simp (config := {zetaDelta := true}) only [tsize] at hn ⊢; omega)]
  | _ =>
    intro n hn
    cases n with
    | zero => omega
    | succ k => simp_all [polyAddF]

def polyAddT (a b : Term) : Term := polyAddF (tsize a + tsize b + 1) a b
theorem polyAddT_eq : polyAddT = __poly_add := by
  funext a b; exact polyAddF_eq a b _ (by omega)

/-! ## Structural copies of the functions between them and the rule

Each is Logos's definition with the two merges replaced by their copies. -/

def monMulS : Term -> Term -> Term
  | (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_mon) a1) c1), (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_mon) a2) c2) => (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp._at__at_mon) (mvarT a1 a2)) (__eo_mul c1 c2))
  | _, _ => Term.Stuck
theorem monMulS_eq : monMulS = __mon_mul_mon := by
  funext a b; unfold monMulS __mon_mul_mon; split <;> simp [mvarT_eq]

def mergePairsS : Term -> Term
  | Term.Stuck  => Term.Stuck
  | (Term.Apply (Term.Apply Term.__eo_List_cons q1) (Term.Apply (Term.Apply Term.__eo_List_cons q2) ps)) => (__eo_mk_apply (__eo_mk_apply Term.__eo_List_cons (polyAddT q1 q2)) (mergePairsS ps))
  | ps => ps
theorem mergePairsS_eq : mergePairsS = __poly_merge_pairs := by
  funext ps; fun_induction __poly_merge_pairs ps <;> simp_all [mergePairsS, polyAddT_eq]

def polySumRecS : Term -> Term -> Term
  | Term.Stuck , _  => Term.Stuck
  | _ , Term.Stuck  => Term.Stuck
  | f, Term.__eo_List_nil => (Term.UOp UserOp._at__at_poly_zero)
  | f, (Term.Apply (Term.Apply Term.__eo_List_cons q) Term.__eo_List_nil) => q
  | (Term.Apply (Term.Apply Term.__eo_List_cons x) f), ps => (polySumRecS f (mergePairsS ps))
  | _, _ => Term.Stuck
theorem polySumRecS_eq : polySumRecS = __poly_sum_rec := by
  funext f ps; fun_induction __poly_sum_rec f ps <;> simp_all [polySumRecS, mergePairsS_eq]

def polySumS : Term -> Term
  | Term.Stuck  => Term.Stuck
  | ps => (polySumRecS ps ps)
theorem polySumS_eq : polySumS = __poly_sum := by
  funext ps; unfold polySumS __poly_sum; split <;> simp [polySumRecS_eq]

def mulMonRunsS : Term -> Term -> Term
  | Term.Stuck , _  => Term.Stuck
  | m1, (Term.UOp UserOp._at__at_poly_zero) => Term.__eo_List_nil
  | m1, (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_poly) m2) p2) => (__poly_runs_cons (monMulS m1 m2) (mulMonRunsS m1 p2))
  | _, _ => Term.Stuck
theorem mulMonRunsS_eq : mulMonRunsS = __poly_mul_mon_runs := by
  funext m p; fun_induction __poly_mul_mon_runs m p <;> simp_all [mulMonRunsS, monMulS_eq]

def mulListS : Term -> Term -> Term
  | _ , Term.Stuck  => Term.Stuck
  | (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_poly) m) p1), p => (__eo_mk_apply (__eo_mk_apply Term.__eo_List_cons (polySumS (mulMonRunsS m p))) (mulListS p1 p))
  | (Term.UOp UserOp._at__at_poly_zero), p => Term.__eo_List_nil
  | _, _ => Term.Stuck
theorem mulListS_eq : mulListS = __poly_mul_list := by
  funext a b; fun_induction __poly_mul_list a b <;> simp_all [mulListS, polySumS_eq, mulMonRunsS_eq]

def polyMulS : Term -> Term -> Term
  | Term.Stuck , _  => Term.Stuck
  | _ , Term.Stuck  => Term.Stuck
  | p1, (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_poly) m) (Term.UOp UserOp._at__at_poly_zero)) => (polySumS (mulMonRunsS m p1))
  | p1, p => (polySumS (mulListS p1 p))
theorem polyMulS_eq : polyMulS = __poly_mul := by
  funext a b; unfold polyMulS __poly_mul; split <;> simp_all [polySumS_eq, mulMonRunsS_eq, mulListS_eq]

/-! ## The normaliser, with fuel

`__get_arith_poly_norm` and its summands are mutually recursive and defined by
well-founded recursion (measures `2·size+1` and `2·size+2`). The copies count
down fuel instead. -/

mutual
def getF : Nat → Term → Term
  | 0, _ => Term.Stuck
  | n+1, t => match t with
      | Term.Stuck  => Term.Stuck
      | (Term.Apply (Term.UOp UserOp.__eoo_neg_2) a1) => (__poly_neg (getF n a1))
      | (Term.Apply (Term.Apply (Term.UOp UserOp.plus) a1) a2) => (polySumS (__eo_mk_apply (__eo_mk_apply Term.__eo_List_cons (getF n a1)) (sumF n a2)))
      | (Term.Apply (Term.Apply (Term.UOp UserOp.neg) a1) a2) => (polyAddT (getF n a1) (__poly_neg (getF n a2)))
      | (Term.Apply (Term.Apply (Term.UOp UserOp.mult) a1) a2) => (polyMulS (getF n a1) (getF n a2))
      | (Term.Apply (Term.Apply (Term.UOp UserOp.qdiv) a1) a2) =>
        let _v0 := (__eo_to_q a2)
        (__eo_ite (__eo_ite (__eo_is_q _v0) (__eo_not (__eo_eq _v0 (Term.Rational (native_mk_rational 0 1)))) (Term.Boolean false)) (polySumS (mulMonRunsS (__eo_mk_apply (Term.Apply (Term.UOp UserOp._at__at_mon) Term.__eo_List_nil) (__eo_qdiv (Term.Rational (native_mk_rational 1 1)) _v0)) (getF n a1))) (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_poly) (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_mon) (Term.Apply (Term.Apply Term.__eo_List_cons (Term.Apply (Term.Apply (Term.UOp UserOp.qdiv) a1) a2)) Term.__eo_List_nil)) (Term.Rational (native_mk_rational 1 1)))) (Term.UOp UserOp._at__at_poly_zero)))
      | (Term.Apply (Term.Apply (Term.UOp UserOp.qdiv_total) a1) a2) =>
        let _v0 := (__eo_to_q a2)
        (__eo_ite (__eo_ite (__eo_is_q _v0) (__eo_not (__eo_eq _v0 (Term.Rational (native_mk_rational 0 1)))) (Term.Boolean false)) (polySumS (mulMonRunsS (__eo_mk_apply (Term.Apply (Term.UOp UserOp._at__at_mon) Term.__eo_List_nil) (__eo_qdiv (Term.Rational (native_mk_rational 1 1)) _v0)) (getF n a1))) (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_poly) (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_mon) (Term.Apply (Term.Apply Term.__eo_List_cons (Term.Apply (Term.Apply (Term.UOp UserOp.qdiv_total) a1) a2)) Term.__eo_List_nil)) (Term.Rational (native_mk_rational 1 1)))) (Term.UOp UserOp._at__at_poly_zero)))
      | (Term.Apply (Term.UOp UserOp.to_real) a1) => (getF n a1)
      | a =>
        let _v0 := (__eo_to_q a)
        (__eo_ite (__eo_is_q _v0) (__eo_ite (__eo_is_eq _v0 (Term.Rational (native_mk_rational 0 1))) (Term.UOp UserOp._at__at_poly_zero) (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp._at__at_poly) (__eo_mk_apply (Term.Apply (Term.UOp UserOp._at__at_mon) Term.__eo_List_nil) _v0)) (Term.UOp UserOp._at__at_poly_zero))) (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_poly) (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_mon) (Term.Apply (Term.Apply Term.__eo_List_cons a) Term.__eo_List_nil)) (Term.Rational (native_mk_rational 1 1)))) (Term.UOp UserOp._at__at_poly_zero)))
def sumF : Nat → Term → Term
  | 0, _ => Term.Stuck
  | n+1, t => match t with
      | Term.Stuck  => Term.Stuck
      | (Term.Apply (Term.Apply (Term.UOp UserOp.plus) a1) a2) => (__eo_mk_apply (__eo_mk_apply Term.__eo_List_cons (getF n a1)) (sumF n a2))
      | a => (__eo_mk_apply (__eo_mk_apply Term.__eo_List_cons (getF n a)) Term.__eo_List_nil)
end

theorem getSum_eq : ∀ n,
    (∀ t, 2 * tsize t + 1 < n → getF n t = __get_arith_poly_norm t) ∧
    (∀ t, 2 * tsize t + 2 < n → sumF n t = __get_arith_poly_norm_summands t) := by
  intro n
  induction n with
  | zero => exact ⟨fun t h => by omega, fun t h => by omega⟩
  | succ k ih =>
    obtain ⟨ihg, ihs⟩ := ih
    constructor
    · intro t ht
      rw [getF.eq_def, __get_arith_poly_norm.eq_def]; dsimp only
      split <;> (try simp only [tsize] at ht) <;>
        simp (disch := omega) only [ihg, ihs, polySumS_eq, polyAddT_eq, polyMulS_eq, mulMonRunsS_eq]
    · intro t ht
      rw [sumF.eq_def, __get_arith_poly_norm_summands.eq_def]; dsimp only
      split <;> (try simp only [tsize] at ht) <;>
        simp (disch := omega) only [ihg, ihs]

def getT (t : Term) : Term := getF (2 * tsize t + 2) t
theorem getT_eq : getT = __get_arith_poly_norm := by
  funext t; exact (getSum_eq _).1 t (by omega)

/-! ## `process_scope`: the antecedent extraction, with fuel -/

mutual
def antecRecF : Nat → Term → Term → Term
  | 0, _, _ => Term.Stuck
  | n+1, a, b => match a, b with
    | Term.Stuck , _  => Term.Stuck
    | _ , Term.Stuck  => Term.Stuck
    | C, __eo_lv_C_2 => (__eo_ite (__eo_eq C __eo_lv_C_2) (Term.Boolean true) (antecL1F n C __eo_lv_C_2))
def antecL1F : Nat → Term → Term → Term
  | 0, _, _ => Term.Stuck
  | n+1, a, b => match a, b with
    | _ , Term.Stuck  => Term.Stuck
    | (Term.Apply (Term.Apply (Term.UOp UserOp.imp) F1) F2), C => (__eo_mk_apply (Term.Apply (Term.UOp UserOp.and) F1) (antecRecF n F2 C))
    | _, _ => Term.Stuck
end

theorem antec_eq : ∀ n,
    (∀ a b, 2 * tsize a + 2 < n → antecRecF n a b = __extract_antec_rec a b) ∧
    (∀ a b, 2 * tsize a + 1 < n → antecL1F n a b = __eo_l_1___extract_antec_rec a b) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ _ h => by omega, fun _ _ h => by omega⟩
  | succ k ih =>
    obtain ⟨ihr, ihl⟩ := ih
    constructor
    · intro a b h
      rw [antecRecF.eq_def, __extract_antec_rec.eq_def]; dsimp only
      split <;> (try simp only [tsize] at h) <;> simp (disch := omega) only [ihl]
    · intro a b h
      rw [antecL1F.eq_def, __eo_l_1___extract_antec_rec.eq_def]; dsimp only
      split <;> (try simp only [tsize] at h) <;> simp (disch := omega) only [ihr]

def antecRecT (a b : Term) : Term := antecRecF (2 * tsize a + 3) a b
theorem antecRecT_eq : antecRecT = __extract_antec_rec := by
  funext a b; exact (antec_eq _).1 a b (by omega)

def antecL1S : Term -> Term -> Term
  | Term.Stuck , _  => Term.Stuck
  | _ , Term.Stuck  => Term.Stuck
  | F, C => (antecRecT F C)
theorem antecL1S_eq : antecL1S = __eo_l_1___extract_antec := by
  funext a b; unfold antecL1S __eo_l_1___extract_antec; split <;> simp [antecRecT_eq]

def antecS : Term -> Term -> Term
  | Term.Stuck , _  => Term.Stuck
  | _ , Term.Stuck  => Term.Stuck
  | (Term.Apply (Term.Apply (Term.UOp UserOp.imp) F) C), __eo_lv_C_2 => (__eo_ite (__eo_eq C __eo_lv_C_2) F (antecL1S (Term.Apply (Term.Apply (Term.UOp UserOp.imp) F) C) __eo_lv_C_2))
  | __eo_dv_1, __eo_dv_2 => (antecL1S __eo_dv_1 __eo_dv_2)
theorem antecS_eq : antecS = __extract_antec := by
  funext a b; unfold antecS __extract_antec; split <;> simp [antecL1S_eq]

def runScopeS : Term -> Term -> Term
  | Term.Stuck , _  => Term.Stuck
  | _ , Term.Stuck  => Term.Stuck
  | F, (Term.Boolean false) => (__eo_mk_apply (Term.UOp UserOp.not) (antecS F (Term.Boolean false)))
  | F, C => (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.imp) (antecS F C)) C)
theorem runScopeS_eq : runScopeS = __run_process_scope := by
  funext a b; unfold runScopeS __run_process_scope; split <;> simp [antecS_eq]

def scopeS : Term -> Proof -> Term
  | Term.Stuck , _  => Term.Stuck
  | C, (Proof.pf F) => (runScopeS F C)
  | _, _ => Term.Stuck
theorem scopeS_eq : scopeS = __eo_prog_process_scope := by
  funext a b; unfold scopeS __eo_prog_process_scope; split <;> simp [runScopeS_eq]

/-! ## The rule, the dispatch and the checker loop -/

def progS : Term -> Term
  | (Term.Apply (Term.Apply (Term.UOp UserOp.eq) a) b) => (__eo_requires (getT a) (getT b) (Term.Apply (Term.Apply (Term.UOp UserOp.eq) a) b))
  | _ => Term.Stuck
theorem progS_eq : progS = __eo_prog_arith_poly_norm := by
  funext t; unfold progS __eo_prog_arith_poly_norm; split <;> simp [getT_eq]

/-- Logos's step dispatch, with `arith_poly_norm` sent to the copy. -/
def stepS (S : CState) (r : CRule) (args : CArgList) (premises : CIndexList) : Term :=
  match r, args, premises with
  | CRule.arith_poly_norm, (CArgList.cons a1 CArgList.nil), CIndexList.nil => progS a1
  | CRule.process_scope, (CArgList.cons a1 CArgList.nil), (CIndexList.cons n1 CIndexList.nil) => (scopeS a1 (Proof.pf (__eo_state_proven_nth S n1)))
  | r, args, premises => __eo_cmd_step_proven S r args premises
theorem stepS_eq : stepS = __eo_cmd_step_proven := by
  funext S r args premises
  unfold stepS; split
  · rw [progS_eq]; rfl
  · rw [scopeS_eq]; rfl
  · rfl

/-- `__eo_is_closed`, through the structural copy. -/
def closedK (t : Term) : Term := match t with | Term.Stuck => Term.Stuck | t => closedS t Term.__eo_List_nil

/-- `__eo_invoke_cmd`, with the step dispatch as a parameter and the closedness
check of `assume-push` replaced by the structural copy. -/
def invokeCmdP (sp : CState → CRule → CArgList → CIndexList → Term) : CState -> CCmd -> CState
  | CState.Stuck, c => CState.Stuck
  | S, (CCmd.assume_push proven) => (__eo_push_assume_check (__eo_and (__eo_is_bool_type proven) (closedK proven)) proven S)
  | S, (CCmd.check_proven proven) => (__eo_invoke_cmd_check_proven S proven)
  | S, (CCmd.step r args premises) => (__eo_push_proven (sp S r args premises) S)
  | S, (CCmd.step_pop r args premises) => (__eo_invoke_cmd_step_pop S S r args premises)
theorem invokeCmdP_eq : invokeCmdP __eo_cmd_step_proven = __eo_invoke_cmd := by
  funext S c; cases S <;> cases c <;> simp [invokeCmdP, __eo_invoke_cmd, closedK, is_closed_eq]

def invokeListP (ic : CState → CCmd → CState) (S : CState) : CCmdList -> CState
  | CCmdList.nil => S
  | (CCmdList.cons c cmds) => (invokeListP ic (ic S c) cmds)
theorem invokeListP_eq : invokeListP __eo_invoke_cmd = __eo_invoke_cmd_list := by
  funext S cs; induction cs generalizing S with
  | nil => rfl
  | cons c cs ih => simp only [invokeListP, __eo_invoke_cmd_list, ih]

/-- Logos's refutation check, in a form the kernel can evaluate on arithmetic proofs. -/
theorem check_eq (as : List Term) (cs : CCmdList) :
    logos_check_refutation as cs =
      __eo_state_is_refutation (invokeListP (invokeCmdP stepS)
        (as.foldl logos_invoke_input_assume logos_checker_init_state) cs) := by
  rw [stepS_eq, invokeCmdP_eq, invokeListP_eq]; rfl

end KR

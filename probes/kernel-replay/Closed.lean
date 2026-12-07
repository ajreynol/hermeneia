import HermeneiaKairos.Prover
open Eo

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

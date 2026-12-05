import HermeneiaCpc.Functions

/-!
# Reflection: a solver's refutation as a decision procedure for Lean goals

The examples of R2–R4 state each query's nodes or proof by hand. This file makes
any producer a **proof-by-reflection** decision procedure, in the manner of
`bv_decide`:

1. A goal's hypotheses are reified into `BForm`s, a syntax whose denotation
   (`BForm.denote`) is, by definition, the hypothesis itself.
2. The producer — Telos's solver, or cvc5 checked by Kairos — refutes *some*
   term `t`. One Boolean check, `checkCore`, decodes `t`'s SMT translation back
   to atoms of the goal (`decode`) and confirms every conjunct is one of the
   hypotheses.
3. `refute` proves, once, that a passing check and the producer's
   `eo_satisfiability t false` contradict the hypotheses, for **every**
   assignment of the atoms and of the function symbols. A producer-specific file
   adds only the producer's own soundness theorem.

What is trusted per goal is the check's evaluation (`native_decide`, as for the
producers themselves). The name tables are not trusted: a wrong one fails the
check, it does not prove anything.

**Function symbols** (`Functions.lean`): an integer function or predicate of up
to three integer arguments. On the solver side a function keeps the producer's
name; on the goal side function `f` is written under `nm f`, the name the
producer gives it, and the check confirms `lkF (nm f) = f` before relying on it.
-/

open Eo Smtm SmtEval

namespace Hermeneia.Cpc.Reflect

/-! ## The goal side -/

/-- Integer expressions of a goal; an atom is any other integer term. -/
inductive IExpr where
  | atom (i : Nat)
  | num (k : Int)
  | add (a b : IExpr)
  | sub (a b : IExpr)
  | mul (a b : IExpr)
  | neg (a : IExpr)
  | app1 (f : Nat) (a : IExpr)
  | app2 (f : Nat) (a b : IExpr)
  | app3 (f : Nat) (a b c : IExpr)
deriving DecidableEq, Repr, Inhabited

/-- Formulas of a goal; an atom is any other proposition. -/
inductive BForm where
  | atom (i : Nat)
  | tt
  | ff
  | not (f : BForm)
  | and (f g : BForm)
  | or (f g : BForm)
  | imp (f g : BForm)
  | iff (f g : BForm)
  | eq (a b : IExpr)
  | lt (a b : IExpr)
  | le (a b : IExpr)
  | gt (a b : IExpr)
  | ge (a b : IExpr)
  | papp1 (f : Nat) (a : IExpr)
  | papp2 (f : Nat) (a b : IExpr)
  | papp3 (f : Nat) (a b c : IExpr)
deriving DecidableEq, Repr, Inhabited

/-- An assignment of the goal's atoms: propositions, integers, integer
functions, predicates (functions take their arguments as a list). -/
structure Val where
  vp : Nat → Prop
  vz : Nat → Int
  vf : Nat → List Int → Int
  vq : Nat → List Int → Prop

def IExpr.denote (V : Val) : IExpr → Int
  | .atom i => V.vz i
  | .num k => k
  | .add a b => a.denote V + b.denote V
  | .sub a b => a.denote V - b.denote V
  | .mul a b => a.denote V * b.denote V
  | .neg a => - a.denote V
  | .app1 f a => V.vf f [a.denote V]
  | .app2 f a b => V.vf f [a.denote V, b.denote V]
  | .app3 f a b c => V.vf f [a.denote V, b.denote V, c.denote V]

def BForm.denote (V : Val) : BForm → Prop
  | .atom i => V.vp i
  | .tt => True
  | .ff => False
  | .not f => ¬ f.denote V
  | .and f g => f.denote V ∧ g.denote V
  | .or f g => f.denote V ∨ g.denote V
  | .imp f g => f.denote V → g.denote V
  | .iff f g => (f.denote V ↔ g.denote V)
  | .eq a b => a.denote V = b.denote V
  | .lt a b => a.denote V < b.denote V
  | .le a b => a.denote V ≤ b.denote V
  | .gt a b => a.denote V > b.denote V
  | .ge a b => a.denote V ≥ b.denote V
  | .papp1 f a => V.vq f [a.denote V]
  | .papp2 f a b => V.vq f [a.denote V, b.denote V]
  | .papp3 f a b c => V.vq f [a.denote V, b.denote V, c.denote V]

/-- The hypotheses, as one proposition: what a tactic proves by `⟨h₁, …, trivial⟩`. -/
def AllHold (V : Val) : List BForm → Prop
  | [] => True
  | f :: fs => f.denote V ∧ AllHold V fs

/-! ## The solver side: SMT terms with the constants replaced by atoms -/

/-- `nEvalF`'s fragment, with Boolean and integer constants as atom indices
and function constants under their own names. -/
inductive RT where
  | bool (b : Bool)
  | num (z : Int)
  | bvar (i : Nat)
  | ivar (i : Nat)
  | fn (s : native_String) (A B : SmtType)
  | apply (f x : RT)
  | not (x : RT)
  | and (x y : RT)
  | or (x y : RT)
  | imp (x y : RT)
  | xor (x y : RT)
  | eq (x y : RT)
  | ite (c x y : RT)
  | plus (x y : RT)
  | neg (x y : RT)
  | mult (x y : RT)
  | uneg (x : RT)
  | lt (x y : RT)
  | leq (x y : RT)
  | gt (x y : RT)
  | geq (x y : RT)
deriving DecidableEq, Repr, Inhabited

section
variable (vb : Nat → Bool) (vz : Nat → Int)
  (ρf : native_String → List Int → Int) (ρp : native_String → List Int → Bool)

/-- `nEvalF`, arm for arm. -/
def RT.eval : RT → Option FVal
  | .bool b => some (.bool b)
  | .num z => some (.int z)
  | .bvar i => some (.bool (vb i))
  | .ivar i => some (.int (vz i))
  | .fn s A B => some (.fn s [] A B)
  | .apply f x => match f.eval, x.eval with
    | some (.fn s args A B), some v => match argOf A v with
      | some z => resultOf ρf ρp s (args ++ [z]) B
      | none => none
    | _, _ => none
  | .not x => match x.eval with
    | some (.bool a) => some (.bool (!a))
    | _ => none
  | .and x y => match x.eval, y.eval with
    | some (.bool a), some (.bool b) => some (.bool (a && b))
    | _, _ => none
  | .or x y => match x.eval, y.eval with
    | some (.bool a), some (.bool b) => some (.bool (a || b))
    | _, _ => none
  | .imp x y => match x.eval, y.eval with
    | some (.bool a), some (.bool b) => some (.bool (!a || b))
    | _, _ => none
  | .xor x y => match x.eval, y.eval with
    | some (.bool a), some (.bool b) => some (.bool (!(decide (a = b))))
    | _, _ => none
  | .eq x y => match x.eval, y.eval with
    | some (.bool a), some (.bool b) => some (.bool (decide (a = b)))
    | some (.int a), some (.int b) => some (.bool (decide (a = b)))
    | _, _ => none
  | .ite c x y => match c.eval with
    | some (.bool true) => match x.eval with
      | some (.bool a) => some (.bool a)
      | some (.int a) => some (.int a)
      | _ => none
    | some (.bool false) => match y.eval with
      | some (.bool a) => some (.bool a)
      | some (.int a) => some (.int a)
      | _ => none
    | _ => none
  | .plus x y => match x.eval, y.eval with
    | some (.int a), some (.int b) => some (.int (a + b))
    | _, _ => none
  | .neg x y => match x.eval, y.eval with
    | some (.int a), some (.int b) => some (.int (a - b))
    | _, _ => none
  | .mult x y => match x.eval, y.eval with
    | some (.int a), some (.int b) => some (.int (a * b))
    | _, _ => none
  | .uneg x => match x.eval with
    | some (.int a) => some (.int (-a))
    | _ => none
  | .lt x y => match x.eval, y.eval with
    | some (.int a), some (.int b) => some (.bool (decide (a < b)))
    | _, _ => none
  | .leq x y => match x.eval, y.eval with
    | some (.int a), some (.int b) => some (.bool (decide (a ≤ b)))
    | _, _ => none
  | .gt x y => match x.eval, y.eval with
    | some (.int a), some (.int b) => some (.bool (decide (b < a)))
    | _, _ => none
  | .geq x y => match x.eval, y.eval with
    | some (.int a), some (.int b) => some (.bool (decide (b ≤ a)))
    | _, _ => none

end

/-- An SMT term of the fragment, with each Boolean and integer constant's name
replaced by `lk name`. -/
def decode (lk : native_String → Nat) : SmtTerm → Option RT
  | .Boolean b => some (.bool b)
  | .Numeral z => some (.num z)
  | .UConst s .Bool => some (.bvar (lk s))
  | .UConst s .Int => some (.ivar (lk s))
  | .UConst s (.FunType A B) => some (.fn s A B)
  | .Apply f x => (decode lk f).bind fun a => (decode lk x).map (.apply a)
  | .not x => (decode lk x).map .not
  | .and x y => (decode lk x).bind fun a => (decode lk y).map (.and a)
  | .or x y => (decode lk x).bind fun a => (decode lk y).map (.or a)
  | .imp x y => (decode lk x).bind fun a => (decode lk y).map (.imp a)
  | .xor x y => (decode lk x).bind fun a => (decode lk y).map (.xor a)
  | .eq x y => (decode lk x).bind fun a => (decode lk y).map (.eq a)
  | .ite c x y => (decode lk c).bind fun a => (decode lk x).bind fun b => (decode lk y).map (.ite a b)
  | .plus x y => (decode lk x).bind fun a => (decode lk y).map (.plus a)
  | .neg x y => (decode lk x).bind fun a => (decode lk y).map (.neg a)
  | .mult x y => (decode lk x).bind fun a => (decode lk y).map (.mult a)
  | .uneg x => (decode lk x).map .uneg
  | .lt x y => (decode lk x).bind fun a => (decode lk y).map (.lt a)
  | .leq x y => (decode lk x).bind fun a => (decode lk y).map (.leq a)
  | .gt x y => (decode lk x).bind fun a => (decode lk y).map (.gt a)
  | .geq x y => (decode lk x).bind fun a => (decode lk y).map (.geq a)
  | _ => none

theorem decode_sound (lk : native_String → Nat) (vb : Nat → Bool) (vz : Nat → Int)
    (ρf : native_String → List Int → Int) (ρp : native_String → List Int → Bool) (t : SmtTerm) :
    ∀ r, decode lk t = some r →
      nEvalF (fun s => vb (lk s)) (fun s => vz (lk s)) ρf ρp t = r.eval vb vz ρf ρp := by
  fun_induction decode lk t <;> intro r h <;>
    simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq] at h
  all_goals first
    | (subst h; simp [nEvalF, RT.eval])
    | (obtain ⟨a, ha, rfl⟩ := h; rename_i ihx; simp only [nEvalF, RT.eval]; rw [ihx a ha]; rfl)
    | (obtain ⟨a, ha, b, hb, rfl⟩ := h; rename_i ihx ihy; simp only [nEvalF, RT.eval]
       rw [ihx a ha, ihy b hb]; rfl)
    | (obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h; rename_i ihx ihy ihz; simp only [nEvalF, RT.eval]
       rw [ihx a ha, ihy b hb, ihz c hc]; rfl)

/-! ## Conjuncts

Both producers write `and`, `or`, `+` and `*` as nil-terminated lists
(`a ∧ b` is `(and a (and b true))`, `a + b` is `(+ a (+ b 0))`), and the goal
side (`toRT`) writes them the same way, so the comparison is syntactic. At the
top, conjunctions are flattened and `true` dropped: the producer's term need
only consist of conjuncts of the hypotheses, in any order. -/

def RT.conjs : RT → List RT
  | .and x y => x.conjs ++ y.conjs
  | .bool true => []
  | r => [r]

section
variable (vb : Nat → Bool) (vz : Nat → Int)
  (ρf : native_String → List Int → Int) (ρp : native_String → List Int → Bool)

theorem RT.eval_of_conjs (r : RT)
    (h : ∀ c ∈ r.conjs, c.eval vb vz ρf ρp = some (.bool true)) :
    r.eval vb vz ρf ρp = some (.bool true) := by
  induction r with
  | and x y ihx ihy =>
    simp only [RT.conjs, List.mem_append] at h
    simp only [RT.eval, ihx (fun c hc => h c (.inl hc)), ihy (fun c hc => h c (.inr hc))]; rfl
  | bool b => cases b <;> simp_all [RT.conjs, RT.eval]
  | _ => exact h _ (by simp [RT.conjs])

theorem RT.conjs_of_eval (r : RT) (h : r.eval vb vz ρf ρp = some (.bool true)) :
    ∀ c ∈ r.conjs, c.eval vb vz ρf ρp = some (.bool true) := by
  induction r with
  | and x y ihx ihy =>
    simp only [RT.eval] at h
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq, FVal.bool.injEq, Bool.and_eq_true] at h
      obtain ⟨rfl, rfl⟩ := h
      intro c hc
      simp only [RT.conjs, List.mem_append] at hc
      exact hc.elim (ihx ha c) (ihy hb c)
    · simp at h
  | bool b => cases b <;> simp_all [RT.conjs, RT.eval]
  | _ => intro c hc; simp only [RT.conjs, List.mem_singleton] at hc; subst hc; exact h

end

/-! ## The goal, in the producers' encoding -/

section
variable (nm : Nat → native_String)

/-- The SMT type of a function of `n` integer arguments with range `B`. -/
def funTy : Nat → SmtType → SmtType
  | 0, B => B
  | n + 1, B => .FunType .Int (funTy n B)

def IExpr.toRT : IExpr → RT
  | .atom i => .ivar i
  | .num k => .num k
  | .add a b => .plus (a.toRT) (.plus (b.toRT) (.num 0))
  | .sub a b => .neg (a.toRT) (b.toRT)
  | .mul a b => .mult (a.toRT) (.mult (b.toRT) (.num 1))
  | .neg a => .uneg (a.toRT)
  | .app1 f a => .apply (.fn (nm f) .Int .Int) a.toRT
  | .app2 f a b => .apply (.apply (.fn (nm f) .Int (funTy 1 .Int)) a.toRT) b.toRT
  | .app3 f a b c =>
    .apply (.apply (.apply (.fn (nm f) .Int (funTy 2 .Int)) a.toRT) b.toRT) c.toRT

def BForm.toRT : BForm → RT
  | .atom i => .bvar i
  | .tt => .bool true
  | .ff => .bool false
  | .not f => .not (f.toRT)
  | .and f g => .and (f.toRT) (.and (g.toRT) (.bool true))
  | .or f g => .or (f.toRT) (.or (g.toRT) (.bool false))
  | .imp f g => .imp (f.toRT) (g.toRT)
  | .iff f g => .eq (f.toRT) (g.toRT)
  | .eq a b => .eq (a.toRT nm) (b.toRT nm)
  | .lt a b => .lt (a.toRT nm) (b.toRT nm)
  | .le a b => .leq (a.toRT nm) (b.toRT nm)
  | .gt a b => .gt (a.toRT nm) (b.toRT nm)
  | .ge a b => .geq (a.toRT nm) (b.toRT nm)
  | .papp1 f a => .apply (.fn (nm f) .Int .Bool) (a.toRT nm)
  | .papp2 f a b => .apply (.apply (.fn (nm f) .Int (funTy 1 .Bool)) (a.toRT nm)) (b.toRT nm)
  | .papp3 f a b c =>
    .apply (.apply (.apply (.fn (nm f) .Int (funTy 2 .Bool)) (a.toRT nm)) (b.toRT nm)) (c.toRT nm)

variable (lkF : native_String → Nat)

/-- Every function symbol's name reads back to it. -/
def IExpr.funsOk : IExpr → Bool
  | .atom _ | .num _ => true
  | .add a b | .sub a b | .mul a b => a.funsOk && b.funsOk
  | .neg a => a.funsOk
  | .app1 f a => lkF (nm f) == f && a.funsOk
  | .app2 f a b => lkF (nm f) == f && a.funsOk && b.funsOk
  | .app3 f a b c => lkF (nm f) == f && a.funsOk && b.funsOk && c.funsOk

def BForm.funsOk : BForm → Bool
  | .atom _ | .tt | .ff => true
  | .not f => f.funsOk
  | .and f g | .or f g | .imp f g | .iff f g => f.funsOk && g.funsOk
  | .eq a b | .lt a b | .le a b | .gt a b | .ge a b => a.funsOk nm lkF && b.funsOk nm lkF
  | .papp1 f a => lkF (nm f) == f && a.funsOk nm lkF
  | .papp2 f a b => lkF (nm f) == f && a.funsOk nm lkF && b.funsOk nm lkF
  | .papp3 f a b c => lkF (nm f) == f && a.funsOk nm lkF && b.funsOk nm lkF && c.funsOk nm lkF

end

section
variable (nm : Nat → native_String) (lkF : native_String → Nat) (V : Val) (vb : Nat → Bool)

theorem IExpr.toRT_eval (ρp : native_String → List Int → Bool) (e : IExpr)
    (hok : e.funsOk nm lkF = true) :
    (e.toRT nm).eval vb V.vz (fun s => V.vf (lkF s)) ρp = some (.int (e.denote V)) := by
  induction e <;> simp_all [IExpr.toRT, IExpr.funsOk, RT.eval, IExpr.denote, argOf, resultOf, funTy]

theorem BForm.toRT_eval (hvb : ∀ i, vb i = true ↔ V.vp i)
    (ρp : native_String → List Int → Bool) (hρp : ∀ f l, ρp (nm f) l = true ↔ V.vq (lkF (nm f)) l)
    (f : BForm) (hok : f.funsOk nm lkF = true) :
    ∃ b, (f.toRT nm).eval vb V.vz (fun s => V.vf (lkF s)) ρp = some (.bool b) ∧
      (b = true ↔ f.denote V) := by
  induction f with
  | atom i => exact ⟨vb i, rfl, hvb i⟩
  | tt => exact ⟨true, rfl, by simp [BForm.denote]⟩
  | ff => exact ⟨false, rfl, by simp [BForm.denote]⟩
  | not f ih =>
    simp only [BForm.funsOk] at hok
    obtain ⟨b, hb, hi⟩ := ih hok
    exact ⟨!b, by simp [BForm.toRT, RT.eval, hb], by cases b <;> simp_all [BForm.denote]⟩
  | and f g ihf ihg =>
    simp only [BForm.funsOk, Bool.and_eq_true] at hok
    obtain ⟨b, hb, hi⟩ := ihf hok.1; obtain ⟨c, hc, hj⟩ := ihg hok.2
    exact ⟨b && c, by simp [BForm.toRT, RT.eval, hb, hc], by simp [BForm.denote, ← hi, ← hj]⟩
  | or f g ihf ihg =>
    simp only [BForm.funsOk, Bool.and_eq_true] at hok
    obtain ⟨b, hb, hi⟩ := ihf hok.1; obtain ⟨c, hc, hj⟩ := ihg hok.2
    exact ⟨b || c, by simp [BForm.toRT, RT.eval, hb, hc], by simp [BForm.denote, ← hi, ← hj]⟩
  | imp f g ihf ihg =>
    simp only [BForm.funsOk, Bool.and_eq_true] at hok
    obtain ⟨b, hb, hi⟩ := ihf hok.1; obtain ⟨c, hc, hj⟩ := ihg hok.2
    exact ⟨!b || c, by simp [BForm.toRT, RT.eval, hb, hc],
      by cases b <;> cases c <;> simp_all [BForm.denote]⟩
  | iff f g ihf ihg =>
    simp only [BForm.funsOk, Bool.and_eq_true] at hok
    obtain ⟨b, hb, hi⟩ := ihf hok.1; obtain ⟨c, hc, hj⟩ := ihg hok.2
    exact ⟨decide (b = c), by simp [BForm.toRT, RT.eval, hb, hc],
      by cases b <;> cases c <;> simp_all [BForm.denote]⟩
  | eq a b =>
    simp only [BForm.funsOk, Bool.and_eq_true] at hok
    exact ⟨decide (a.denote V = b.denote V),
      by simp [BForm.toRT, RT.eval, IExpr.toRT_eval nm lkF V vb ρp _ hok.1,
        IExpr.toRT_eval nm lkF V vb ρp _ hok.2], by simp [BForm.denote]⟩
  | lt a b =>
    simp only [BForm.funsOk, Bool.and_eq_true] at hok
    exact ⟨decide (a.denote V < b.denote V),
      by simp [BForm.toRT, RT.eval, IExpr.toRT_eval nm lkF V vb ρp _ hok.1,
        IExpr.toRT_eval nm lkF V vb ρp _ hok.2], by simp [BForm.denote]⟩
  | le a b =>
    simp only [BForm.funsOk, Bool.and_eq_true] at hok
    exact ⟨decide (a.denote V ≤ b.denote V),
      by simp [BForm.toRT, RT.eval, IExpr.toRT_eval nm lkF V vb ρp _ hok.1,
        IExpr.toRT_eval nm lkF V vb ρp _ hok.2], by simp [BForm.denote]⟩
  | gt a b =>
    simp only [BForm.funsOk, Bool.and_eq_true] at hok
    exact ⟨decide (b.denote V < a.denote V),
      by simp [BForm.toRT, RT.eval, IExpr.toRT_eval nm lkF V vb ρp _ hok.1,
        IExpr.toRT_eval nm lkF V vb ρp _ hok.2], by simp [BForm.denote]⟩
  | ge a b =>
    simp only [BForm.funsOk, Bool.and_eq_true] at hok
    exact ⟨decide (b.denote V ≤ a.denote V),
      by simp [BForm.toRT, RT.eval, IExpr.toRT_eval nm lkF V vb ρp _ hok.1,
        IExpr.toRT_eval nm lkF V vb ρp _ hok.2], by simp [BForm.denote]⟩
  | papp1 f a =>
    simp only [BForm.funsOk, Bool.and_eq_true, beq_iff_eq] at hok
    refine ⟨ρp (nm f) [a.denote V], ?_, ?_⟩
    · simp [BForm.toRT, RT.eval, IExpr.toRT_eval nm lkF V vb ρp _ hok.2, argOf, resultOf]
    · rw [hρp, hok.1]; rfl
  | papp2 f a b =>
    simp only [BForm.funsOk, Bool.and_eq_true, beq_iff_eq] at hok
    refine ⟨ρp (nm f) [a.denote V, b.denote V], ?_, ?_⟩
    · simp [BForm.toRT, RT.eval, IExpr.toRT_eval nm lkF V vb ρp _ hok.1.2,
        IExpr.toRT_eval nm lkF V vb ρp _ hok.2, argOf, resultOf, funTy]
    · rw [hρp, hok.1.1]; rfl
  | papp3 f a b c =>
    simp only [BForm.funsOk, Bool.and_eq_true, beq_iff_eq] at hok
    refine ⟨ρp (nm f) [a.denote V, b.denote V, c.denote V], ?_, ?_⟩
    · simp [BForm.toRT, RT.eval, IExpr.toRT_eval nm lkF V vb ρp _ hok.1.1.2,
        IExpr.toRT_eval nm lkF V vb ρp _ hok.1.2, IExpr.toRT_eval nm lkF V vb ρp _ hok.2,
        argOf, resultOf, funTy]
    · rw [hρp, hok.1.1.1]; rfl

end

theorem AllHold.mem {V : Val} :
    ∀ {hyps : List BForm}, AllHold V hyps → ∀ f ∈ hyps, f.denote V
  | [], _, _, h => by simp at h
  | _ :: _, ⟨h1, h2⟩, _, h => by
    simp only [List.mem_cons] at h
    exact h.elim (fun e => e ▸ h1) (AllHold.mem h2 _)

/-! ## The check, and its soundness, once -/

/-- The function symbols' names read back; then decode the term the producer
refuted, and confirm each of its conjuncts is a conjunct of a hypothesis. -/
def checkCore (lk lkF : native_String → Nat) (nm : Nat → native_String)
    (t : SmtTerm) (hyps : List BForm) : Bool :=
  hyps.all (fun f => f.funsOk nm lkF) &&
  match decode lk t with
  | some r =>
    let hs := hyps.flatMap fun f => (f.toRT nm).conjs
    r.conjs.all fun c => hs.contains c
  | none => false

/-- **A producer's refutation contradicts the hypotheses, for every assignment
of their atoms and function symbols.** The name tables `lk`, `lkF`, `nm` are
arbitrary: the check, not the tables, is what is relied on. -/
theorem refute {t : Term} (hsat : eo_satisfiability t false) (lk lkF : native_String → Nat)
    (nm : Nat → native_String) (hyps : List BForm)
    (hc : checkCore lk lkF nm (__eo_to_smt t) hyps = true)
    (V : Val) (hh : AllHold V hyps) : False := by
  classical
  let vb : Nat → Bool := fun i => decide (V.vp i)
  have hvb : ∀ i, vb i = true ↔ V.vp i := by simp [vb]
  let ρf : native_String → List Int → Int := fun s => V.vf (lkF s)
  let ρp : native_String → List Int → Bool := fun s l => decide (V.vq (lkF s) l)
  have hρp : ∀ f l, ρp (nm f) l = true ↔ V.vq (lkF (nm f)) l := by simp [ρp]
  unfold checkCore at hc
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨hok, hc⟩ := hc
  split at hc
  · rename_i r hr
    simp only [List.all_eq_true, List.contains_iff_mem, List.mem_flatMap] at hc
    have hrt : r.eval vb V.vz ρf ρp = some (.bool true) := by
      apply RT.eval_of_conjs
      intro c hcr
      obtain ⟨f, hf, hcf⟩ := hc c hcr
      obtain ⟨b, hb, hi⟩ := BForm.toRT_eval nm lkF V vb hvb ρp hρp f (hok f hf)
      have : b = true := hi.mpr (AllHold.mem hh f hf)
      subst this
      exact RT.conjs_of_eval vb V.vz ρf ρp _ hb c hcf
    have := transferF hsat (fun s => vb (lk s)) (fun s => V.vz (lk s)) ρf ρp (b := true)
      (by rw [decode_sound lk vb V.vz ρf ρp _ r hr, hrt])
    exact Bool.noConfusion this
  · simp at hc

end Hermeneia.Cpc.Reflect

#print axioms Hermeneia.Cpc.Reflect.decode_sound
#print axioms Hermeneia.Cpc.Reflect.refute

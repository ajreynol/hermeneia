import HermeneiaCpc.Fragment

/-!
# Reflection: a solver's refutation as a decision procedure for Lean goals

The examples of R2–R4 state each query's nodes or proof by hand. This file makes
any producer a **proof-by-reflection** decision procedure, in the manner of
`bv_decide`:

1. A goal's hypotheses are reified into `BForm`s, a syntax whose denotation
   (`BForm.denote`) is, by definition, the hypothesis itself.
2. The producer — Telos's solver, or cvc5 checked by Kairos — refutes *some*
   term `t`. One Boolean check, `checkCore`, decodes `t`'s SMT translation back
   to atoms of the goal (`decode`), normalises it, and confirms every conjunct
   is one of the hypotheses.
3. `refute` proves, once, that a passing check and the producer's
   `eo_satisfiability t false` contradict the hypotheses, for **every**
   assignment of the atoms. A producer-specific file adds only the producer's
   own soundness theorem.

What is trusted per goal is the check's evaluation (`native_decide`, as for the
producers themselves). The decoder's name table is not trusted: a wrong one
fails the check, it does not prove anything.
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
deriving DecidableEq, Repr, Inhabited

def IExpr.denote (vz : Nat → Int) : IExpr → Int
  | .atom i => vz i
  | .num k => k
  | .add a b => a.denote vz + b.denote vz
  | .sub a b => a.denote vz - b.denote vz
  | .mul a b => a.denote vz * b.denote vz
  | .neg a => - a.denote vz

def BForm.denote (vp : Nat → Prop) (vz : Nat → Int) : BForm → Prop
  | .atom i => vp i
  | .tt => True
  | .ff => False
  | .not f => ¬ f.denote vp vz
  | .and f g => f.denote vp vz ∧ g.denote vp vz
  | .or f g => f.denote vp vz ∨ g.denote vp vz
  | .imp f g => f.denote vp vz → g.denote vp vz
  | .iff f g => (f.denote vp vz ↔ g.denote vp vz)
  | .eq a b => a.denote vz = b.denote vz
  | .lt a b => a.denote vz < b.denote vz
  | .le a b => a.denote vz ≤ b.denote vz
  | .gt a b => a.denote vz > b.denote vz
  | .ge a b => a.denote vz ≥ b.denote vz

/-- The hypotheses, as one proposition: what a tactic proves by `⟨h₁, …, trivial⟩`. -/
def AllHold (vp : Nat → Prop) (vz : Nat → Int) : List BForm → Prop
  | [] => True
  | f :: fs => f.denote vp vz ∧ AllHold vp vz fs

/-! ## The solver side: SMT terms with the names replaced by atoms -/

/-- `nEval`'s fragment, with constants as atom indices. -/
inductive RT where
  | bool (b : Bool)
  | num (z : Int)
  | bvar (i : Nat)
  | ivar (i : Nat)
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

/-- `nEval`, arm for arm. -/
def RT.eval (vb : Nat → Bool) (vz : Nat → Int) : RT → Option NVal
  | .bool b => some (.bool b)
  | .num z => some (.int z)
  | .bvar i => some (.bool (vb i))
  | .ivar i => some (.int (vz i))
  | .not x => match x.eval vb vz with
    | some (.bool a) => some (.bool (!a))
    | _ => none
  | .and x y => match x.eval vb vz, y.eval vb vz with
    | some (.bool a), some (.bool b) => some (.bool (a && b))
    | _, _ => none
  | .or x y => match x.eval vb vz, y.eval vb vz with
    | some (.bool a), some (.bool b) => some (.bool (a || b))
    | _, _ => none
  | .imp x y => match x.eval vb vz, y.eval vb vz with
    | some (.bool a), some (.bool b) => some (.bool (!a || b))
    | _, _ => none
  | .xor x y => match x.eval vb vz, y.eval vb vz with
    | some (.bool a), some (.bool b) => some (.bool (!(decide (a = b))))
    | _, _ => none
  | .eq x y => match x.eval vb vz, y.eval vb vz with
    | some (.bool a), some (.bool b) => some (.bool (decide (a = b)))
    | some (.int a), some (.int b) => some (.bool (decide (a = b)))
    | _, _ => none
  | .ite c x y => match c.eval vb vz with
    | some (.bool true) => x.eval vb vz
    | some (.bool false) => y.eval vb vz
    | _ => none
  | .plus x y => match x.eval vb vz, y.eval vb vz with
    | some (.int a), some (.int b) => some (.int (a + b))
    | _, _ => none
  | .neg x y => match x.eval vb vz, y.eval vb vz with
    | some (.int a), some (.int b) => some (.int (a - b))
    | _, _ => none
  | .mult x y => match x.eval vb vz, y.eval vb vz with
    | some (.int a), some (.int b) => some (.int (a * b))
    | _, _ => none
  | .uneg x => match x.eval vb vz with
    | some (.int a) => some (.int (-a))
    | _ => none
  | .lt x y => match x.eval vb vz, y.eval vb vz with
    | some (.int a), some (.int b) => some (.bool (decide (a < b)))
    | _, _ => none
  | .leq x y => match x.eval vb vz, y.eval vb vz with
    | some (.int a), some (.int b) => some (.bool (decide (a ≤ b)))
    | _, _ => none
  | .gt x y => match x.eval vb vz, y.eval vb vz with
    | some (.int a), some (.int b) => some (.bool (decide (b < a)))
    | _, _ => none
  | .geq x y => match x.eval vb vz, y.eval vb vz with
    | some (.int a), some (.int b) => some (.bool (decide (b ≤ a)))
    | _, _ => none

/-- An SMT term of the fragment, with each constant's name replaced by
`lk name`. -/
def decode (lk : native_String → Nat) : SmtTerm → Option RT
  | .Boolean b => some (.bool b)
  | .Numeral z => some (.num z)
  | .UConst s .Bool => some (.bvar (lk s))
  | .UConst s .Int => some (.ivar (lk s))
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

theorem decode_sound (lk : native_String → Nat) (vb : Nat → Bool) (vz : Nat → Int) (t : SmtTerm) :
    ∀ r, decode lk t = some r →
      nEval (fun s => vb (lk s)) (fun s => vz (lk s)) t = r.eval vb vz := by
  fun_induction decode lk t <;> intro r h <;>
    simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq] at h
  all_goals first
    | (subst h; simp [nEval, RT.eval])
    | (obtain ⟨a, ha, rfl⟩ := h; rename_i ihx; simp only [nEval, RT.eval]; rw [ihx a ha]; rfl)
    | (obtain ⟨a, ha, b, hb, rfl⟩ := h; rename_i ihx ihy; simp only [nEval, RT.eval]
       rw [ihx a ha, ihy b hb]; rfl)
    | (obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h; rename_i ihx ihy ihz; simp only [nEval, RT.eval]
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

theorem RT.eval_of_conjs (vb : Nat → Bool) (vz : Nat → Int) (r : RT)
    (h : ∀ c ∈ r.conjs, c.eval vb vz = some (.bool true)) : r.eval vb vz = some (.bool true) := by
  induction r with
  | and x y ihx ihy =>
    simp only [RT.conjs, List.mem_append] at h
    simp only [RT.eval, ihx (fun c hc => h c (.inl hc)), ihy (fun c hc => h c (.inr hc))]; rfl
  | bool b => cases b <;> simp_all [RT.conjs, RT.eval]
  | _ => exact h _ (by simp [RT.conjs])

theorem RT.conjs_of_eval (vb : Nat → Bool) (vz : Nat → Int) (r : RT)
    (h : r.eval vb vz = some (.bool true)) : ∀ c ∈ r.conjs, c.eval vb vz = some (.bool true) := by
  induction r with
  | and x y ihx ihy =>
    simp only [RT.eval] at h
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq, NVal.bool.injEq, Bool.and_eq_true] at h
      obtain ⟨rfl, rfl⟩ := h
      intro c hc
      simp only [RT.conjs, List.mem_append] at hc
      exact hc.elim (ihx ha c) (ihy hb c)
    · simp at h
  | bool b => cases b <;> simp_all [RT.conjs, RT.eval]
  | _ => intro c hc; simp only [RT.conjs, List.mem_singleton] at hc; subst hc; exact h

/-! ## The goal, in the producers' encoding -/

def IExpr.toRT : IExpr → RT
  | .atom i => .ivar i
  | .num k => .num k
  | .add a b => .plus a.toRT (.plus b.toRT (.num 0))
  | .sub a b => .neg a.toRT b.toRT
  | .mul a b => .mult a.toRT (.mult b.toRT (.num 1))
  | .neg a => .uneg a.toRT

def BForm.toRT : BForm → RT
  | .atom i => .bvar i
  | .tt => .bool true
  | .ff => .bool false
  | .not f => .not f.toRT
  | .and f g => .and f.toRT (.and g.toRT (.bool true))
  | .or f g => .or f.toRT (.or g.toRT (.bool false))
  | .imp f g => .imp f.toRT g.toRT
  | .iff f g => .eq f.toRT g.toRT
  | .eq a b => .eq a.toRT b.toRT
  | .lt a b => .lt a.toRT b.toRT
  | .le a b => .leq a.toRT b.toRT
  | .gt a b => .gt a.toRT b.toRT
  | .ge a b => .geq a.toRT b.toRT

theorem IExpr.toRT_eval (vb : Nat → Bool) (vz : Nat → Int) (e : IExpr) :
    e.toRT.eval vb vz = some (.int (e.denote vz)) := by
  induction e <;> simp_all [IExpr.toRT, RT.eval, IExpr.denote]

theorem BForm.toRT_eval (vp : Nat → Prop) (vb : Nat → Bool) (hvb : ∀ i, vb i = true ↔ vp i)
    (vz : Nat → Int) (f : BForm) :
    ∃ b, f.toRT.eval vb vz = some (.bool b) ∧ (b = true ↔ f.denote vp vz) := by
  induction f with
  | atom i => exact ⟨vb i, rfl, hvb i⟩
  | tt => exact ⟨true, rfl, by simp [BForm.denote]⟩
  | ff => exact ⟨false, rfl, by simp [BForm.denote]⟩
  | not f ih =>
    obtain ⟨b, hb, hi⟩ := ih
    exact ⟨!b, by simp [BForm.toRT, RT.eval, hb], by cases b <;> simp_all [BForm.denote]⟩
  | and f g ihf ihg =>
    obtain ⟨b, hb, hi⟩ := ihf; obtain ⟨c, hc, hj⟩ := ihg
    exact ⟨b && c, by simp [BForm.toRT, RT.eval, hb, hc], by simp [BForm.denote, ← hi, ← hj]⟩
  | or f g ihf ihg =>
    obtain ⟨b, hb, hi⟩ := ihf; obtain ⟨c, hc, hj⟩ := ihg
    exact ⟨b || c, by simp [BForm.toRT, RT.eval, hb, hc], by simp [BForm.denote, ← hi, ← hj]⟩
  | imp f g ihf ihg =>
    obtain ⟨b, hb, hi⟩ := ihf; obtain ⟨c, hc, hj⟩ := ihg
    exact ⟨!b || c, by simp [BForm.toRT, RT.eval, hb, hc],
      by cases b <;> cases c <;> simp_all [BForm.denote]⟩
  | iff f g ihf ihg =>
    obtain ⟨b, hb, hi⟩ := ihf; obtain ⟨c, hc, hj⟩ := ihg
    exact ⟨decide (b = c), by simp [BForm.toRT, RT.eval, hb, hc],
      by cases b <;> cases c <;> simp_all [BForm.denote]⟩
  | eq a b => exact ⟨decide (a.denote vz = b.denote vz), by simp [BForm.toRT, RT.eval, IExpr.toRT_eval], by simp [BForm.denote]⟩
  | lt a b => exact ⟨decide (a.denote vz < b.denote vz), by simp [BForm.toRT, RT.eval, IExpr.toRT_eval], by simp [BForm.denote]⟩
  | le a b => exact ⟨decide (a.denote vz ≤ b.denote vz), by simp [BForm.toRT, RT.eval, IExpr.toRT_eval], by simp [BForm.denote]⟩
  | gt a b => exact ⟨decide (b.denote vz < a.denote vz), by simp [BForm.toRT, RT.eval, IExpr.toRT_eval], by simp [BForm.denote]⟩
  | ge a b => exact ⟨decide (b.denote vz ≤ a.denote vz), by simp [BForm.toRT, RT.eval, IExpr.toRT_eval], by simp [BForm.denote]⟩

theorem AllHold.mem {vp : Nat → Prop} {vz : Nat → Int} :
    ∀ {hyps : List BForm}, AllHold vp vz hyps → ∀ f ∈ hyps, f.denote vp vz
  | [], _, _, h => by simp at h
  | _ :: _, ⟨h1, h2⟩, _, h => by
    simp only [List.mem_cons] at h
    exact h.elim (fun e => e ▸ h1) (AllHold.mem h2 _)

/-! ## The check, and its soundness, once -/

/-- Decode the term the producer refuted, and confirm each of its conjuncts is
a conjunct of a hypothesis. -/
def checkCore (lk : native_String → Nat) (t : SmtTerm) (hyps : List BForm) : Bool :=
  match decode lk t with
  | some r =>
    let hs := hyps.flatMap fun f => f.toRT.conjs
    r.conjs.all fun c => hs.contains c
  | none => false

/-- **A producer's refutation contradicts the hypotheses, for every assignment
of their atoms.** `lk` is arbitrary: the check, not the name table, is what is
relied on. -/
theorem refute {t : Term} (hsat : eo_satisfiability t false) (lk : native_String → Nat)
    (hyps : List BForm) (hc : checkCore lk (__eo_to_smt t) hyps = true)
    (vp : Nat → Prop) (vz : Nat → Int) (hh : AllHold vp vz hyps) : False := by
  classical
  let vb : Nat → Bool := fun i => decide (vp i)
  have hvb : ∀ i, vb i = true ↔ vp i := by simp [vb]
  unfold checkCore at hc
  split at hc
  · rename_i r hr
    simp only [List.all_eq_true, List.contains_iff_mem, List.mem_flatMap] at hc
    have hrt : r.eval vb vz = some (.bool true) := by
      apply RT.eval_of_conjs
      intro c hcr
      obtain ⟨f, hf, hcf⟩ := hc c hcr
      obtain ⟨b, hb, hi⟩ := BForm.toRT_eval vp vb hvb vz f
      have : b = true := hi.mpr (AllHold.mem hh f hf)
      subst this
      exact RT.conjs_of_eval vb vz _ hb c hcf
    have := transfer hsat (fun s => vb (lk s)) (fun s => vz (lk s)) (b := true)
      (by rw [decode_sound lk vb vz _ r hr, hrt])
    exact Bool.noConfusion this
  · simp at hc

end Hermeneia.Cpc.Reflect

#print axioms Hermeneia.Cpc.Reflect.decode_sound
#print axioms Hermeneia.Cpc.Reflect.refute

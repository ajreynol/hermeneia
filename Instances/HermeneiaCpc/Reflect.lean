import HermeneiaCpc.Fragment
import Mathlib.Tactic.DeriveCountable

/-!
# Reflection: a solver's refutation as a decision procedure for Lean goals

The examples of R2–R4 state each query's nodes or proof by hand. This file makes
any producer a **proof-by-reflection** decision procedure, in the manner of
`bv_decide`:

1. A goal's hypotheses are reified into `BForm`s (`Tm .prop`), a syntax whose
   denotation (`Tm.denote`) is, by definition, the hypothesis itself.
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

**Sorts.** Goal terms are indexed by a goal sort `GS`: `prop`, or a numeric
sort `NS`. Arithmetic is written once over `NS`, so a numeric sort is one
constructor and one case per operation.

**Function symbols** of any arity, with arguments and result of any goal sort.
On the solver side a function keeps the producer's name; on the goal side
function `f` is written under `nm f`, the name the producer gives it, and the
check confirms `lkF (nm f) = f` before relying on it.
-/

open Eo Smtm SmtEval

namespace Hermeneia.Cpc.Reflect


/-! ## The goal side -/

/-- The numeric sorts of a goal's terms. -/
inductive NS where
  | int
  | real
deriving DecidableEq, Repr, Inhabited, Countable

abbrev NS.carrier : NS → Type
  | .int => Int
  | .real => ℝ

def NS.srt : NS → Srt
  | .int => .int
  | .real => .real

def NS.ofInt : (n : NS) → Int → n.carrier
  | .int, k => k
  | .real, k => (k : ℝ)
def NS.add : (n : NS) → n.carrier → n.carrier → n.carrier
  | .int, x, y => x + y
  | .real, x, y => x + y
def NS.sub : (n : NS) → n.carrier → n.carrier → n.carrier
  | .int, x, y => x - y
  | .real, x, y => x - y
def NS.mul : (n : NS) → n.carrier → n.carrier → n.carrier
  | .int, x, y => x * y
  | .real, x, y => x * y
def NS.neg : (n : NS) → n.carrier → n.carrier
  | .int, x => -x
  | .real, x => -x
def NS.lt : (n : NS) → n.carrier → n.carrier → Prop
  | .int, x, y => x < y
  | .real, x, y => x < y
def NS.le : (n : NS) → n.carrier → n.carrier → Prop
  | .int, x, y => x ≤ y
  | .real, x, y => x ≤ y

/-- The sorts of a goal's terms: propositions, the numeric sorts, and
uninterpreted sorts, each a Lean type of the goal (`usort j` is the SMT sort
`USort j`). -/
inductive GS where
  | prop
  | num (n : NS)
  | usort (j : Nat)
deriving DecidableEq, Repr, Inhabited, Countable

/-- A sort's carrier, given the types `U` of the uninterpreted sorts. -/
abbrev GS.carrier (U : Nat → Type) : GS → Type
  | .prop => Prop
  | .num n => n.carrier
  | .usort j => U j

def GS.srt : GS → Srt
  | .prop => .bool
  | .num n => n.srt
  | .usort j => .usort j

/-- A function argument on the goal side. -/
inductive GVal (U : Nat → Type) where
  | prop (p : Prop)
  | int (z : Int)
  | real (r : ℝ)
  | u (j : Nat) (x : U j)

instance {U : Nat → Type} : Inhabited (GVal U) := ⟨.int 0⟩

variable {U : Nat → Type}

def GVal.toProp : GVal U → Prop
  | .prop p => p
  | _ => False

def GVal.toInt : GVal U → Int
  | .int z => z
  | _ => 0

def GVal.toReal : GVal U → ℝ
  | .real r => r
  | _ => 0

/-- A value of uninterpreted sort `j`, or the default `d`. -/
def GVal.toU (j : Nat) (d : U j) : GVal U → U j
  | .u k x => if h : k = j then h ▸ x else d
  | _ => d

def GVal.of : (s : GS) → s.carrier U → GVal U
  | .prop, p => .prop p
  | .num .int, z => .int z
  | .num .real, r => .real r
  | .usort j, x => .u j x

mutual
/-- A goal's terms, indexed by their sort. An atom is any term the reader does
not interpret. -/
inductive Tm : GS → Type where
  | atom (s : GS) (i : Nat) : Tm s
  | tt : Tm .prop
  | ff : Tm .prop
  | not (f : Tm .prop) : Tm .prop
  | and (f g : Tm .prop) : Tm .prop
  | or (f g : Tm .prop) : Tm .prop
  | imp (f g : Tm .prop) : Tm .prop
  | iff (f g : Tm .prop) : Tm .prop
  | eq (n : NS) (a b : Tm (.num n)) : Tm .prop
  /-- Equality at an uninterpreted sort. -/
  | ueq (j : Nat) (a b : Tm (.usort j)) : Tm .prop
  | lt (n : NS) (a b : Tm (.num n)) : Tm .prop
  | le (n : NS) (a b : Tm (.num n)) : Tm .prop
  | num (n : NS) (k : Int) : Tm (.num n)
  | add (n : NS) (a b : Tm (.num n)) : Tm (.num n)
  | sub (n : NS) (a b : Tm (.num n)) : Tm (.num n)
  | mul (n : NS) (a b : Tm (.num n)) : Tm (.num n)
  | neg (n : NS) (a : Tm (.num n)) : Tm (.num n)
  /-- An integer as a real. -/
  | toReal (a : Tm (.num .int)) : Tm (.num .real)
  /-- Function symbol `f`, with result sort `s`. -/
  | app (f : Nat) (s : GS) (args : Args) : Tm s

/-- A function symbol's arguments, of any sorts. -/
inductive Args where
  | nil
  | cons (s : GS) (a : Tm s) (rest : Args)
end

-- Goal terms are countably many: so are the values a goal's terms denote at
-- an uninterpreted sort, which is how they are told apart by reals.
deriving instance Countable for Tm

/-- Formulas: the hypotheses of a goal. -/
abbrev BForm := Tm .prop

/-- An assignment of a goal's atoms and function symbols, at every sort: `U j`
is the Lean type of uninterpreted sort `j`, and `ud j` one of its values. -/
structure Val where
  U : Nat → Type
  ud : (j : Nat) → U j
  atom : (s : GS) → Nat → s.carrier U
  fn : Nat → (s : GS) → List (GVal U) → s.carrier U

/-- The type at place `j` of a list of types. -/
def tyAt : List Type → Nat → Type
  | [], _ => PUnit
  | T :: _, 0 => T
  | _ :: l, n + 1 => tyAt l n

/-- For each uninterpreted sort of `l`: a default value, its atoms and its
function symbols (by global index; other indices hold the default). -/
inductive UTab (L : List Type) : List Type → Type 1 where
  | nil : UTab L []
  | cons {T : Type} {l : List Type} (d : T) (atoms : List T)
      (fns : List (List (GVal (tyAt L)) → T)) (rest : UTab L l) : UTab L (T :: l)

def UTab.dflt {L : List Type} : {l : List Type} → UTab L l → (j : Nat) → tyAt l j
  | _, .nil, _ => PUnit.unit
  | _, .cons d _ _ _, 0 => d
  | _, .cons _ _ _ r, n + 1 => r.dflt n

def UTab.atom {L : List Type} : {l : List Type} → UTab L l → (j : Nat) → Nat → tyAt l j
  | _, .nil, _, _ => PUnit.unit
  | _, .cons d as _ _, 0, i => as.getD i d
  | _, .cons _ _ _ r, n + 1, i => r.atom n i

def UTab.fn {L : List Type} : {l : List Type} → UTab L l → (j : Nat) → Nat →
    List (GVal (tyAt L)) → tyAt l j
  | _, .nil, _, _, _ => PUnit.unit
  | _, .cons d _ fs _, 0, f, args => (fs.getD f fun _ => d) args
  | _, .cons _ _ _ r, n + 1, f, args => r.fn n f args

/-- A `Val` from one table per sort: what the reader builds. -/
def Val.ofTables (L : List Type) (tab : UTab L L) (vp : Nat → Prop) (vz : Nat → Int)
    (vr : Nat → ℝ) (fp : Nat → List (GVal (tyAt L)) → Prop)
    (fz : Nat → List (GVal (tyAt L)) → Int) (fr : Nat → List (GVal (tyAt L)) → ℝ) :
    Val where
  U := tyAt L
  ud := tab.dflt
  atom
    | .prop, i => vp i
    | .num .int, i => vz i
    | .num .real, i => vr i
    | .usort j, i => tab.atom j i
  fn f
    | .prop, l => fp f l
    | .num .int, l => fz f l
    | .num .real, l => fr f l
    | .usort j, l => tab.fn j f l

mutual
def Tm.denote (V : Val) : {s : GS} → Tm s → s.carrier V.U
  | _, .atom s i => V.atom s i
  | _, .tt => True
  | _, .ff => False
  | _, .not f => ¬ f.denote V
  | _, .and f g => f.denote V ∧ g.denote V
  | _, .or f g => f.denote V ∨ g.denote V
  | _, .imp f g => f.denote V → g.denote V
  | _, .iff f g => (f.denote V ↔ g.denote V)
  | _, .eq _ a b => a.denote V = b.denote V
  | _, .ueq _ a b => a.denote V = b.denote V
  | _, .lt n a b => NS.lt n (a.denote V) (b.denote V)
  | _, .le n a b => NS.le n (a.denote V) (b.denote V)
  | _, .num n k => NS.ofInt n k
  | _, .add n a b => NS.add n (a.denote V) (b.denote V)
  | _, .sub n a b => NS.sub n (a.denote V) (b.denote V)
  | _, .mul n a b => NS.mul n (a.denote V) (b.denote V)
  | _, .neg n a => NS.neg n (a.denote V)
  | _, .toReal a => ((a.denote V : Int) : ℝ)
  | _, .app f s args => V.fn f s (args.denote V)

def Args.denote (V : Val) : Args → List (GVal V.U)
  | .nil => []
  | .cons s a rest => GVal.of s (a.denote V) :: rest.denote V
end

/-- The hypotheses, as one proposition: what a tactic proves by `⟨h₁, …, trivial⟩`. -/
def AllHold (V : Val) : List BForm → Prop
  | [] => True
  | f :: fs => f.denote V ∧ AllHold V fs

/-! ## The solver side: SMT terms with the constants replaced by atoms -/

/-- `nEval`'s fragment, with each scalar constant replaced by an atom index at
its sort, and function constants under their own names. -/
inductive RT where
  | bool (b : Bool)
  | num (z : Int)
  | rat (q : native_Rat)
  | var (s : Srt) (i : Nat)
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
  | toReal (x : RT)
deriving DecidableEq, Repr, Inhabited

section
variable (v : (s : Srt) → Nat → s.carrier)
  (vfn : native_String → List Scalar → (s : Srt) → s.carrier)

/-- `nEval`, arm for arm. -/
noncomputable def RT.eval : RT → Option FVal
  | .bool b => some (.sc (.bool b))
  | .num z => some (.sc (.int z))
  | .rat q => some (.sc (.real (native_rat_to_real q)))
  | .var s i => some (.sc (Scalar.mk s (v s i)))
  | .fn s A B => some (.fn s [] A B)
  | .apply f x => match f.eval, x.eval with
    | some (.fn s args A B), some w => match argOf A w with
      | some a => valOf (vfn s (args ++ [a])) s (args ++ [a]) B
      | none => none
    | _, _ => none
  | .not x => match x.eval with
    | some (.sc (.bool a)) => some (.sc (.bool (!a)))
    | _ => none
  | .and x y => match x.eval, y.eval with
    | some (.sc (.bool a)), some (.sc (.bool b)) => some (.sc (.bool (a && b)))
    | _, _ => none
  | .or x y => match x.eval, y.eval with
    | some (.sc (.bool a)), some (.sc (.bool b)) => some (.sc (.bool (a || b)))
    | _, _ => none
  | .imp x y => match x.eval, y.eval with
    | some (.sc (.bool a)), some (.sc (.bool b)) => some (.sc (.bool (!a || b)))
    | _, _ => none
  | .xor x y => match x.eval, y.eval with
    | some (.sc (.bool a)), some (.sc (.bool b)) => some (.sc (.bool (!(decide (a = b)))))
    | _, _ => none
  | .eq x y => match x.eval, y.eval with
    | some (.sc (.bool a)), some (.sc (.bool b)) => some (.sc (.bool (decide (a = b))))
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.bool (decide (a = b))))
    | some (.sc (.real a)), some (.sc (.real b)) =>
      some (.sc (.bool (native_veq (.Real a) (.Real b))))
    | some (.sc (.usort i a)), some (.sc (.usort j b)) =>
      some (.sc (.bool (native_veq (.UValue i a) (.UValue j b))))
    | _, _ => none
  | .ite c x y => match c.eval with
    | some (.sc (.bool true)) => match x.eval with
      | some (.sc w) => some (.sc w)
      | _ => none
    | some (.sc (.bool false)) => match y.eval with
      | some (.sc w) => some (.sc w)
      | _ => none
    | _ => none
  | .plus x y => match x.eval, y.eval with
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.int (a + b)))
    | some (.sc (.real a)), some (.sc (.real b)) => some (.sc (.real (native_rplus a b)))
    | _, _ => none
  | .neg x y => match x.eval, y.eval with
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.int (a - b)))
    | some (.sc (.real a)), some (.sc (.real b)) => some (.sc (.real (native_rplus a (native_rneg b))))
    | _, _ => none
  | .mult x y => match x.eval, y.eval with
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.int (a * b)))
    | some (.sc (.real a)), some (.sc (.real b)) => some (.sc (.real (native_rmult a b)))
    | _, _ => none
  | .uneg x => match x.eval with
    | some (.sc (.int a)) => some (.sc (.int (-a)))
    | some (.sc (.real a)) => some (.sc (.real (native_rneg a)))
    | _ => none
  | .lt x y => match x.eval, y.eval with
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.bool (decide (a < b))))
    | some (.sc (.real a)), some (.sc (.real b)) => some (.sc (.bool (native_rlt a b)))
    | _, _ => none
  | .leq x y => match x.eval, y.eval with
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.bool (decide (a ≤ b))))
    | some (.sc (.real a)), some (.sc (.real b)) => some (.sc (.bool (native_rleq a b)))
    | _, _ => none
  | .gt x y => match x.eval, y.eval with
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.bool (decide (b < a))))
    | some (.sc (.real a)), some (.sc (.real b)) => some (.sc (.bool (native_rlt b a)))
    | _, _ => none
  | .geq x y => match x.eval, y.eval with
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.bool (decide (b ≤ a))))
    | some (.sc (.real a)), some (.sc (.real b)) => some (.sc (.bool (native_rleq b a)))
    | _, _ => none
  | .toReal x => match x.eval with
    | some (.sc (.int a)) => some (.sc (.real (native_int_to_real a)))
    | _ => none

end

/-- An SMT term of the fragment, with each scalar constant's name replaced by
`lk name` at its sort. -/
def decode (lk : native_String → Nat) : SmtTerm → Option RT
  | .Boolean b => some (.bool b)
  | .Numeral z => some (.num z)
  | .Rational q => some (.rat q)
  | .UConst s T => match Srt.ofTy T with
    | some σ => some (.var σ (lk s))
    | none => match T with
      | .FunType A B => some (.fn s A B)
      | _ => none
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
  | .to_real x => (decode lk x).map .toReal
  | _ => none

/-- The environment an atom assignment gives the producer's constants. -/
def envOf (lk : native_String → Nat) (v : (s : Srt) → Nat → s.carrier)
    (vfn : native_String → List Scalar → (s : Srt) → s.carrier) : Env :=
  ⟨fun σ s => v σ (lk s), vfn⟩

theorem decode_sound (lk : native_String → Nat) (v : (s : Srt) → Nat → s.carrier)
    (vfn : native_String → List Scalar → (s : Srt) → s.carrier) (t : SmtTerm) :
    ∀ r, decode lk t = some r → nEval (envOf lk v vfn) t = r.eval v vfn := by
  fun_induction decode lk t <;> intro r h <;>
    simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq] at h
  all_goals first
    | (subst h; simp [nEval, RT.eval, valOf, envOf, *])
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

section
variable (v : (s : Srt) → Nat → s.carrier)
  (vfn : native_String → List Scalar → (s : Srt) → s.carrier)

theorem RT.eval_of_conjs (r : RT)
    (h : ∀ c ∈ r.conjs, c.eval v vfn = some (.sc (.bool true))) :
    r.eval v vfn = some (.sc (.bool true)) := by
  induction r with
  | and x y ihx ihy =>
    simp only [RT.conjs, List.mem_append] at h
    simp only [RT.eval, ihx (fun c hc => h c (.inl hc)), ihy (fun c hc => h c (.inr hc))]; rfl
  | bool b => cases b <;> simp_all [RT.conjs, RT.eval]
  | _ => exact h _ (by simp [RT.conjs])

theorem RT.conjs_of_eval (r : RT) (h : r.eval v vfn = some (.sc (.bool true))) :
    ∀ c ∈ r.conjs, c.eval v vfn = some (.sc (.bool true)) := by
  induction r with
  | and x y ihx ihy =>
    simp only [RT.eval] at h
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq, FVal.sc.injEq, Scalar.bool.injEq, Bool.and_eq_true] at h
      obtain ⟨rfl, rfl⟩ := h
      intro c hc
      simp only [RT.conjs, List.mem_append] at hc
      exact hc.elim (ihx ha c) (ihy hb c)
    · simp at h
  | bool b => cases b <;> simp_all [RT.conjs, RT.eval]
  | _ => intro c hc; simp only [RT.conjs, List.mem_singleton] at hc; subst hc; exact h

end

/-! ## The goal, in the producers' encoding -/

/-- A literal of a numeric sort, as the producers write it. -/
def NS.litRT : NS → Int → RT
  | .int, k => .num k
  | .real, k => .rat k

/-- The SMT type of a function with these arguments and range `B`. -/
def Args.ty : Args → SmtType → SmtType
  | .nil, B => B
  | .cons s _ rest, B => .FunType s.srt.ty (rest.ty B)

def Args.isNil : Args → Bool
  | .nil => true
  | .cons .. => false

/-- A function constant of type `T`. -/
def fnRT (name : native_String) : SmtType → RT
  | .FunType A B => .fn name A B
  | _ => .bool false

section
variable (nm : Nat → native_String)

mutual
def Tm.toRT : {s : GS} → Tm s → RT
  | _, .atom s i => .var s.srt i
  | _, .tt => .bool true
  | _, .ff => .bool false
  | _, .not f => .not f.toRT
  | _, .and f g => .and f.toRT (.and g.toRT (.bool true))
  | _, .or f g => .or f.toRT (.or g.toRT (.bool false))
  | _, .imp f g => .imp f.toRT g.toRT
  | _, .iff f g => .eq f.toRT g.toRT
  | _, .eq _ a b => .eq a.toRT b.toRT
  | _, .ueq _ a b => .eq a.toRT b.toRT
  | _, .lt _ a b => .lt a.toRT b.toRT
  | _, .le _ a b => .leq a.toRT b.toRT
  | _, .num n k => n.litRT k
  | _, .add n a b => .plus a.toRT (.plus b.toRT (n.litRT 0))
  | _, .sub _ a b => .neg a.toRT b.toRT
  | _, .mul n a b => .mult a.toRT (.mult b.toRT (n.litRT 1))
  | _, .neg _ a => .uneg a.toRT
  | _, .toReal a => .toReal a.toRT
  | _, .app f s args => args.toRT (fnRT (nm f) (args.ty s.srt.ty))

/-- Apply `f` to the arguments, one at a time. -/
def Args.toRT (f : RT) : Args → RT
  | .nil => f
  | .cons _ a rest => rest.toRT (.apply f a.toRT)
end

variable (lkF : native_String → Nat)

mutual
/-- Every function symbol has arguments, and its name reads back to it. -/
def Tm.funsOk : {s : GS} → Tm s → Bool
  | _, .atom _ _ | _, .tt | _, .ff | _, .num _ _ => true
  | _, .not f | _, .neg _ f => f.funsOk
  | _, .toReal a => a.funsOk
  | _, .and f g | _, .or f g | _, .imp f g | _, .iff f g => f.funsOk && g.funsOk
  | _, .eq _ a b | _, .lt _ a b | _, .le _ a b => a.funsOk && b.funsOk
  | _, .ueq _ a b => a.funsOk && b.funsOk
  | _, .add _ a b | _, .sub _ a b | _, .mul _ a b => a.funsOk && b.funsOk
  | _, .app f _ args => lkF (nm f) == f && !args.isNil && args.funsOk

def Args.funsOk : Args → Bool
  | .nil => true
  | .cons _ a rest => a.funsOk && rest.funsOk
end

end

/-! ## Uninterpreted sorts, as reals

A value of uninterpreted sort `j` is, for the producers, a real (Logos's
`UValue j r`). A Lean type may be larger than the reals, but the values the
goal's terms denote are countably many, since the terms are: on those, `enc`
is injective and `dec` inverts it. Nothing else is ever compared or decoded. -/

/-- The values of sort `j` that some goal term denotes. -/
def Val.dom (V : Val) (j : Nat) : Set (V.U j) := Set.range fun t : Tm (.usort j) => t.denote V

theorem Tm.mem_dom (V : Val) {j : Nat} (t : Tm (.usort j)) : t.denote V ∈ V.dom j := ⟨t, rfl⟩

instance (V : Val) (j : Nat) : Countable (V.dom j) := (Set.countable_range _).to_subtype

noncomputable def Val.code (V : Val) (j : Nat) : V.dom j → ℕ :=
  Classical.choose (exists_injective_nat (V.dom j))

theorem Val.code_inj (V : Val) (j : Nat) : Function.Injective (V.code j) :=
  Classical.choose_spec (exists_injective_nat (V.dom j))

open Classical in
/-- A value of sort `j` as a real: injective on the values terms denote. -/
noncomputable def Val.enc (V : Val) (j : Nat) (x : V.U j) : ℝ :=
  if h : x ∈ V.dom j then (V.code j ⟨x, h⟩ : ℝ) else 0

theorem Val.enc_inj (V : Val) {j : Nat} {x y : V.U j} (hx : x ∈ V.dom j) (hy : y ∈ V.dom j)
    (h : V.enc j x = V.enc j y) : x = y := by
  simp only [Val.enc, hx, hy, dite_true, Nat.cast_inj] at h
  exact congrArg Subtype.val (V.code_inj j h)

open Classical in
/-- A real as a value of sort `j`: the inverse of `enc` on its domain. -/
noncomputable def Val.dec (V : Val) (j : Nat) (r : ℝ) : V.U j :=
  if h : ∃ x ∈ V.dom j, V.enc j x = r then Classical.choose h else V.ud j

theorem Val.dec_enc (V : Val) {j : Nat} {x : V.U j} (hx : x ∈ V.dom j) :
    V.dec j (V.enc j x) = x := by
  have h : ∃ y ∈ V.dom j, V.enc j y = V.enc j x := ⟨x, hx, rfl⟩
  simp only [Val.dec, h, ↓reduceDIte]
  obtain ⟨hy, he⟩ := Classical.choose_spec h
  exact V.enc_inj hy hx he

/-! ## The goal's assignment, at every sort -/

/-- A goal-side function argument from a producer's. -/
noncomputable def Val.toG (V : Val) : Scalar → GVal V.U
  | .bool b => .prop (b = true)
  | .int z => .int z
  | .real r => .real r
  | .usort j r => .u j (V.dec j r)

open Classical in
/-- A goal value, as the producers' scalar. -/
noncomputable def GS.enc (V : Val) : (s : GS) → s.carrier V.U → Scalar
  | .prop, p => .bool (decide p)
  | .num .int, z => .int z
  | .num .real, r => .real r
  | .usort j, x => .usort j (V.enc j x)

open Classical in
/-- The goal's atoms, at each producer sort. -/
noncomputable def Val.atoms (V : Val) : (s : Srt) → Nat → s.carrier
  | .bool, i => decide (V.atom .prop i)
  | .int, i => V.atom (.num .int) i
  | .real, i => V.atom (.num .real) i
  | .usort j, i => V.enc j (V.atom (.usort j) i)

open Classical in
/-- The goal's function symbols, at each producer sort, under the producers'
names read back by `lkF`. -/
noncomputable def Val.funs (V : Val) (lkF : native_String → Nat) :
    native_String → List Scalar → (s : Srt) → s.carrier
  | s, l, .bool => decide (V.fn (lkF s) .prop (l.map V.toG))
  | s, l, .int => V.fn (lkF s) (.num .int) (l.map V.toG)
  | s, l, .real => V.fn (lkF s) (.num .real) (l.map V.toG)
  | s, l, .usort j => V.enc j (V.fn (lkF s) (.usort j) (l.map V.toG))

/-- The arguments, as the producers' scalars. -/
noncomputable def Args.encs (V : Val) : Args → List Scalar
  | .nil => []
  | .cons s a rest => GS.enc V s (a.denote V) :: rest.encs V

theorem Tm.enc_toG (V : Val) : ∀ {s : GS} (t : Tm s),
    V.toG (GS.enc V s (t.denote V)) = GVal.of s (t.denote V)
  | .prop, _ => by simp [GS.enc, Val.toG, GVal.of]
  | .num .int, _ => rfl
  | .num .real, _ => rfl
  | .usort _, t => by simp only [GS.enc, Val.toG, GVal.of, V.dec_enc (Tm.mem_dom V t)]

theorem Args.encs_toG (V : Val) : (args : Args) → (args.encs V).map V.toG = args.denote V
  | .nil => rfl
  | .cons s a rest => by simp [Args.encs, Args.denote, Tm.enc_toG, Args.encs_toG V rest]

theorem GS.enc_srt (V : Val) (s : GS) (x : s.carrier V.U) : (GS.enc V s x).srt = s.srt := by
  cases s with
  | prop => rfl
  | num n => cases n <;> rfl
  | usort => rfl

theorem GS.ofTy_srt (s : GS) : Srt.ofTy s.srt.ty = some s.srt := by
  cases s with
  | prop => rfl
  | num n => cases n <;> rfl
  | usort => rfl

theorem GS.mk_funs (V : Val) (lkF : native_String → Nat) (s : GS) (name : native_String)
    (l : List Scalar) :
    Scalar.mk s.srt (V.funs lkF name l s.srt) = GS.enc V s (V.fn (lkF name) s (l.map V.toG)) := by
  cases s with
  | prop => rfl
  | num n => cases n <;> rfl
  | usort => rfl

theorem GS.mk_atoms (V : Val) (s : GS) (i : Nat) :
    Scalar.mk s.srt (V.atoms s.srt i) = GS.enc V s (V.atom s i) := by
  cases s with
  | prop => rfl
  | num n => cases n <;> rfl
  | usort => rfl

/-- Two decisions of equivalent propositions agree, whatever their instances. -/
theorem dec_congr {p q : Prop} {i : Decidable p} {j : Decidable q} (h : p ↔ q) :
    @decide p i = @decide q j := by
  cases i <;> cases j <;> simp_all

/-- Close `some (.sc (.bool b)) = some (.sc (.bool (decide P)))`: clear the
decisions first, and only then unfold the goal's meaning, so that no instance is
left behind at a different type. -/
macro "dec_finish" : tactic => `(tactic| (
  simp only [Option.some.injEq, FVal.sc.injEq, Scalar.bool.injEq]
  rw [Bool.eq_iff_iff]
  simp only [native_veq, native_rlt, native_rleq, SmtValue.Real.injEq,
    decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.and_true,
    Bool.or_false, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_decide,
    true_iff, false_iff, iff_true]
  first
    | exact Iff.rfl
    | (simp [Tm.denote, NS.lt, NS.le]; done)
    | (simp only [Tm.denote]; tauto)))

section
variable (nm : Nat → native_String) (lkF : native_String → Nat) (V : Val)

theorem Args.ty_fun (args : Args) (B : SmtType) (h : args.isNil = false) :
    ∃ A B', args.ty B = .FunType A B' := by
  cases args with
  | nil => simp [Args.isNil] at h
  | cons s a rest => exact ⟨_, _, rfl⟩

set_option linter.unusedSimpArgs false in
mutual
theorem Tm.toRT_eval : ∀ {s : GS} (t : Tm s), t.funsOk nm lkF = true →
    (t.toRT nm).eval V.atoms (V.funs lkF) = some (.sc (GS.enc V s (t.denote V)))
  | _, .atom s i, _ => by simp [Tm.toRT, RT.eval, Tm.denote, GS.mk_atoms]
  | _, .tt, _ => by simp only [Tm.toRT, RT.eval, GS.enc]; dec_finish
  | _, .ff, _ => by simp only [Tm.toRT, RT.eval, GS.enc]; dec_finish
  | _, .not f, h => by
    simp only [Tm.funsOk] at h
    simp only [Tm.toRT, RT.eval, GS.enc, Tm.toRT_eval f h]; dec_finish
  | _, .and f g, h => by
    simp only [Tm.funsOk, Bool.and_eq_true] at h
    simp only [Tm.toRT, RT.eval, GS.enc, Tm.toRT_eval f h.1, Tm.toRT_eval g h.2]
    dec_finish
  | _, .or f g, h => by
    simp only [Tm.funsOk, Bool.and_eq_true] at h
    simp only [Tm.toRT, RT.eval, GS.enc, Tm.toRT_eval f h.1, Tm.toRT_eval g h.2]
    dec_finish
  | _, .imp f g, h => by
    simp only [Tm.funsOk, Bool.and_eq_true] at h
    simp only [Tm.toRT, RT.eval, GS.enc, Tm.toRT_eval f h.1, Tm.toRT_eval g h.2]
    dec_finish
  | _, .iff f g, h => by
    simp only [Tm.funsOk, Bool.and_eq_true] at h
    simp only [Tm.toRT, RT.eval, GS.enc, Tm.toRT_eval f h.1, Tm.toRT_eval g h.2]
    dec_finish
  | _, .eq n a b, h => by
    simp only [Tm.funsOk, Bool.and_eq_true] at h
    have ha := Tm.toRT_eval a h.1
    have hb := Tm.toRT_eval b h.2
    cases n <;> simp only [Tm.toRT, RT.eval, GS.enc, ha, hb] <;> dec_finish
  | _, .ueq j a b, h => by
    simp only [Tm.funsOk, Bool.and_eq_true] at h
    have ha := Tm.toRT_eval a h.1
    have hb := Tm.toRT_eval b h.2
    simp only [Tm.toRT, RT.eval, GS.enc, ha, hb, Option.some.injEq, FVal.sc.injEq,
      Scalar.bool.injEq, native_veq, Tm.denote]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, SmtValue.UValue.injEq, true_and]
    classical
    constructor
    · intro e; exact decide_eq_true (V.enc_inj (Tm.mem_dom V a) (Tm.mem_dom V b) e)
    · intro e
      have e' : a.denote V = b.denote V := of_decide_eq_true e
      rw [e']
  | _, .lt n a b, h => by
    simp only [Tm.funsOk, Bool.and_eq_true] at h
    have ha := Tm.toRT_eval a h.1
    have hb := Tm.toRT_eval b h.2
    cases n <;> simp only [Tm.toRT, RT.eval, GS.enc, ha, hb] <;> dec_finish
  | _, .le n a b, h => by
    simp only [Tm.funsOk, Bool.and_eq_true] at h
    have ha := Tm.toRT_eval a h.1
    have hb := Tm.toRT_eval b h.2
    cases n <;> simp only [Tm.toRT, RT.eval, GS.enc, ha, hb] <;> dec_finish
  | _, .num n k, _ => by
    cases n <;> simp [Tm.toRT, NS.litRT, RT.eval, Tm.denote, GS.enc, NS.ofInt, native_rat_to_real]
  | _, .add n a b, h => by
    simp only [Tm.funsOk, Bool.and_eq_true] at h
    have ha := Tm.toRT_eval a h.1
    have hb := Tm.toRT_eval b h.2
    cases n <;> simp [Tm.toRT, NS.litRT, RT.eval, Tm.denote, GS.enc, NS.add, ha, hb,
      native_rat_to_real, native_int_to_real, native_rplus, native_rneg, native_rmult, sub_eq_add_neg, ]
  | _, .sub n a b, h => by
    simp only [Tm.funsOk, Bool.and_eq_true] at h
    have ha := Tm.toRT_eval a h.1
    have hb := Tm.toRT_eval b h.2
    cases n <;> simp [Tm.toRT, RT.eval, Tm.denote, GS.enc, NS.sub, ha, hb,
      native_rat_to_real, native_int_to_real, native_rplus, native_rneg, native_rmult, sub_eq_add_neg, ]
  | _, .mul n a b, h => by
    simp only [Tm.funsOk, Bool.and_eq_true] at h
    have ha := Tm.toRT_eval a h.1
    have hb := Tm.toRT_eval b h.2
    cases n <;> simp [Tm.toRT, NS.litRT, RT.eval, Tm.denote, GS.enc, NS.mul, ha, hb,
      native_rat_to_real, native_int_to_real, native_rplus, native_rneg, native_rmult, sub_eq_add_neg, ]
  | _, .neg n a, h => by
    simp only [Tm.funsOk] at h
    have ha := Tm.toRT_eval a h
    cases n <;> simp [Tm.toRT, RT.eval, Tm.denote, GS.enc, NS.neg, ha,
      native_rat_to_real, native_int_to_real, native_rplus, native_rneg, native_rmult, sub_eq_add_neg, ]
  | _, .toReal a, h => by
    simp only [Tm.funsOk] at h
    have ha := Tm.toRT_eval a h
    simp [Tm.toRT, RT.eval, Tm.denote, GS.enc, ha, native_int_to_real]
  | _, .app f s args, h => by
    simp only [Tm.funsOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨hf, hnil⟩, hargs⟩ := h
    obtain ⟨A, B', hty⟩ := Args.ty_fun args s.srt.ty hnil
    have hhead : (fnRT (nm f) (args.ty s.srt.ty)).eval V.atoms (V.funs lkF) =
        valOf (V.funs lkF (nm f) []) (nm f) [] (args.ty s.srt.ty) := by
      rw [hty]; simp [fnRT, RT.eval, valOf, Srt.ofTy]
    have := Args.toRT_eval args _ (nm f) [] s.srt.ty hargs hhead
    rw [Tm.toRT, this]
    simp only [List.nil_append, valOf, GS.ofTy_srt, GS.mk_funs, Args.encs_toG, hf, Tm.denote]
termination_by _ t _ => sizeOf t

theorem Args.toRT_eval : ∀ (args : Args) (g : RT) (name : native_String) (pre : List Scalar)
    (B : SmtType), args.funsOk nm lkF = true →
    g.eval V.atoms (V.funs lkF) = valOf (V.funs lkF name pre) name pre (args.ty B) →
    (args.toRT nm g).eval V.atoms (V.funs lkF) =
      valOf (V.funs lkF name (pre ++ args.encs V)) name (pre ++ args.encs V) B
  | .nil, g, name, pre, B, _, hg => by simpa [Args.toRT, Args.encs, Args.ty] using hg
  | .cons s a rest, g, name, pre, B, h, hg => by
    simp only [Args.funsOk, Bool.and_eq_true] at h
    have ha := Tm.toRT_eval a h.1
    have hg' : g.eval V.atoms (V.funs lkF) = some (.fn name pre s.srt.ty (rest.ty B)) := by
      rw [hg]; simp [Args.ty, valOf, Srt.ofTy]
    have hstep : (RT.apply g (a.toRT nm)).eval V.atoms (V.funs lkF) =
        valOf (V.funs lkF name (pre ++ [GS.enc V s (a.denote V)])) name
          (pre ++ [GS.enc V s (a.denote V)]) (rest.ty B) := by
      simp [RT.eval, hg', ha, argOf, GS.enc_srt, GS.ofTy_srt]
    have := Args.toRT_eval rest _ name _ B h.2 hstep
    simpa [Args.toRT, Args.encs, List.append_assoc] using this
termination_by args _ _ _ _ _ _ => sizeOf args
end

end

/-! ## The check, and its soundness, once -/

theorem AllHold.mem {V : Val} :
    ∀ {hyps : List BForm}, AllHold V hyps → ∀ f ∈ hyps, f.denote V
  | [], _, _, h => by simp at h
  | _ :: _, ⟨h1, h2⟩, _, h => by
    simp only [List.mem_cons] at h
    exact h.elim (fun e => by subst e; exact h1) (AllHold.mem h2 _)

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
  unfold checkCore at hc
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨hok, hc⟩ := hc
  split at hc
  · rename_i r hr
    simp only [List.all_eq_true, List.contains_iff_mem, List.mem_flatMap] at hc
    have hrt : r.eval V.atoms (V.funs lkF) = some (.sc (.bool true)) := by
      apply RT.eval_of_conjs
      intro c hcr
      obtain ⟨f, hf, hcf⟩ := hc c hcr
      have hb := Tm.toRT_eval nm lkF V f (hok f hf)
      have ht : f.denote V := AllHold.mem hh f hf
      simp only [GS.enc, ht, decide_true] at hb
      exact RT.conjs_of_eval V.atoms (V.funs lkF) _ hb c hcf
    have := transfer hsat (envOf lk V.atoms (V.funs lkF)) (b := true)
      (by rw [decode_sound lk V.atoms (V.funs lkF) _ r hr, hrt])
    exact Bool.noConfusion this
  · simp at hc

end Hermeneia.Cpc.Reflect

#print axioms Hermeneia.Cpc.Reflect.decode_sound
#print axioms Hermeneia.Cpc.Reflect.refute

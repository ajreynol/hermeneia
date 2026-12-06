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
constructor and one case per operation. Uninterpreted sorts are any types of
one universe `Sort u`; every carrier is lifted into `Type u` (`ULift`, `Box`),
and the lifts reduce away in a hypothesis's reading.

**Function symbols** of any arity, with arguments and result of any goal sort.
On the solver side a function keeps the producer's name; on the goal side
function `f` is written under `nm f`, the name the producer gives it, and the
check confirms `lkF (nm f) = f` before relying on it.
-/

open Eo Smtm SmtEval

namespace Hermeneia.Cpc.Reflect

universe u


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

/-- A value of an uninterpreted sort's type `α`, in `Type u` whatever the
universe of `α` (`Sort u`): so that every sort's carrier lives in one universe. -/
structure Box (α : Sort u) : Type u where
  up ::
  down : α

theorem Box.down_inj {α : Sort u} {x y : Box α} : x.down = y.down ↔ x = y := by
  cases x; cases y; simp

/-- A sort's carrier, given the types `U` of the uninterpreted sorts: all in
`Type u`, the universe of those types (`Sort u`), `Prop` and the numbers
lifted into it. -/
abbrev GS.carrier (U : Nat → Sort u) : GS → Type u
  | .prop => ULift Prop
  | .num n => ULift n.carrier
  | .usort j => Box (U j)

def GS.srt : GS → Srt
  | .prop => .bool
  | .num n => n.srt
  | .usort j => .usort j

/-- A function argument on the goal side. -/
inductive GVal (U : Nat → Sort u) : Type u where
  | prop (p : Prop)
  | int (z : Int)
  | real (r : ℝ)
  | u (j : Nat) (x : Box (U j))

instance {U : Nat → Sort u} : Inhabited (GVal U) := ⟨.int 0⟩

variable {U : Nat → Sort u}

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
def GVal.toU (j : Nat) (d : Box (U j)) : GVal U → Box (U j)
  | .u k x => if h : k = j then h ▸ x else d
  | _ => d

def GVal.of : (s : GS) → s.carrier U → GVal U
  | .prop, p => .prop p.down
  | .num .int, z => .int z.down
  | .num .real, r => .real r.down
  | .usort j, x => .u j x

/-- A value at sort `s`, or that sort's default (`d j` at sort `usort j`). -/
def GVal.as (d : (j : Nat) → Box (U j)) : (s : GS) → GVal U → s.carrier U
  | .prop, g => ⟨g.toProp⟩
  | .num .int, g => ⟨g.toInt⟩
  | .num .real, g => ⟨g.toReal⟩
  | .usort j, g => g.toU j (d j)

@[simp] theorem GVal.as_of (d : (j : Nat) → Box (U j)) (s : GS) (x : s.carrier U) :
    GVal.as d s (GVal.of s x) = x := by
  cases s with
  | prop => rfl
  | num n => cases n <;> rfl
  | usort j => simp [GVal.as, GVal.of, GVal.toU]

def GS.isU : GS → Bool
  | .usort _ => true
  | _ => false

mutual
/-- A goal's terms, indexed by their sort. An atom is any term the reader does
not interpret. -/
inductive Tm : GS → Type where
  | atom (s : GS) (i : Nat) : Tm s
  /-- Bound variable `i` (de Bruijn: `0` is the innermost binder), of sort `s`. -/
  | bvar (s : GS) (i : Nat) : Tm s
  /-- `∀ x : s, body`. -/
  | all (s : GS) (body : Tm .prop) : Tm .prop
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
structure Val : Type (u + 1) where
  U : Nat → Sort u
  ud : (j : Nat) → Box (U j)
  atom : (s : GS) → Nat → s.carrier U
  fn : Nat → (s : GS) → List (GVal U) → s.carrier U

/-- The type at place `j` of a list of types. -/
def tyAt : List (Sort u) → Nat → Sort u
  | [], _ => PUnit
  | T :: _, 0 => T
  | _ :: l, n + 1 => tyAt l n

/-- For each uninterpreted sort of `l`: a default value, its atoms and its
function symbols (by global index; other indices hold the default). -/
inductive UTab (L : List (Sort u)) : List (Sort u) → Type (u + 1) where
  | nil : UTab L []
  | cons {T : Sort u} {l : List (Sort u)} (d : T) (atoms : List (Box T))
      (fns : List (List (GVal (tyAt L)) → Box T)) (rest : UTab L l) : UTab L (T :: l)

def UTab.dflt {L : List (Sort u)} : {l : List (Sort u)} → UTab L l → (j : Nat) → Box (tyAt l j)
  | _, .nil, _ => ⟨PUnit.unit⟩
  | _, .cons d _ _ _, 0 => ⟨d⟩
  | _, .cons _ _ _ r, n + 1 => r.dflt n

def UTab.atom {L : List (Sort u)} : {l : List (Sort u)} → UTab L l → (j : Nat) → Nat →
    Box (tyAt l j)
  | _, .nil, _, _ => ⟨PUnit.unit⟩
  | _, .cons d as _ _, 0, i => as.getD i ⟨d⟩
  | _, .cons _ _ _ r, n + 1, i => r.atom n i

def UTab.fn {L : List (Sort u)} : {l : List (Sort u)} → UTab L l → (j : Nat) → Nat →
    List (GVal (tyAt L)) → Box (tyAt l j)
  | _, .nil, _, _, _ => ⟨PUnit.unit⟩
  | _, .cons d _ fs _, 0, f, args => (fs.getD f fun _ => ⟨d⟩) args
  | _, .cons _ _ _ r, n + 1, f, args => r.fn n f args

/-- A `Val` from one table per sort: what the reader builds. -/
def Val.ofTables (L : List (Sort u)) (tab : UTab L L) (vp : Nat → Prop) (vz : Nat → Int)
    (vr : Nat → ℝ) (fp : Nat → List (GVal (tyAt L)) → Prop)
    (fz : Nat → List (GVal (tyAt L)) → Int) (fr : Nat → List (GVal (tyAt L)) → ℝ) :
    Val.{u} where
  U := tyAt L
  ud := tab.dflt
  atom
    | .prop, i => ⟨vp i⟩
    | .num .int, i => ⟨vz i⟩
    | .num .real, i => ⟨vr i⟩
    | .usort j, i => tab.atom j i
  fn f
    | .prop, l => ⟨fp f l⟩
    | .num .int, l => ⟨fz f l⟩
    | .num .real, l => ⟨fr f l⟩
    | .usort j, l => tab.fn j f l

mutual
/-- A term's meaning, with `E` the values of the bound variables, innermost
first. Every value is lifted (`ULift`, `Box`) into `Type u`; a binder ranges
over the sort's own type, and the lifts unfold away, so that a hypothesis's
reading is, by definition, the hypothesis. -/
def Tm.denote (V : Val.{u}) (E : List (GVal V.U)) : {s : GS} → Tm s → s.carrier V.U
  | _, .atom s i => V.atom s i
  | _, .bvar s i => GVal.as V.ud s (E.getD i default)
  | _, .all .prop body => ⟨∀ x : Prop, (body.denote V (.prop x :: E)).down⟩
  | _, .all (.num .int) body => ⟨∀ x : Int, (body.denote V (.int x :: E)).down⟩
  | _, .all (.num .real) body => ⟨∀ x : ℝ, (body.denote V (.real x :: E)).down⟩
  | _, .all (.usort j) body => ⟨∀ x : V.U j, (body.denote V (.u j ⟨x⟩ :: E)).down⟩
  | _, .tt => ⟨True⟩
  | _, .ff => ⟨False⟩
  | _, .not f => ⟨¬ (f.denote V E).down⟩
  | _, .and f g => ⟨(f.denote V E).down ∧ (g.denote V E).down⟩
  | _, .or f g => ⟨(f.denote V E).down ∨ (g.denote V E).down⟩
  | _, .imp f g => ⟨(f.denote V E).down → (g.denote V E).down⟩
  | _, .iff f g => ⟨((f.denote V E).down ↔ (g.denote V E).down)⟩
  | _, .eq _ a b => ⟨(a.denote V E).down = (b.denote V E).down⟩
  | _, .ueq _ a b => ⟨(a.denote V E).down = (b.denote V E).down⟩
  | _, .lt n a b => ⟨NS.lt n (a.denote V E).down (b.denote V E).down⟩
  | _, .le n a b => ⟨NS.le n (a.denote V E).down (b.denote V E).down⟩
  | _, .num n k => ⟨NS.ofInt n k⟩
  | _, .add n a b => ⟨NS.add n (a.denote V E).down (b.denote V E).down⟩
  | _, .sub n a b => ⟨NS.sub n (a.denote V E).down (b.denote V E).down⟩
  | _, .mul n a b => ⟨NS.mul n (a.denote V E).down (b.denote V E).down⟩
  | _, .neg n a => ⟨NS.neg n (a.denote V E).down⟩
  | _, .toReal a => ⟨(((a.denote V E).down : Int) : ℝ)⟩
  | _, .app f s args => V.fn f s (args.denote V E)

def Args.denote (V : Val.{u}) (E : List (GVal V.U)) : Args → List (GVal V.U)
  | .nil => []
  | .cons s a rest => GVal.of s (a.denote V E) :: rest.denote V E
end

/-- A binder's meaning, over the sort's lifted carrier. -/
theorem Tm.denote_all (V : Val.{u}) (E : List (GVal V.U)) (s : GS) (body : Tm .prop) :
    ((Tm.all s body).denote V E).down ↔
      ∀ y : s.carrier V.U, (body.denote V (GVal.of s y :: E)).down := by
  rcases s with _ | ⟨_ | _⟩ | j <;>
    exact ⟨fun h y => h y.down, fun h x => h ⟨x⟩⟩

/-- The hypotheses, as one proposition: what a tactic proves by `⟨h₁, …, trivial⟩`. -/
def AllHold (V : Val.{u}) : List BForm → Prop
  | [] => True
  | f :: fs => (f.denote V []).down ∧ AllHold V fs

/-! ## The solver side: SMT terms with the constants replaced by atoms -/

/-- `nEval`'s fragment, with each scalar constant replaced by an atom index at
its sort, and function constants under their own names. -/
inductive RT where
  | bool (b : Bool)
  | num (z : Int)
  | rat (q : native_Rat)
  | var (s : Srt) (i : Nat)
  /-- Bound variable `i`, de Bruijn. -/
  | bvar (i : Nat)
  /-- `∃ x : s, body`. -/
  | ex (s : Srt) (body : RT)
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
  (vfn : native_String → List Scalar → (s : Srt) → s.carrier) (dom : Nat → Set ℝ)

/-- `nEval`, arm for arm, with `bv` the values of the bound variables,
innermost first. -/
noncomputable def RT.eval (bv : List Scalar) : RT → Option FVal
  | .bvar i => bv[i]?.map .sc
  | .ex σ body =>
    haveI := Classical.propDecidable
    if ∀ x (_ : σ.inDom dom x), ∃ b, body.eval (Scalar.mk σ x :: bv) = some (.sc (.bool b)) then
      some (.sc (.bool (decide (∃ x, ∃ _ : σ.inDom dom x,
        body.eval (Scalar.mk σ x :: bv) = some (.sc (.bool true))))))
    else none
  | .bool b => some (.sc (.bool b))
  | .num z => some (.sc (.int z))
  | .rat q => some (.sc (.real (native_rat_to_real q)))
  | .var s i => some (.sc (Scalar.mk s (v s i)))
  | .fn s A B => some (.fn s [] A B)
  | .apply f x => match f.eval bv, x.eval bv with
    | some (.fn s args A B), some w => match argOf A w with
      | some a => valOf (vfn s (args ++ [a])) s (args ++ [a]) B
      | none => none
    | _, _ => none
  | .not x => match x.eval bv with
    | some (.sc (.bool a)) => some (.sc (.bool (!a)))
    | _ => none
  | .and x y => match x.eval bv, y.eval bv with
    | some (.sc (.bool a)), some (.sc (.bool b)) => some (.sc (.bool (a && b)))
    | _, _ => none
  | .or x y => match x.eval bv, y.eval bv with
    | some (.sc (.bool a)), some (.sc (.bool b)) => some (.sc (.bool (a || b)))
    | _, _ => none
  | .imp x y => match x.eval bv, y.eval bv with
    | some (.sc (.bool a)), some (.sc (.bool b)) => some (.sc (.bool (!a || b)))
    | _, _ => none
  | .xor x y => match x.eval bv, y.eval bv with
    | some (.sc (.bool a)), some (.sc (.bool b)) => some (.sc (.bool (!(decide (a = b)))))
    | _, _ => none
  | .eq x y => match x.eval bv, y.eval bv with
    | some (.sc (.bool a)), some (.sc (.bool b)) => some (.sc (.bool (decide (a = b))))
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.bool (decide (a = b))))
    | some (.sc (.real a)), some (.sc (.real b)) =>
      some (.sc (.bool (native_veq (.Real a) (.Real b))))
    | some (.sc (.usort i a)), some (.sc (.usort j b)) =>
      some (.sc (.bool (native_veq (.UValue i a) (.UValue j b))))
    | _, _ => none
  | .ite c x y => match c.eval bv with
    | some (.sc (.bool true)) => match x.eval bv with
      | some (.sc w) => some (.sc w)
      | _ => none
    | some (.sc (.bool false)) => match y.eval bv with
      | some (.sc w) => some (.sc w)
      | _ => none
    | _ => none
  | .plus x y => match x.eval bv, y.eval bv with
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.int (a + b)))
    | some (.sc (.real a)), some (.sc (.real b)) => some (.sc (.real (native_rplus a b)))
    | _, _ => none
  | .neg x y => match x.eval bv, y.eval bv with
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.int (a - b)))
    | some (.sc (.real a)), some (.sc (.real b)) => some (.sc (.real (native_rplus a (native_rneg b))))
    | _, _ => none
  | .mult x y => match x.eval bv, y.eval bv with
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.int (a * b)))
    | some (.sc (.real a)), some (.sc (.real b)) => some (.sc (.real (native_rmult a b)))
    | _, _ => none
  | .uneg x => match x.eval bv with
    | some (.sc (.int a)) => some (.sc (.int (-a)))
    | some (.sc (.real a)) => some (.sc (.real (native_rneg a)))
    | _ => none
  | .lt x y => match x.eval bv, y.eval bv with
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.bool (decide (a < b))))
    | some (.sc (.real a)), some (.sc (.real b)) => some (.sc (.bool (native_rlt a b)))
    | _, _ => none
  | .leq x y => match x.eval bv, y.eval bv with
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.bool (decide (a ≤ b))))
    | some (.sc (.real a)), some (.sc (.real b)) => some (.sc (.bool (native_rleq a b)))
    | _, _ => none
  | .gt x y => match x.eval bv, y.eval bv with
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.bool (decide (b < a))))
    | some (.sc (.real a)), some (.sc (.real b)) => some (.sc (.bool (native_rlt b a)))
    | _, _ => none
  | .geq x y => match x.eval bv, y.eval bv with
    | some (.sc (.int a)), some (.sc (.int b)) => some (.sc (.bool (decide (b ≤ a))))
    | some (.sc (.real a)), some (.sc (.real b)) => some (.sc (.bool (native_rleq b a)))
    | _, _ => none
  | .toReal x => match x.eval bv with
    | some (.sc (.int a)) => some (.sc (.real (native_int_to_real a)))
    | _ => none

end

/-- An SMT term of the fragment, with each scalar constant's name replaced by
`lk name` at its sort, and each bound variable by its de Bruijn index in the
binders `ns` it is under, innermost first. -/
def decode (lk : native_String → Nat) (ns : List (native_String × SmtType)) : SmtTerm → Option RT
  | .Var s T => (ns.findIdx? (· == (s, T))).map .bvar
  | .exists s T body => match Srt.ofTy T with
    | some σ => (decode lk ((s, T) :: ns) body).map (.ex σ)
    | none => none
  | .Boolean b => some (.bool b)
  | .Numeral z => some (.num z)
  | .Rational q => some (.rat q)
  | .UConst s T => match Srt.ofTy T with
    | some σ => some (.var σ (lk s))
    | none => match T with
      | .FunType A B => some (.fn s A B)
      | _ => none
  | .Apply f x => (decode lk ns f).bind fun a => (decode lk ns x).map (.apply a)
  | .not x => (decode lk ns x).map .not
  | .and x y => (decode lk ns x).bind fun a => (decode lk ns y).map (.and a)
  | .or x y => (decode lk ns x).bind fun a => (decode lk ns y).map (.or a)
  | .imp x y => (decode lk ns x).bind fun a => (decode lk ns y).map (.imp a)
  | .xor x y => (decode lk ns x).bind fun a => (decode lk ns y).map (.xor a)
  | .eq x y => (decode lk ns x).bind fun a => (decode lk ns y).map (.eq a)
  | .ite c x y => (decode lk ns c).bind fun a => (decode lk ns x).bind fun b =>
    (decode lk ns y).map (.ite a b)
  | .plus x y => (decode lk ns x).bind fun a => (decode lk ns y).map (.plus a)
  | .neg x y => (decode lk ns x).bind fun a => (decode lk ns y).map (.neg a)
  | .mult x y => (decode lk ns x).bind fun a => (decode lk ns y).map (.mult a)
  | .uneg x => (decode lk ns x).map .uneg
  | .lt x y => (decode lk ns x).bind fun a => (decode lk ns y).map (.lt a)
  | .leq x y => (decode lk ns x).bind fun a => (decode lk ns y).map (.leq a)
  | .gt x y => (decode lk ns x).bind fun a => (decode lk ns y).map (.gt a)
  | .geq x y => (decode lk ns x).bind fun a => (decode lk ns y).map (.geq a)
  | .to_real x => (decode lk ns x).map .toReal
  | _ => none

/-- The bound variables of an environment are those of the binders `ns`,
valued by `bv`. -/
def BindsAs (ρ : Env) (ns : List (native_String × SmtType)) (bv : List Scalar) : Prop :=
  ∀ s T, ρ.v s T = (ns.findIdx? (· == (s, T))).bind (bv[·]?)

theorem BindsAs.bind {ρ : Env} {ns : List (native_String × SmtType)} {bv : List Scalar}
    (h : BindsAs ρ ns bv) (s : native_String) (σ : Srt) (x : σ.carrier) (hx : σ.inDom ρ.dom x) :
    BindsAs (ρ.bind s σ x hx) ((s, σ.ty) :: ns) (Scalar.mk σ x :: bv) := by
  intro n T
  by_cases e : n = s ∧ T = σ.ty
  · obtain ⟨rfl, rfl⟩ := e; simp [Env.bind, List.findIdx?_cons]
  · have : ((s, σ.ty) == (n, T)) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]; tauto
    simp only [Env.bind, List.findIdx?_cons, e, ↓reduceIte, this]
    rw [h n T]
    simp [Option.bind_map]

theorem decode_sound (lk : native_String → Nat) (v : (s : Srt) → Nat → s.carrier)
    (vfn : native_String → List Scalar → (s : Srt) → s.carrier)
    (ns : List (native_String × SmtType)) (t : SmtTerm) :
    ∀ (ρ : Env) (bv : List Scalar) (r : RT), (∀ σ s, ρ.c σ s = v σ (lk s)) → ρ.f = vfn →
      BindsAs ρ ns bv → decode lk ns t = some r → nEval ρ t = r.eval v vfn ρ.dom bv := by
  fun_induction decode lk ns t <;> intro ρ bv r hc hf hb h <;>
    simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq] at h
  -- a bound variable
  · obtain ⟨i, hi, rfl⟩ := h
    simp only [nEval, RT.eval, hb _ _, hi, Option.bind_some]
  -- `∃`
  · rename_i s T body σ hσ ih
    obtain ⟨rb, hrb, rfl⟩ := h
    obtain rfl := Srt.ty_of_ofTy hσ
    have e : ∀ x (hx : σ.inDom ρ.dom x),
        nEval (ρ.bind s σ x hx) body = rb.eval v vfn ρ.dom (Scalar.mk σ x :: bv) :=
      fun x hx => ih _ _ _ hc hf (hb.bind s σ x hx) hrb
    simp only [nEval, hσ, RT.eval]
    have h1 : (∀ x (hx : σ.inDom ρ.dom x), ∃ b, nEval (ρ.bind s σ x hx) body = some (.sc (.bool b))) ↔
        ∀ x (_ : σ.inDom ρ.dom x), ∃ b,
          rb.eval v vfn ρ.dom (Scalar.mk σ x :: bv) = some (.sc (.bool b)) := by
      simp only [e]
    have h2 : (∃ x, ∃ hx : σ.inDom ρ.dom x, nEval (ρ.bind s σ x hx) body = some (.sc (.bool true))) ↔
        ∃ x, ∃ _ : σ.inDom ρ.dom x,
          rb.eval v vfn ρ.dom (Scalar.mk σ x :: bv) = some (.sc (.bool true)) := by
      simp only [e]
    by_cases hp : ∀ x (hx : σ.inDom ρ.dom x), ∃ b, nEval (ρ.bind s σ x hx) body = some (.sc (.bool b))
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true (h1.1 hp))]
      simp only [Option.some.injEq, FVal.sc.injEq, Scalar.bool.injEq, decide_eq_decide]
      exact h2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hp), ite_eq_right_of_eq_false _ _ (eq_false (mt h1.2 hp))]
  all_goals first
    | (subst h; simp [nEval, RT.eval, valOf, *])
    | (obtain ⟨a, ha, rfl⟩ := h; rename_i ihx; simp only [nEval, RT.eval]
       rw [ihx _ _ _ hc hf hb ha]; rfl)
    | (obtain ⟨a, ha, b, hb', rfl⟩ := h; rename_i ihx ihy; simp only [nEval, RT.eval]
       rw [ihx _ _ _ hc hf hb ha, ihy _ _ _ hc hf hb hb']; subst hf; rfl)
    | (obtain ⟨a, ha, b, hb', c, hc', rfl⟩ := h; rename_i ihx ihy ihz; simp only [nEval, RT.eval]
       rw [ihx _ _ _ hc hf hb ha, ihy _ _ _ hc hf hb hb', ihz _ _ _ hc hf hb hc']; rfl)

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
  (vfn : native_String → List Scalar → (s : Srt) → s.carrier) (dom : Nat → Set ℝ)
  (bv : List Scalar)

theorem RT.eval_of_conjs (r : RT)
    (h : ∀ c ∈ r.conjs, c.eval v vfn dom bv = some (.sc (.bool true))) :
    r.eval v vfn dom bv = some (.sc (.bool true)) := by
  induction r with
  | and x y ihx ihy =>
    simp only [RT.conjs, List.mem_append] at h
    simp only [RT.eval, ihx (fun c hc => h c (.inl hc)), ihy (fun c hc => h c (.inr hc))]; rfl
  | bool b => cases b <;> simp_all [RT.conjs, RT.eval]
  | _ => exact h _ (by simp [RT.conjs])

theorem RT.conjs_of_eval (r : RT) (h : r.eval v vfn dom bv = some (.sc (.bool true))) :
    ∀ c ∈ r.conjs, c.eval v vfn dom bv = some (.sc (.bool true)) := by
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
  | _, .bvar _ i => .bvar i
  | _, .all s body => .not (.ex s.srt (.not body.toRT))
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

mutual
/-- No bound variable of sort `ℝ`. -/
def Tm.noReal : {s : GS} → Tm s → Bool
  | _, .bvar s _ => s != .num .real
  | _, .atom _ _ | _, .tt | _, .ff | _, .num _ _ => true
  | _, .all _ f | _, .not f | _, .neg _ f => f.noReal
  | _, .toReal a => a.noReal
  | _, .and f g | _, .or f g | _, .imp f g | _, .iff f g => f.noReal && g.noReal
  | _, .eq _ a b | _, .lt _ a b | _, .le _ a b => a.noReal && b.noReal
  | _, .ueq _ a b => a.noReal && b.noReal
  | _, .add _ a b | _, .sub _ a b | _, .mul _ a b => a.noReal && b.noReal
  | _, .app _ _ args => args.noReal

def Args.noReal : Args → Bool
  | .nil => true
  | .cons _ a rest => a.noReal && rest.noReal
end

variable (lkF : native_String → Nat)

mutual
/-- A term without binders, under binders of sorts `Γ`: every bound variable is
one of them, at its sort; every function symbol has arguments, and its name
reads back to it; a function into an uninterpreted sort takes no bound real. -/
def Tm.okQ (Γ : List GS) : {s : GS} → Tm s → Bool
  | _, .atom _ _ | _, .tt | _, .ff | _, .num _ _ => true
  | _, .bvar s i => Γ[i]? == some s
  | _, .all _ _ => false
  | _, .not f | _, .neg _ f => f.okQ Γ
  | _, .toReal a => a.okQ Γ
  | _, .and f g | _, .or f g | _, .imp f g | _, .iff f g => f.okQ Γ && g.okQ Γ
  | _, .eq _ a b | _, .lt _ a b | _, .le _ a b => a.okQ Γ && b.okQ Γ
  | _, .ueq _ a b => a.okQ Γ && b.okQ Γ
  | _, .add _ a b | _, .sub _ a b | _, .mul _ a b => a.okQ Γ && b.okQ Γ
  | _, .app f s args => lkF (nm f) == f && !args.isNil && args.okQ Γ && (!s.isU || args.noReal)

def Args.okQ (Γ : List GS) : Args → Bool
  | .nil => true
  | .cons _ a rest => a.okQ Γ && rest.okQ Γ
end

/-- A formula whose producer encoding is sound at polarity `pol` (`true`:
the formula implies its encoding; `false`: its encoding implies it).
A universal over an uninterpreted sort is sound at positive polarity only:
the solver's domain of that sort is the values the goal's terms reach. -/
def Tm.okF (Γ : List GS) (pol : Bool) : Tm .prop → Bool
  | .not f => f.okF Γ (!pol)
  | .and f g => f.okF Γ pol && g.okF Γ pol
  | .or f g => f.okF Γ pol && g.okF Γ pol
  | .imp f g => f.okF Γ (!pol) && g.okF Γ pol
  | .iff f g => f.okF Γ true && f.okF Γ false && g.okF Γ true && g.okF Γ false
  | .all s body => (pol || !s.isU) && body.okF (s :: Γ) pol
  | f => f.okQ nm lkF Γ

end

/-! ## Uninterpreted sorts, as reals

A value of uninterpreted sort `j` is, for the producers, a real (Logos's
`UValue j r`), and a quantifier over sort `j` ranges over the reals of the
model's domain of `j`. A Lean type may be larger than the reals, so the domain
is chosen: the values the goal's terms reach, the bound variables ranging over
the domain itself. These are countably many, as long as no bound real flows
into a function into an uninterpreted sort, which `okQ` checks; they are coded
injectively by naturals, starting at `0` as Logos requires. -/

/-- The values of sort `j` that a goal term without bound reals denotes, its
bound variables of uninterpreted sorts valued in `domN n`. -/
def Val.domN (V : Val) : Nat → (j : Nat) → Set (Box (V.U j))
  | 0, _ => ∅
  | n + 1, j => {x | ∃ (t : Tm (.usort j)) (E : List (GVal V.U)), t.noReal = true ∧
      (∀ k y, GVal.u k y ∈ E → y ∈ V.domN n k) ∧ t.denote V E = x}

def Val.dom (V : Val) (j : Nat) : Set (Box (V.U j)) := ⋃ n, V.domN n j

theorem Val.domN_succ (V : Val) : ∀ n j, V.domN n j ⊆ V.domN (n + 1) j
  | 0, _ => fun _ h => absurd h (Set.notMem_empty _)
  | n + 1, j => by
    rintro x ⟨t, E, ht, hE, rfl⟩
    exact ⟨t, E, ht, fun k y hy => V.domN_succ n k (hE k y hy), rfl⟩

theorem Val.domN_mono (V : Val) {n m : Nat} (h : n ≤ m) (j : Nat) : V.domN n j ⊆ V.domN m j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (V.domN_succ _ j)

/-- Two bound values that agree at every sort but the reals. -/
def GVal.agree (d : (j : Nat) → Box (U j)) (g h : GVal U) : Prop :=
  ∀ s : GS, s ≠ .num .real → GVal.as d s g = GVal.as d s h

theorem GVal.agree_refl (d : (j : Nat) → Box (U j)) (g : GVal U) : GVal.agree d g g := fun _ _ => rfl

set_option linter.unusedSimpArgs false in
mutual
/-- Without bound reals, a term's meaning ignores the reals the environment holds. -/
theorem Tm.denote_agree (V : Val) : ∀ {s : GS} (t : Tm s) (E E' : List (GVal V.U)),
    t.noReal = true → List.Forall₂ (GVal.agree V.ud) E E' → t.denote V E = t.denote V E'
  | _, .bvar s i, E, E', h, hE => by
    simp only [Tm.noReal, bne_iff_ne, ne_eq] at h
    simp only [Tm.denote]
    induction hE generalizing i with
    | nil => rfl
    | cons hg _ ih => cases i with
      | zero => exact hg s h
      | succ i => exact ih i
  | _, .all s body, E, E', h, hE => by
    simp only [Tm.noReal] at h
    refine ULift.ext (propext ?_)
    rw [Tm.denote_all, Tm.denote_all]
    exact forall_congr' fun x =>
      by rw [Tm.denote_agree V body _ _ h (.cons (GVal.agree_refl _ _) hE)]
  | _, .atom _ _, _, _, _, _ | _, .tt, _, _, _, _ | _, .ff, _, _, _, _
  | _, .num _ _, _, _, _, _ => rfl
  | _, .not f, E, E', h, hE => by
    simp only [Tm.noReal] at h; simp only [Tm.denote, Tm.denote_agree V f E E' h hE]
  | _, .neg _ f, E, E', h, hE => by
    simp only [Tm.noReal] at h; simp only [Tm.denote, Tm.denote_agree V f E E' h hE]
  | _, .toReal f, E, E', h, hE => by
    simp only [Tm.noReal] at h; simp only [Tm.denote, Tm.denote_agree V f E E' h hE]
  | _, .and f g, E, E', h, hE | _, .or f g, E, E', h, hE | _, .imp f g, E, E', h, hE
  | _, .iff f g, E, E', h, hE => by
    simp only [Tm.noReal, Bool.and_eq_true] at h
    simp only [Tm.denote, Tm.denote_agree V f E E' h.1 hE, Tm.denote_agree V g E E' h.2 hE]
  | _, .eq _ f g, E, E', h, hE | _, .lt _ f g, E, E', h, hE | _, .le _ f g, E, E', h, hE
  | _, .ueq _ f g, E, E', h, hE | _, .add _ f g, E, E', h, hE | _, .sub _ f g, E, E', h, hE
  | _, .mul _ f g, E, E', h, hE => by
    simp only [Tm.noReal, Bool.and_eq_true] at h
    simp only [Tm.denote, Tm.denote_agree V f E E' h.1 hE, Tm.denote_agree V g E E' h.2 hE]
  | _, .app f s args, E, E', h, hE => by
    simp only [Tm.noReal] at h
    simp only [Tm.denote, Args.denote_agree V args E E' h hE]
termination_by _ t _ _ _ _ => sizeOf t

theorem Args.denote_agree (V : Val) : ∀ (args : Args) (E E' : List (GVal V.U)),
    args.noReal = true → List.Forall₂ (GVal.agree V.ud) E E' → args.denote V E = args.denote V E'
  | .nil, _, _, _, _ => rfl
  | .cons s a rest, E, E', h, hE => by
    simp only [Args.noReal, Bool.and_eq_true] at h
    simp only [Args.denote, Tm.denote_agree V a E E' h.1 hE, Args.denote_agree V rest E E' h.2 hE]
termination_by args _ _ _ _ => sizeOf args
end

/-- A bound value from a countable stock: a Boolean, an integer, or a value of
`domN n`. -/
def Val.ofStock (V : Val) (n : Nat) : Bool ⊕ Int ⊕ (Σ k, V.domN n k) → GVal V.U
  | .inl b => .prop (b = true)
  | .inr (.inl z) => .int z
  | .inr (.inr ⟨k, y⟩) => .u k y.1

open Classical in
/-- A bound value as stock, agreeing with it but at the reals. -/
noncomputable def Val.toStock (V : Val) (n : Nat) (g : GVal V.U)
    (hg : ∀ k y, g = GVal.u k y → y ∈ V.domN n k) : Bool ⊕ Int ⊕ (Σ k, V.domN n k) :=
  match g, hg with
  | .prop p, _ => .inl (decide p)
  | .int z, _ => .inr (.inl z)
  | .real _, _ => .inl false
  | .u k y, hg => .inr (.inr ⟨k, y, hg k y rfl⟩)

theorem Val.toStock_agree (V : Val) (n : Nat) (g : GVal V.U) hg :
    GVal.agree V.ud g (V.ofStock n (V.toStock n g hg)) := by
  intro s hs
  cases g <;> cases s <;> (try rename_i n; cases n) <;>
    simp_all [Val.toStock, Val.ofStock, GVal.as, GVal.toProp, GVal.toInt, GVal.toU]

theorem Val.domN_countable (V : Val) : ∀ n j, (V.domN n j).Countable
  | 0, _ => Set.countable_empty
  | n + 1, j => by
    have : ∀ k, Countable (V.domN n k) := fun k => (V.domN_countable n k).to_subtype
    refine (Set.countable_range
      (fun p : Tm (.usort j) × List (Bool ⊕ Int ⊕ (Σ k, V.domN n k)) =>
        p.1.denote V (p.2.map (V.ofStock n)))).mono ?_
    rintro x ⟨t, E, ht, hE, rfl⟩
    refine ⟨(t, E.attach.map fun g => V.toStock n g.1 (fun k y e => hE k y (e ▸ g.2))), ?_⟩
    dsimp only
    apply Tm.denote_agree V t _ _ ht
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_attach]
    intro s hs; exact (V.toStock_agree n _ _ s hs).symm

theorem Val.dom_countable (V : Val) (j : Nat) : (V.dom j).Countable :=
  Set.countable_iUnion fun n => V.domN_countable n j

theorem Tm.mem_dom (V : Val) {j : Nat} (t : Tm (.usort j)) (E : List (GVal V.U))
    (ht : t.noReal = true) (hE : ∀ k y, GVal.u k y ∈ E → y ∈ V.dom k) : t.denote V E ∈ V.dom j := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ k y, GVal.u k y ∈ E → y ∈ V.domN n k := by
    clear ht
    induction E with
    | nil => exact ⟨0, by simp⟩
    | cons g E ih =>
      obtain ⟨n, hn⟩ := ih (fun k y hy => hE k y (List.mem_cons_of_mem _ hy))
      cases g with
      | u k0 y0 =>
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (hE k0 y0 (List.mem_cons_self ..))
        refine ⟨max n m, fun k y hy => ?_⟩
        rcases List.mem_cons.1 hy with e | e
        · cases e; exact V.domN_mono (le_max_right _ _) _ hm
        · exact V.domN_mono (le_max_left _ _) _ (hn k y e)
      | _ =>
        refine ⟨n, fun k y hy => ?_⟩
        rcases List.mem_cons.1 hy with e | e
        · cases e
        · exact hn k y e
  exact Set.mem_iUnion.2 ⟨n + 1, t, E, ht, hn, rfl⟩

theorem Val.dom_nonempty (V : Val) (j : Nat) : (V.dom j).Nonempty :=
  ⟨_, Tm.mem_dom V (Tm.atom (.usort j) 0) [] rfl (by simp)⟩

instance (V : Val) (j : Nat) : Countable (V.dom j) := (V.dom_countable j).to_subtype

noncomputable def Val.code0 (V : Val) (j : Nat) : V.dom j → ℕ :=
  Classical.choose (exists_injective_nat (V.dom j))

/-- An injective code, starting at `0`. -/
noncomputable def Val.code (V : Val) (j : Nat) (x : V.dom j) : ℕ :=
  V.code0 j x - sInf (Set.range (V.code0 j))

theorem Val.code_inj (V : Val) (j : Nat) : Function.Injective (V.code j) := by
  intro x y h
  have hx := Nat.sInf_le (Set.mem_range_self (f := V.code0 j) x)
  have hy := Nat.sInf_le (Set.mem_range_self (f := V.code0 j) y)
  simp only [Val.code] at h
  exact Classical.choose_spec (exists_injective_nat (V.dom j)) (show V.code0 j x = V.code0 j y by omega)

theorem Val.code_zero (V : Val) (j : Nat) : ∃ x, V.code j x = 0 := by
  obtain ⟨y, hy⟩ := V.dom_nonempty j
  obtain ⟨x, hx⟩ := Nat.sInf_mem (Set.range_nonempty (f := V.code0 j) (h := ⟨⟨y, hy⟩⟩))
  exact ⟨x, by simp [Val.code, hx]⟩

open Classical in
/-- A value of sort `j` as a real: injective on the domain, `0` off it. -/
noncomputable def Val.enc (V : Val) (j : Nat) (x : Box (V.U j)) : ℝ :=
  if h : x ∈ V.dom j then (V.code j ⟨x, h⟩ : ℝ) else 0

theorem Val.enc_inj (V : Val) {j : Nat} {x y : Box (V.U j)} (hx : x ∈ V.dom j) (hy : y ∈ V.dom j)
    (h : V.enc j x = V.enc j y) : x = y := by
  simp only [Val.enc, hx, hy, dite_true, Nat.cast_inj] at h
  exact congrArg Subtype.val (V.code_inj j h)

open Classical in
/-- A real as a value of sort `j`: the inverse of `enc` on its domain. -/
noncomputable def Val.dec (V : Val) (j : Nat) (r : ℝ) : Box (V.U j) :=
  if h : ∃ x ∈ V.dom j, V.enc j x = r then Classical.choose h else V.ud j

theorem Val.dec_enc (V : Val) {j : Nat} {x : Box (V.U j)} (hx : x ∈ V.dom j) :
    V.dec j (V.enc j x) = x := by
  have h : ∃ y ∈ V.dom j, V.enc j y = V.enc j x := ⟨x, hx, rfl⟩
  simp only [Val.dec, h, ↓reduceDIte]
  obtain ⟨hy, he⟩ := Classical.choose_spec h
  exact V.enc_inj hy hx he

/-- The model's domain of each uninterpreted sort. -/
noncomputable def Val.sdom (V : Val) (j : Nat) : Set ℝ := V.enc j '' V.dom j

theorem Val.enc_mem (V : Val) (j : Nat) (x : Box (V.U j)) : V.enc j x ∈ V.sdom j := by
  by_cases h : x ∈ V.dom j
  · exact ⟨x, h, rfl⟩
  · obtain ⟨y, hy⟩ := V.code_zero j
    refine ⟨y.1, y.2, ?_⟩
    simp [Val.enc, y.2, h, hy]

theorem Val.sdom_wf (V : Val) : usort_dom_wf V.sdom := by
  intro j
  obtain ⟨y, hy⟩ := V.code_zero j
  refine ⟨⟨y.1, y.2, by simp [Val.enc, y.2, hy]⟩, fun hinf n => ?_⟩
  have hsub : V.sdom j ⊆ Nat.cast '' {k : ℕ | (k : ℝ) ∈ V.sdom j} := by
    rintro r ⟨x, hx, rfl⟩
    have e : V.enc j x = (V.code j ⟨x, hx⟩ : ℝ) := by simp [Val.enc, hx]
    exact ⟨V.code j ⟨x, hx⟩, by show ((V.code j ⟨x, hx⟩ : ℕ) : ℝ) ∈ V.sdom j; rw [← e]; exact ⟨x, hx, rfl⟩, e.symm⟩
  have hT : {k : ℕ | (k : ℝ) ∈ V.sdom j}.Infinite := fun hfin => hinf ((hfin.image _).subset hsub)
  obtain ⟨k, hk, hnk⟩ := hT.exists_gt n
  exact ⟨k, hk, by rw [Nat.abs_cast]; exact_mod_cast hnk.le⟩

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
  | .prop, p => .bool (decide p.down)
  | .num .int, z => .int z.down
  | .num .real, r => .real r.down
  | .usort j, x => .usort j (V.enc j x)

/-- A goal value in the domain of its sort. -/
def GS.inD (V : Val) : (s : GS) → s.carrier V.U → Prop
  | .usort j, x => x ∈ V.dom j
  | _, _ => True

theorem GS.toG_enc (V : Val) (s : GS) (y : s.carrier V.U) (h : GS.inD V s y) :
    V.toG (GS.enc V s y) = GVal.of s y := by
  cases s with
  | prop => simp [GS.enc, Val.toG, GVal.of]
  | num n => cases n <;> rfl
  | usort j => simp only [GS.enc, Val.toG, GVal.of, V.dec_enc h]

/-- The scalars a producer's quantifier ranges over are the encodings of goal
values in the domain. -/
theorem GS.enc_onto (V : Val) (s : GS) (x : s.srt.carrier) (hx : s.srt.inDom V.sdom x) :
    ∃ y, GS.inD V s y ∧ Scalar.mk s.srt x = GS.enc V s y := by
  cases s with
  | prop => exact ⟨⟨x = true⟩, trivial, by cases x <;> simp [GS.enc, Scalar.mk, GS.srt]⟩
  | num n => cases n <;> exact ⟨⟨x⟩, trivial, rfl⟩
  | usort j =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, hy, rfl⟩

theorem GS.enc_into (V : Val) (s : GS) (y : s.carrier V.U) :
    ∃ x, ∃ _ : s.srt.inDom V.sdom x, Scalar.mk s.srt x = GS.enc V s y := by
  classical
  cases s with
  | prop => exact ⟨decide y.down, trivial, rfl⟩
  | num n => cases n <;> exact ⟨y.down, trivial, rfl⟩
  | usort j => exact ⟨V.enc j y, V.enc_mem j y, rfl⟩

open Classical in
/-- The goal's atoms, at each producer sort. -/
noncomputable def Val.atoms (V : Val) : (s : Srt) → Nat → s.carrier
  | .bool, i => decide (V.atom .prop i).down
  | .int, i => (V.atom (.num .int) i).down
  | .real, i => (V.atom (.num .real) i).down
  | .usort j, i => V.enc j (V.atom (.usort j) i)

open Classical in
/-- The goal's function symbols, at each producer sort, under the producers'
names read back by `lkF`. -/
noncomputable def Val.funs (V : Val) (lkF : native_String → Nat) :
    native_String → List Scalar → (s : Srt) → s.carrier
  | s, l, .bool => decide (V.fn (lkF s) .prop (l.map V.toG)).down
  | s, l, .int => (V.fn (lkF s) (.num .int) (l.map V.toG)).down
  | s, l, .real => (V.fn (lkF s) (.num .real) (l.map V.toG)).down
  | s, l, .usort j => V.enc j (V.fn (lkF s) (.usort j) (l.map V.toG))

/-- The producers' model of the goal's assignment. -/
noncomputable def Val.env (V : Val) (lk lkF : native_String → Nat) : Env where
  c σ s := V.atoms σ (lk s)
  f := V.funs lkF
  v _ _ := none
  dom := V.sdom
  dom_wf := V.sdom_wf
  c_dom σ s := by cases σ <;> simp [Srt.inDom, Val.atoms, Val.enc_mem]
  f_dom n l σ := by cases σ <;> simp [Srt.inDom, Val.funs, Val.enc_mem]
  v_dom _ _ _ h := by simp at h

/-- The arguments, as the producers' scalars. -/
noncomputable def Args.encs (V : Val) (E : List (GVal V.U)) : Args → List Scalar
  | .nil => []
  | .cons s a rest => GS.enc V s (a.denote V E) :: rest.encs V E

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

/-! ## The encoding is the meaning -/

/-- The producers' values of the bound variables are encodings of goal values
in the domains, at the binders' sorts. -/
def EnvOk (V : Val) (Γ : List GS) (bv : List Scalar) : Prop :=
  List.Forall₂ (fun s x => ∃ y, GS.inD V s y ∧ x = GS.enc V s y) Γ bv

theorem EnvOk.get {V : Val} {Γ : List GS} {bv : List Scalar} (h : EnvOk V Γ bv) {i : Nat}
    {s : GS} (hi : Γ[i]? = some s) :
    ∃ y, GS.inD V s y ∧ bv[i]? = some (GS.enc V s y) ∧
      (bv.map V.toG).getD i default = GVal.of s y := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hx _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, hy, rfl, by simp [GS.toG_enc V _ y hy]⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      obtain ⟨y, hy, h1, h2⟩ := ih hi
      exact ⟨y, hy, by simpa using h1, by simpa using h2⟩

theorem EnvOk.mem_dom {V : Val} : ∀ {Γ : List GS} {bv : List Scalar}, EnvOk V Γ bv →
    ∀ k y, GVal.u k y ∈ bv.map V.toG → y ∈ V.dom k
  | [], [], .nil => by simp
  | s :: _, _ :: _, .cons hx h => by
    intro k y hy
    rcases List.mem_cons.1 hy with e | e
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [GS.toG_enc V s z hz] at e
      cases s with
      | usort j => cases e; exact hz
      | prop => cases e
      | num n => cases n <;> cases e
    · exact EnvOk.mem_dom h k y e

theorem EnvOk.cons {V : Val} {Γ : List GS} {bv : List Scalar} (h : EnvOk V Γ bv) (s : GS)
    (y : s.carrier V.U) (hy : GS.inD V s y) : EnvOk V (s :: Γ) (GS.enc V s y :: bv) :=
  List.Forall₂.cons ⟨y, hy, rfl⟩ h

section
variable (nm : Nat → native_String) (lkF : native_String → Nat) (V : Val)

theorem Args.ty_fun (args : Args) (B : SmtType) (h : args.isNil = false) :
    ∃ A B', args.ty B = .FunType A B' := by
  cases args with
  | nil => simp [Args.isNil] at h
  | cons s a rest => exact ⟨_, _, rfl⟩

/-- A term of an uninterpreted sort that passes `okQ` has no bound real. -/
theorem Tm.noReal_of_okQ {Γ : List GS} {j : Nat} (t : Tm (.usort j)) (h : t.okQ nm lkF Γ = true) :
    t.noReal = true := by
  cases t with
  | atom => rfl
  | bvar s i => simp [Tm.noReal]
  | app f s args =>
    simp only [Tm.okQ, Bool.and_eq_true, GS.isU, Bool.not_true, Bool.false_or] at h
    simpa [Tm.noReal] using h.2

/-- Arguments' encodings decode back to their meanings. -/
theorem Args.encs_toG {Γ : List GS} {bv : List Scalar} (hbv : EnvOk V Γ bv) :
    (args : Args) → args.okQ nm lkF Γ = true →
      (args.encs V (bv.map V.toG)).map V.toG = args.denote V (bv.map V.toG)
  | .nil, _ => rfl
  | .cons s a rest, h => by
    simp only [Args.okQ, Bool.and_eq_true] at h
    have hd : GS.inD V s (a.denote V (bv.map V.toG)) := by
      cases s with
      | usort j => exact Tm.mem_dom V a _ (Tm.noReal_of_okQ nm lkF a h.1) hbv.mem_dom
      | _ => trivial
    simp [Args.encs, Args.denote, GS.toG_enc V s _ hd, Args.encs_toG hbv rest h.2]

set_option linter.unusedSimpArgs false in
mutual
/-- **A term without binders encodes its meaning**, under bound variables
valued in the domains. -/
theorem Tm.toRT_eval {Γ : List GS} {bv : List Scalar} (hbv : EnvOk V Γ bv) :
    ∀ {s : GS} (t : Tm s), t.okQ nm lkF Γ = true →
    (t.toRT nm).eval V.atoms (V.funs lkF) V.sdom bv =
      some (.sc (GS.enc V s (t.denote V (bv.map V.toG))))
  | _, .atom s i, _ => by simp [Tm.toRT, RT.eval, Tm.denote, GS.mk_atoms]
  | _, .bvar s i, h => by
    simp only [Tm.okQ, beq_iff_eq] at h
    obtain ⟨y, _, h1, h2⟩ := hbv.get h
    simp only [Tm.toRT, RT.eval, Tm.denote, h1, h2, GVal.as_of, Option.map_some]
  | _, .all _ _, h => by simp [Tm.okQ] at h
  | _, .tt, _ => by simp only [Tm.toRT, RT.eval, GS.enc]; dec_finish
  | _, .ff, _ => by simp only [Tm.toRT, RT.eval, GS.enc]; dec_finish
  | _, .not f, h => by
    simp only [Tm.okQ] at h
    simp only [Tm.toRT, RT.eval, GS.enc, Tm.toRT_eval hbv f h]; dec_finish
  | _, .and f g, h => by
    simp only [Tm.okQ, Bool.and_eq_true] at h
    simp only [Tm.toRT, RT.eval, GS.enc, Tm.toRT_eval hbv f h.1, Tm.toRT_eval hbv g h.2]
    dec_finish
  | _, .or f g, h => by
    simp only [Tm.okQ, Bool.and_eq_true] at h
    simp only [Tm.toRT, RT.eval, GS.enc, Tm.toRT_eval hbv f h.1, Tm.toRT_eval hbv g h.2]
    dec_finish
  | _, .imp f g, h => by
    simp only [Tm.okQ, Bool.and_eq_true] at h
    simp only [Tm.toRT, RT.eval, GS.enc, Tm.toRT_eval hbv f h.1, Tm.toRT_eval hbv g h.2]
    dec_finish
  | _, .iff f g, h => by
    simp only [Tm.okQ, Bool.and_eq_true] at h
    simp only [Tm.toRT, RT.eval, GS.enc, Tm.toRT_eval hbv f h.1, Tm.toRT_eval hbv g h.2]
    dec_finish
  | _, .eq n a b, h => by
    simp only [Tm.okQ, Bool.and_eq_true] at h
    have ha := Tm.toRT_eval hbv a h.1
    have hb := Tm.toRT_eval hbv b h.2
    cases n <;> simp only [Tm.toRT, RT.eval, GS.enc, ha, hb] <;> dec_finish
  | _, .ueq j a b, h => by
    simp only [Tm.okQ, Bool.and_eq_true] at h
    have ha := Tm.toRT_eval hbv a h.1
    have hb := Tm.toRT_eval hbv b h.2
    have ma := Tm.mem_dom V a _ (Tm.noReal_of_okQ nm lkF a h.1) hbv.mem_dom
    have mb := Tm.mem_dom V b _ (Tm.noReal_of_okQ nm lkF b h.2) hbv.mem_dom
    simp only [Tm.toRT, RT.eval, GS.enc, ha, hb, Option.some.injEq, FVal.sc.injEq,
      Scalar.bool.injEq, native_veq, Tm.denote]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, SmtValue.UValue.injEq, true_and]
    classical
    constructor
    · intro e; exact decide_eq_true (congrArg Box.down (V.enc_inj ma mb e))
    · intro e
      have e' : a.denote V (bv.map V.toG) = b.denote V (bv.map V.toG) :=
        Box.down_inj.1 (of_decide_eq_true e)
      rw [e']
  | _, .lt n a b, h => by
    simp only [Tm.okQ, Bool.and_eq_true] at h
    have ha := Tm.toRT_eval hbv a h.1
    have hb := Tm.toRT_eval hbv b h.2
    cases n <;> simp only [Tm.toRT, RT.eval, GS.enc, ha, hb] <;> dec_finish
  | _, .le n a b, h => by
    simp only [Tm.okQ, Bool.and_eq_true] at h
    have ha := Tm.toRT_eval hbv a h.1
    have hb := Tm.toRT_eval hbv b h.2
    cases n <;> simp only [Tm.toRT, RT.eval, GS.enc, ha, hb] <;> dec_finish
  | _, .num n k, _ => by
    cases n <;> simp [Tm.toRT, NS.litRT, RT.eval, Tm.denote, GS.enc, NS.ofInt, native_rat_to_real]
  | _, .add n a b, h => by
    simp only [Tm.okQ, Bool.and_eq_true] at h
    have ha := Tm.toRT_eval hbv a h.1
    have hb := Tm.toRT_eval hbv b h.2
    cases n <;> simp [Tm.toRT, NS.litRT, RT.eval, Tm.denote, GS.enc, NS.add, ha, hb,
      native_rat_to_real, native_int_to_real, native_rplus, native_rneg, native_rmult, sub_eq_add_neg, ]
  | _, .sub n a b, h => by
    simp only [Tm.okQ, Bool.and_eq_true] at h
    have ha := Tm.toRT_eval hbv a h.1
    have hb := Tm.toRT_eval hbv b h.2
    cases n <;> simp [Tm.toRT, RT.eval, Tm.denote, GS.enc, NS.sub, ha, hb,
      native_rat_to_real, native_int_to_real, native_rplus, native_rneg, native_rmult, sub_eq_add_neg, ]
  | _, .mul n a b, h => by
    simp only [Tm.okQ, Bool.and_eq_true] at h
    have ha := Tm.toRT_eval hbv a h.1
    have hb := Tm.toRT_eval hbv b h.2
    cases n <;> simp [Tm.toRT, NS.litRT, RT.eval, Tm.denote, GS.enc, NS.mul, ha, hb,
      native_rat_to_real, native_int_to_real, native_rplus, native_rneg, native_rmult, sub_eq_add_neg, ]
  | _, .neg n a, h => by
    simp only [Tm.okQ] at h
    have ha := Tm.toRT_eval hbv a h
    cases n <;> simp [Tm.toRT, RT.eval, Tm.denote, GS.enc, NS.neg, ha,
      native_rat_to_real, native_int_to_real, native_rplus, native_rneg, native_rmult, sub_eq_add_neg, ]
  | _, .toReal a, h => by
    simp only [Tm.okQ] at h
    have ha := Tm.toRT_eval hbv a h
    simp [Tm.toRT, RT.eval, Tm.denote, GS.enc, ha, native_int_to_real]
  | _, .app f s args, h => by
    simp only [Tm.okQ, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hf, hnil⟩, hargs⟩, -⟩ := h
    obtain ⟨A, B', hty⟩ := Args.ty_fun args s.srt.ty hnil
    have hhead : (fnRT (nm f) (args.ty s.srt.ty)).eval V.atoms (V.funs lkF) V.sdom bv =
        valOf (V.funs lkF (nm f) []) (nm f) [] (args.ty s.srt.ty) := by
      rw [hty]; simp [fnRT, RT.eval, valOf, Srt.ofTy]
    have := Args.toRT_eval hbv args _ (nm f) [] s.srt.ty hargs hhead
    rw [Tm.toRT, this]
    simp only [List.nil_append, valOf, GS.ofTy_srt, GS.mk_funs, Args.encs_toG nm lkF V hbv args hargs,
      hf, Tm.denote]
termination_by _ t _ => sizeOf t

theorem Args.toRT_eval {Γ : List GS} {bv : List Scalar} (hbv : EnvOk V Γ bv) :
    ∀ (args : Args) (g : RT) (name : native_String) (pre : List Scalar)
    (B : SmtType), args.okQ nm lkF Γ = true →
    g.eval V.atoms (V.funs lkF) V.sdom bv = valOf (V.funs lkF name pre) name pre (args.ty B) →
    (args.toRT nm g).eval V.atoms (V.funs lkF) V.sdom bv =
      valOf (V.funs lkF name (pre ++ args.encs V (bv.map V.toG))) name
        (pre ++ args.encs V (bv.map V.toG)) B
  | .nil, g, name, pre, B, _, hg => by simpa [Args.toRT, Args.encs, Args.ty] using hg
  | .cons s a rest, g, name, pre, B, h, hg => by
    simp only [Args.okQ, Bool.and_eq_true] at h
    have ha := Tm.toRT_eval hbv a h.1
    have hg' : g.eval V.atoms (V.funs lkF) V.sdom bv = some (.fn name pre s.srt.ty (rest.ty B)) := by
      rw [hg]; simp [Args.ty, valOf, Srt.ofTy]
    have hstep : (RT.apply g (a.toRT nm)).eval V.atoms (V.funs lkF) V.sdom bv =
        valOf (V.funs lkF name (pre ++ [GS.enc V s (a.denote V (bv.map V.toG))])) name
          (pre ++ [GS.enc V s (a.denote V (bv.map V.toG))]) (rest.ty B) := by
      simp [RT.eval, hg', ha, argOf, GS.enc_srt, GS.ofTy_srt]
    have := Args.toRT_eval hbv rest _ name _ B h.2 hstep
    simpa [Args.toRT, Args.encs, List.append_assoc] using this
termination_by args _ _ _ _ _ _ => sizeOf args
end

theorem RT.eval_ex (v : (s : Srt) → Nat → s.carrier)
    (vfn : native_String → List Scalar → (s : Srt) → s.carrier) (dom : Nat → Set ℝ)
    (bv : List Scalar) (σ : Srt) (body : RT)
    (h : ∀ x (_ : σ.inDom dom x), ∃ b, body.eval v vfn dom (Scalar.mk σ x :: bv) = some (.sc (.bool b))) :
    ∃ d, (RT.ex σ body).eval v vfn dom bv = some (.sc (.bool d)) ∧
      (d = true ↔ ∃ x, ∃ _ : σ.inDom dom x,
        body.eval v vfn dom (Scalar.mk σ x :: bv) = some (.sc (.bool true))) := by
  refine ⟨_, ?_, @decide_eq_true_iff _ (Classical.propDecidable _)⟩
  rw [RT.eval, ite_eq_left_of_eq_true _ _ (eq_true h)]

theorem RT.eval_not (v : (s : Srt) → Nat → s.carrier)
    (vfn : native_String → List Scalar → (s : Srt) → s.carrier) (dom : Nat → Set ℝ)
    (bv : List Scalar) (x : RT) (b : Bool) (h : x.eval v vfn dom bv = some (.sc (.bool b))) :
    (RT.not x).eval v vfn dom bv = some (.sc (.bool !b)) := by
  simp [RT.eval, h]

/-- A formula without binders: its encoding is exact. -/
theorem Tm.toRT_polQ (f : Tm .prop) (pol : Bool) {Γ : List GS} {bv : List Scalar}
    (hbv : EnvOk V Γ bv) (h : f.okQ nm lkF Γ = true) :
    ∃ b, (f.toRT nm).eval V.atoms (V.funs lkF) V.sdom bv = some (.sc (.bool b)) ∧
      (pol = true → (f.denote V (bv.map V.toG)).down → b = true) ∧
      (pol = false → b = true → (f.denote V (bv.map V.toG)).down) := by
  have e := Tm.toRT_eval nm lkF V hbv f h
  refine ⟨_, e, ?_, ?_⟩ <;> · intro _; simp

/-- **A formula's encoding follows from it** (polarity `true`) **or implies
it** (polarity `false`), under bound variables valued in the domains. -/
theorem Tm.toRT_pol : ∀ (f : Tm .prop) (pol : Bool) {Γ : List GS} {bv : List Scalar},
    EnvOk V Γ bv → f.okF nm lkF Γ pol = true →
    ∃ b, (f.toRT nm).eval V.atoms (V.funs lkF) V.sdom bv = some (.sc (.bool b)) ∧
      (pol = true → (f.denote V (bv.map V.toG)).down → b = true) ∧
      (pol = false → b = true → (f.denote V (bv.map V.toG)).down)
  | .not f, pol, Γ, bv, hbv, h => by
    simp only [Tm.okF] at h
    obtain ⟨b, hb, h1, h2⟩ := Tm.toRT_pol f (!pol) hbv h
    refine ⟨!b, by simp [Tm.toRT, RT.eval, hb], ?_, ?_⟩
    · rintro rfl hn; cases b
      · rfl
      · exact absurd (h2 rfl rfl) hn
    · rintro rfl hb' hf; cases b
      · exact absurd (h1 rfl hf) (by simp)
      · simp at hb'
  | .and f g, pol, Γ, bv, hbv, h => by
    simp only [Tm.okF, Bool.and_eq_true] at h
    obtain ⟨b, hb, h1, h2⟩ := Tm.toRT_pol f pol hbv h.1
    obtain ⟨c, hc, k1, k2⟩ := Tm.toRT_pol g pol hbv h.2
    refine ⟨b && c, by simp [Tm.toRT, RT.eval, hb, hc], ?_, ?_⟩
    · rintro rfl ⟨hf, hg⟩; simp [h1 rfl hf, k1 rfl hg]
    · rintro rfl e; simp only [Bool.and_eq_true] at e; exact ⟨h2 rfl e.1, k2 rfl e.2⟩
  | .or f g, pol, Γ, bv, hbv, h => by
    simp only [Tm.okF, Bool.and_eq_true] at h
    obtain ⟨b, hb, h1, h2⟩ := Tm.toRT_pol f pol hbv h.1
    obtain ⟨c, hc, k1, k2⟩ := Tm.toRT_pol g pol hbv h.2
    refine ⟨b || c, by simp [Tm.toRT, RT.eval, hb, hc], ?_, ?_⟩
    · rintro rfl (hf | hg)
      · simp [h1 rfl hf]
      · simp [k1 rfl hg]
    · rintro rfl e; simp only [Bool.or_eq_true] at e
      exact e.elim (fun e => .inl (h2 rfl e)) (fun e => .inr (k2 rfl e))
  | .imp f g, pol, Γ, bv, hbv, h => by
    simp only [Tm.okF, Bool.and_eq_true] at h
    obtain ⟨b, hb, h1, h2⟩ := Tm.toRT_pol f (!pol) hbv h.1
    obtain ⟨c, hc, k1, k2⟩ := Tm.toRT_pol g pol hbv h.2
    refine ⟨!b || c, by simp [Tm.toRT, RT.eval, hb, hc], ?_, ?_⟩
    · rintro rfl hfg; cases b
      · rfl
      · simp [k1 rfl (hfg (h2 rfl rfl))]
    · rintro rfl e hf; cases c
      · cases b
        · exact absurd (h1 rfl hf) (by simp)
        · simp at e
      · exact k2 rfl rfl
  | .iff f g, pol, Γ, bv, hbv, h => by
    simp only [Tm.okF, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hf1, hf2⟩, hg1⟩, hg2⟩ := h
    obtain ⟨b, hb, h1, -⟩ := Tm.toRT_pol f true hbv hf1
    obtain ⟨b', hb', -, h2⟩ := Tm.toRT_pol f false hbv hf2
    obtain ⟨c, hc, k1, -⟩ := Tm.toRT_pol g true hbv hg1
    obtain ⟨c', hc', -, k2⟩ := Tm.toRT_pol g false hbv hg2
    rw [hb] at hb'; cases hb'
    rw [hc] at hc'; cases hc'
    have ef : (f.denote V (bv.map V.toG)).down ↔ b = true := ⟨h1 rfl, h2 rfl⟩
    have eg : (g.denote V (bv.map V.toG)).down ↔ c = true := ⟨k1 rfl, k2 rfl⟩
    refine ⟨decide (b = c), by simp [Tm.toRT, RT.eval, hb, hc], ?_, ?_⟩ <;>
      · intro _; simp only [Tm.denote, ef, eg]; cases b <;> cases c <;> simp
  | .all s body, pol, Γ, bv, hbv, h => by
    simp only [Tm.okF, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hpol, hb⟩ := h
    classical
    -- the body, at each value of the binder
    have ih : ∀ y, GS.inD V s y → ∃ b, (body.toRT nm).eval V.atoms (V.funs lkF) V.sdom
        (GS.enc V s y :: bv) = some (.sc (.bool b)) ∧
        (pol = true → (body.denote V (GVal.of s y :: bv.map V.toG)).down → b = true) ∧
        (pol = false → b = true → (body.denote V (GVal.of s y :: bv.map V.toG)).down) := by
      intro y hy
      have := Tm.toRT_pol body pol (hbv.cons s y hy) hb
      simpa [GS.toG_enc V s y hy] using this
    have hdef : ∀ x (_ : s.srt.inDom V.sdom x), ∃ b,
        (RT.not (body.toRT nm)).eval V.atoms (V.funs lkF) V.sdom (Scalar.mk s.srt x :: bv) =
          some (.sc (.bool b)) := by
      intro x hx
      obtain ⟨y, hy, e⟩ := GS.enc_onto V s x hx
      obtain ⟨b, hb, -⟩ := ih y hy
      exact ⟨!b, RT.eval_not _ _ _ _ _ _ (by rw [e]; exact hb)⟩
    have hval : ∀ x (hx : s.srt.inDom V.sdom x),
        (RT.not (body.toRT nm)).eval V.atoms (V.funs lkF) V.sdom (Scalar.mk s.srt x :: bv) =
          some (.sc (.bool true)) ↔
        ∃ y, GS.inD V s y ∧ Scalar.mk s.srt x = GS.enc V s y ∧
          (body.toRT nm).eval V.atoms (V.funs lkF) V.sdom (GS.enc V s y :: bv) =
            some (.sc (.bool false)) := by
      intro x hx
      obtain ⟨y, hy, e⟩ := GS.enc_onto V s x hx
      constructor
      · intro h'
        refine ⟨y, hy, e, ?_⟩
        obtain ⟨b, hb, -⟩ := ih y hy
        rw [e, RT.eval_not _ _ _ _ _ _ hb] at h'
        cases b
        · exact hb
        · simp at h'
      · rintro ⟨y', hy', e', h'⟩
        rw [e', RT.eval_not _ _ _ _ _ _ h']; rfl
    obtain ⟨d, hd, hdspec⟩ := RT.eval_ex V.atoms (V.funs lkF) V.sdom bv s.srt _ hdef
    refine ⟨!d, by simp only [Tm.toRT]; exact RT.eval_not _ _ _ _ _ _ hd, ?_, ?_⟩
    · rintro rfl hall
      cases d
      · rfl
      · exfalso
        obtain ⟨x, hx, hx'⟩ := hdspec.1 rfl
        obtain ⟨y, hy, -, hf⟩ := (hval x hx).1 hx'
        obtain ⟨b, hb', h1, -⟩ := ih y hy
        rw [hb'] at hf; cases hf
        exact absurd (h1 rfl ((Tm.denote_all V _ s body).1 hall y)) (by simp)
    · rintro rfl hnone
      refine (Tm.denote_all V _ s body).2 fun y => ?_
      have hd0 : d = false := by simpa using hnone
      obtain ⟨x, hx, e⟩ := GS.enc_into V s y
      have hy : GS.inD V s y := by cases s <;> simp_all [GS.isU, GS.inD]
      obtain ⟨b, hb', -, h2⟩ := ih y hy
      cases b
      · exact absurd (hdspec.2 ⟨x, hx, (hval x hx).2 ⟨y, hy, e, hb'⟩⟩) (by simp [hd0])
      · exact h2 rfl rfl
  | .atom _ _, pol, _, _, hbv, h | .bvar _ _, pol, _, _, hbv, h | .tt, pol, _, _, hbv, h
  | .ff, pol, _, _, hbv, h | .eq _ _ _, pol, _, _, hbv, h | .ueq _ _ _, pol, _, _, hbv, h
  | .lt _ _ _, pol, _, _, hbv, h | .le _ _ _, pol, _, _, hbv, h
  | .app _ _ _, pol, _, _, hbv, h =>
    Tm.toRT_polQ nm lkF V _ pol hbv (by simpa [Tm.okF] using h)
termination_by f => sizeOf f

end

/-! ## The check, and its soundness, once -/

theorem AllHold.mem {V : Val} :
    ∀ {hyps : List BForm}, AllHold V hyps → ∀ f ∈ hyps, (f.denote V []).down
  | [], _, _, h => by simp at h
  | _ :: _, ⟨h1, h2⟩, _, h => by
    simp only [List.mem_cons] at h
    exact h.elim (fun e => by subst e; exact h1) (AllHold.mem h2 _)

/-- The function symbols' names read back; then decode the term the producer
refuted, and confirm each of its conjuncts is a conjunct of a hypothesis. -/
def checkCore (lk lkF : native_String → Nat) (nm : Nat → native_String)
    (t : SmtTerm) (hyps : List BForm) : Bool :=
  hyps.all (fun f => f.okF nm lkF [] true) &&
  match decode lk [] t with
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
    have hrt : r.eval V.atoms (V.funs lkF) V.sdom [] = some (.sc (.bool true)) := by
      apply RT.eval_of_conjs
      intro c hcr
      obtain ⟨f, hf, hcf⟩ := hc c hcr
      obtain ⟨b, hb, h1, -⟩ := Tm.toRT_pol nm lkF V f true (Γ := []) (bv := []) .nil (hok f hf)
      have : b = true := h1 rfl (AllHold.mem hh f hf)
      subst this
      exact RT.conjs_of_eval V.atoms (V.funs lkF) V.sdom [] _ hb c hcf
    have := transfer hsat (V.env lk lkF) (b := true)
      (by rw [decode_sound lk V.atoms (V.funs lkF) [] _ (V.env lk lkF) [] r (fun _ _ => rfl) rfl
            (fun _ _ => rfl) hr]; exact hrt)
    exact Bool.noConfusion this
  · simp at hc

end Hermeneia.Cpc.Reflect

#print axioms Hermeneia.Cpc.Reflect.decode_sound
#print axioms Hermeneia.Cpc.Reflect.refute

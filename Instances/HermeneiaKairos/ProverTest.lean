import HermeneiaKairos.Prover
import Mathlib.Algebra.Group.Defs

example (x y : Int) (h1 : x < y) (h2 : y < x + 1) : False := by kairos
theorem t2 : ∀ i j : Int, ¬ (i < j ∧ j < i + 1) := by kairos
#print axioms t2
example (p q : Prop) (h : p ∧ q) (h' : ¬ q) : False := by kairos
example (p : Prop) (x : Int) (h : p → x > 3) (hp : p) (hx : x ≤ 2) : False := by kairos

/-! ## Coverage: `Nat`, division by constants, `if`/`max`/`min`, `Bool` -/

-- Nat
example (x y : Nat) (h1 : x < y) (h2 : y < x + 1) : False := by kairos
example (n : Nat) (h : n + 1 ≤ 0) : False := by kairos
example (a b : Nat) (h : a - b > 0) : b < a := by kairos
example (a b : Nat) (h : a ≤ b) : a - b = 0 := by kairos
example (x : Nat) (h : x % 2 = 1) (h2 : x % 2 = 0) : False := by kairos
example (x : Nat) : x / 2 ≤ x := by kairos
example (n : Nat) (h : 2 * n = 7) : False := by kairos
example (n : Nat) (h : n.succ = 0) : False := by kairos
-- Int div/mod by constants
example (x : Int) (h : x % 3 = 5) : False := by kairos
example (x : Int) (h : 2 * (x / 2) = x + 1) (h2 : x % 2 = 0) : False := by kairos
-- if, max, min
example (x : Int) : (if x < 0 then -x else x) ≥ 0 := by kairos
example (x y : Int) : max x y ≥ x := by kairos
example (x y : Int) : min x y ≤ y := by kairos
-- Bool
example (b c : Bool) (h : (b && c) = true) (h2 : b = false) : False := by kairos
example (x : Int) (h : decide (x < 3) = true) (h2 : x > 5) : False := by kairos
example (x y : Nat) (h : (x == y) = true) (h2 : x < y) : False := by kairos
example (b : Bool) (h : (!b) = true) (h2 : b = true) : False := by kairos

/-! ## Uninterpreted functions and predicates -/

example (f : Int → Int) (x y : Int) (h1 : x = y) (h2 : f x ≠ f y) : False := by kairos
example (g : Int → Int → Int) (x y : Int) (h : x = y) : g x y = g y x := by kairos
example (p : Int → Prop) (x : Int) (h1 : p (x + 1)) (h2 : ¬ p (1 + x)) : False := by kairos
example (f : Int → Int) (h : ∀ x, f x = x) (a : Int) (h1 : f a = a) (h2 : f (f a) ≠ a) : False := by kairos
example (f : Int → Int) (x : Int) (h1 : f x > 3) (h2 : f x < 2) : False := by kairos
example (f : Int → Int) (a b : Int) (h1 : a ≤ b) (h2 : b ≤ a) (h3 : f a < f b) : False := by kairos
example (x y : Int) (h1 : y ≠ 0) (h2 : x = y) (h3 : x / y ≠ y / x) : False := by kairos
example (q : Int → Int → Int → Prop) (a b c : Int) (h : q a b c) (h2 : a = 1) (h3 : ¬ q 1 b c) : False := by kairos
example (f : Int → Int) (x : Int) (h : f x = f (x + 0) + 1) : False := by kairos
/-! ## C7: `abs`, divisibility by constants, `Prop`-valued `if` -/

example (x : Int) : |x| ≥ 0 := by kairos
example (x y : Int) (h : |x - y| < 1) : x = y := by kairos
example (x : Int) (h : 2 ∣ x) (h2 : 2 ∣ x + 1) : False := by kairos
example (n : Nat) (h : 3 ∣ n) (h2 : n % 3 = 1) : False := by kairos
example (p : Prop) [Decidable p] (x : Int) (h : if p then x > 0 else x > 1) : x > 0 := by kairos

/-! ## C7: function symbols of any arity and argument sort -/

-- four and five arguments
example (f : Int → Int → Int → Int → Int) (a b c d : Int) (h : a = b) (h2 : f a b c d ≠ f b a c d) :
    False := by kairos
example (g : Int → Int → Int → Int → Int → Prop) (a b : Int) (h : a = b) (h1 : g a 1 2 3 4)
    (h2 : ¬ g b 1 2 3 4) : False := by kairos
-- `Prop` arguments
example (f : Prop → Int) (p q : Prop) (h : p ↔ q) (h2 : f p ≠ f q) : False := by kairos
example (P : Prop → Int → Prop) (p : Prop) (x : Int) (hp : p) (h1 : P p x) (h2 : ¬ P True x) :
    False := by kairos
-- `Nat` arguments and results
example (f : Nat → Int) (m n : Nat) (h : m = n) (h2 : f m ≠ f n) : False := by kairos
example (g : Int → Nat) (x : Int) (h : (g x : Int) < 0) : False := by kairos
example (g : Nat → Nat) (n : Nat) (h : g (n + 1) ≠ g (1 + n)) : False := by kairos
-- `Bool` results
example (b : Int → Bool) (x y : Int) (h : x = y) (h1 : b x = true) (h2 : b y = false) :
    False := by kairos

/-! ## C8: real arithmetic -/

example (x y : ℝ) (h1 : x < y) (h2 : y < x) : False := by kairos
example (x y : ℝ) (h1 : x + y = 2) (h2 : x - y = 1) : x = 3 / 2 := by kairos
example (x : ℝ) (h : 2 * x = 1) : x = 0.5 := by kairos
example (x : ℝ) (h1 : x / 3 > 1) : x > 3 := by kairos
example (x y : ℝ) (h : 0 < x) (h2 : x < y) : 0 < y := by kairos
-- mixed `Int` and `ℝ`
example (n : Int) (x : ℝ) (h1 : (n : ℝ) = x) (h2 : x > 1) (h3 : n ≤ 1) : False := by kairos
example (n : Nat) (x : ℝ) (h1 : (n : ℝ) < 0) : False := by kairos
-- real functions, real `if`, `abs`, `max`
example (f : ℝ → ℝ) (x y : ℝ) (h : x = y) (h2 : f x ≠ f y) : False := by kairos
example (f : ℝ → Int → ℝ) (x : ℝ) (n : Int) (h : f x n > f x n) : False := by kairos
example (x : ℝ) : |x| ≥ 0 := by kairos
example (x y : ℝ) : max x y ≥ y := by kairos
-- division by a variable: a function symbol, so only congruence
example (x y z : ℝ) (h : y = z) (h2 : x / y ≠ x / z) : False := by kairos

/-! ## C10: `ℚ`, closed numeral divisors, equality of propositions -/

example (x y : ℚ) (h1 : x < y) (h2 : y < x) : False := by kairos
example (x : ℚ) (h : 2 * x = 1) : x = 0.5 := by kairos
example (x y : ℚ) (h : x + y = 2) (h2 : x - y = 1) : x = 3 / 2 := by kairos
example (x : ℚ) (h : x < 0) : 0 < x / (-4 / 5) := by kairos
example (x : ℝ) (h : x < 0) : 0 < x / (-1) := by kairos
example (x : ℝ) (h : 0 < x) : 0 < x / (2 / 3) := by kairos
example (x : ℚ) (n : Int) (h : (n : ℚ) = x) (h2 : x > 1) (h3 : n ≤ 1) : False := by kairos
example (p q : Prop) : p = q → q = p := by kairos
example (p q : Prop) (f : Prop → Prop) : p = q → f p = f q := by kairos
example (p q : Prop) : (p ↔ q) → p = q := by kairos
example (x : ℚ) (h : x = 2) (h2 : x = 1) : False := by kairos
example (x : ℚ) (h : |x| < 1) (h2 : x = 1) : False := by kairos
example (x y : ℚ) : max x y ≥ y := by kairos
-- Normalizing `decide` must expose the comparison before the rational cast pass.
example (x y : ℚ) (h : decide (x ≤ y) = true) (h' : y ≤ x) : x = y := by kairos

/-! ## C11: uninterpreted sorts -/

example {U : Type} (a b : U) (f : U → U) (h : a = b) : f a = f b := by kairos
example {U : Type} [Nonempty U] (a b c : U) (h1 : a = b) (h2 : b = c) : a = c := by kairos
example {U : Type} (a b : U) (p : U → Prop) (h : a = b) (h2 : p a) : p b := by kairos
example {U V : Type} (a b : U) (g : U → V) (f : V → Int) (h : a = b) : f (g a) = f (g b) := by kairos
example {U : Type} (x y : U) (f : U → Int) (h : f x < f y) : x ≠ y := by kairos
example {U : Type} (f : U → U) (a : U) (h : f (f (f a)) = a) (h2 : f (f (f (f (f a)))) = a) : f a = a := by kairos
example {U : Type} (c : Prop) [Decidable c] (a b : U) (f : U → Int) (h1 : f a = 1) (h2 : f b = 1) : f (if c then a else b) = 1 := by kairos
example (x y : List Nat) (f : List Nat → Nat) (h : x = y) : f x = f y := by kairos
example {U : Type} (a b : U) (f : U → U) (h : f a ≠ f b) : a ≠ b := by kairos
example {U V : Type} (v : V) (a b : U) (g : V → U) (f : U → V) (h : a = g v) (h2 : b = g (f a)) (h3 : f a = v) : a = b := by kairos

/-! ## C12: quantifiers -/

example (α : Type) (f : α → α) (a : α) (h : ∀ x, f x = x) : f (f a) = a := by kairos
example (p : Int → Int → Prop) (a b c : Int) (h : ∀ x y z, p x y → p y z → p x z)
    (h1 : p a b) (h2 : p b c) : p a c := by kairos
example (f : Int → Int) (h : ∀ x, f x > x) : f 3 > 3 := by kairos
example (P : Int → Prop) (h : ∀ x, P x) : ∃ y, P y := by kairos
example (α : Type) (P : α → Prop) (a : α) (h : ∀ x, P x) : P a := by kairos
example (f : ℝ → ℝ) (h : ∀ x, f x ≤ 2 * x) : f 1 ≤ 2 := by kairos
example (α : Type) [Nonempty α] (P Q : α → Prop) (h1 : ∀ x, P x → Q x) (h2 : ∃ x, P x) :
    ∃ x, Q x := by kairos
example (h : ∀ p : Prop, p) : False := by kairos
example (f : Int → Int) (h : ∀ x : Int, ∃ y, y > f x) : ∃ z : Int, z > f 5 := by kairos
example {U : Type} (P : U → Prop) (h : ¬ ∀ x, P x) (h2 : ∀ x, P x) : False := by kairos
example (P : Int → Prop) (q : Prop) (h : (∀ x, P x) ↔ q) (hq : q) (a : Int) : P a := by kairos
example {U : Type} (e : U) (op : U → U → U) (assoc : ∀ x y z, op (op x y) z = op x (op y z))
    (lid : ∀ x, op e x = x) (a b : U) : op (op e a) b = op a b := by kairos
-- a universal over a user sort at negative polarity is outside the fragment:
-- with no `Nonempty U`, its Skolemized form cannot be moved out of the `∨`
example {U : Type} (P : U → Prop) (q : Prop) (h : (∀ x, P x) ↔ q) (hq : ¬ q)
    (h2 : ∀ x, P x) : False := by
  fail_if_success kairos
  exact hq (h.1 h2)

/-! ## C13: hints, `let`, `Nat` binders, `Bool` as data, Skolemization under connectives -/

def c13f (x : Int) : Int := x + 1
theorem c13f_def : ∀ x, c13f x = x + 1 := fun _ => rfl
example : c13f 2 = 3 := by kairos [c13f_def]
example (f : Int → Int) (h : f 10 = 10) : let y := 10; f y = 10 := by kairos
example (f : Int → Int) (h : let y := 10; f y = 10) : f 10 = 10 := by kairos
example : ∃ x : Nat, x = 1 := by kairos
example (f : Nat → Int) (h : ∀ n : Nat, f n ≥ 0) : f 3 + f 4 ≥ 0 := by kairos
example (p q : Bool) (f : Bool → Bool) : p == q → f p == f q := by kairos
example (p q : Bool) : (p ↔ q) → p == q := by kairos
example (f : Int → Bool) (h : ∀ x, f x = true → x > 0) (a : Int) (ha : a ≤ 0) : f a = false := by kairos
example {U : Type} [Nonempty U] (P : U → Prop) (q : Prop) (h : (∀ x, P x) ↔ q) (hq : ¬ q)
    (h2 : ∀ x, P x) : False := by kairos
example {U : Type} [Nonempty U] {p : U → Prop} :
    (∀ x y z, p x ∧ p y ∧ p z) = ((∀ x, p x) ∧ (∀ y, p y) ∧ (∀ z, p z)) := by kairos
example {U : Type} [Nonempty U] (e : U) (op : U → U → U) (h : ∀ x, op x e = x) :
    ∀ e', (∀ z, op e' z = z) → e' = e := by kairos

-- `Bool` operators, with their definitions as facts
example (a b : Bool) (h : (!a) = b) : a ≠ b := by kairos
example (a b c : Bool) (h : (a && b) = c) (hc : c = true) : a = true := by kairos
example (f : Int → Bool) (h : ∀ x, (!f x) = true) : f 3 = false := by kairos
example (a b c : Bool) (h : (a != b) = c) (h2 : a = b) : c = false := by kairos
-- functions over `ℚ`: congruence through the injective cast
example (f : ℚ → ℚ) (x y : ℚ) (h : x = y) : f x = f y := by kairos
example (f : ℚ → ℚ) (x y : ℚ) (h : x ≤ y) (h2 : y ≤ x) : f x = f y := by kairos

/-! ## C14: uninterpreted sorts in any universe (`Sort u`) -/

section
universe u v
example {U : Sort u} (a b : U) (f : U → U) (h : a = b) : f a = f b := by kairos
example {U : Type v} (a b : U) (f : U → Int) (h : a = b) : f a ≤ f b := by kairos
example {U : Sort u} [Nonempty U] {f : U → U → U} {a b c d : U} : (a = b) → (c = d) → p1 ∧ True →
    (¬ p1) ∨ (p2 ∧ p3) → (¬ p3) ∨ (¬ (f a c = f b d)) → False := by kairos
example {G : Sort u} [Nonempty G] (op : G → G → G) (inv : G → G) (e : G)
    (assoc : ∀ a b c, op a (op b c) = op (op a b) c) (inverse : ∀ a, op (inv a) a = e)
    (ident : ∀ a, op e a = a) : ∀ e', (∀ z, op e' z = z) → e' = e := by kairos
end

/-! Hints quantified over types, instantiated at the goal's (`mul_assoc` over `G`) -/
section
variable {G : Type*} [Group G]
example : ∀ (a : G), a * a⁻¹ = 1 := by kairos [mul_assoc, one_mul, inv_mul_cancel]
example (e : G) : (∀ z, e * z = z) → e = 1 := by kairos [mul_assoc, one_mul, inv_mul_cancel]
end

/-! ## C17: bit-vectors (`BitVec w`, numeral width) -/

example (x y : BitVec 8) (h : x = y) : x + 1 = y + 1 := by kairos
example (x : BitVec 8) : x &&& x = x := by kairos
example (x : BitVec 8) : x ||| 0 = x := by kairos
example (x : BitVec 8) : x ^^^ x = 0 := by kairos
example (x : BitVec 8) : ~~~(~~~x) = x := by kairos
example (x : BitVec 8) : -x + x = 0 := by kairos
example (x : BitVec 8) : x * 2 = x <<< 1 := by kairos
example (x : BitVec 8) : x >>> 8 = 0 := by kairos
-- a shift by a bit-vector numeral of another width
example (x y : BitVec 2) : x ++ y = (x.zeroExtend 4 <<< 2#2) ||| y.zeroExtend 4 := by kairos
example (x : BitVec 8) : x % 0 = x := by kairos
-- numerals past `2 ^ w`, and a `Nat` numeral cast, as `BitVec.ofNat` reads them
example (x : BitVec 8) : x + 300#8 = x + 44 := by kairos
example (x : BitVec 8) : x + ((300 : Nat) : BitVec 8) = x + 44 := by kairos
example (x : BitVec 8) (h : x < 3#8) : x ≤ 2#8 := by kairos
example (x y : BitVec 8) (h : x > y) : y ≠ x := by kairos
example (x y : BitVec 4) : (x ++ y).extractLsb 3 0 = y := by kairos
example (x : BitVec 4) : (x.setWidth 8).extractLsb 7 4 = 0#4 := by kairos
-- sign extension, rotations (unfolded to shifts), the overflow predicates
example (x : BitVec 8) : (x.signExtend 12 < 37#12) = (x < 37#8) := by kairos
example (x : BitVec 8) : x.rotateLeft 3 = x.extractLsb 4 0 ++ x.extractLsb 7 5 := by kairos
example (x : BitVec 8) : x.rotateRight 3 = x.extractLsb 2 0 ++ x.extractLsb 7 3 := by kairos
example (x y : BitVec 8) :
    (x.uaddOverflow y = true) = (((0#1 ++ x) + (0#1 ++ y)).extractLsb 8 8 = 1#1) := by kairos
example (x : BitVec 8) : (x.negOverflow = true) = (x = 128#8) := by kairos
-- SMT-LIB's division (`smtUDiv`: by zero, all ones)
example (x : BitVec 8) : x.smtUDiv 4#8 = 0#2 ++ x.extractLsb 7 2 := by kairos
example (x : BitVec 8) : x.smtUDiv 0 = 255#8 := by kairos
example (f : BitVec 8 → BitVec 8) (x y : BitVec 8) (h : x - y = 0) : f x = f y := by kairos
example (f : BitVec 8 → Int) (x : BitVec 8) (h : f x > 0) (h2 : f (x + 0) < 1) : False := by kairos
-- (Telos answers `unknown` here: its instantiation does not reach `1#4`)
example (h : ∀ x : BitVec 4, x &&& 1#4 = 0#4) : False := by kairos

/-! ## Unfolding definitions: `@[hermeneia_unfold]`, or a definition as a hint -/

@[hermeneia_unfold] def curryAddkairos : Int → Int → Int := HAdd.hAdd
example (a b : Int) : curryAddkairos a b = curryAddkairos b a := by kairos
def max'kairos (x y : Nat) : Nat := if x ≤ y then y else x
example : ∀ x y : Nat, x ≤ max'kairos x y ∧ y ≤ max'kairos x y := by kairos [max'kairos]
-- a `Nat`-valued `if`: the cast to `Int` pushed into its branches
example (x y : Nat) : x ≤ (if x ≤ y then y else x) := by kairos

/-! ## One atom or two: terms equal by unfolding are one (`varOf?`) -/

-- a type with one element: its variables are all equal
structure Pointkairos where
example (P : Pointkairos → Prop) (a b : Pointkairos) (h : P a) (h' : ¬ P b) : False := by kairos
example (P : PUnit → Prop) (a b : PUnit) (h : P a) (h' : ¬ P b) : False := by kairos
-- two variables of any other type are not
example (n m : Nat) (h : n < m) (h' : (m : ℝ) ≤ n) (h'' : m ≤ n) : False := by kairos
example (A : Type) (a b : A) (P : A → Prop) (h : P a) (h' : a = b) : P b := by kairos

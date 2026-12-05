import HermeneiaKairos.Prover

example (x y : Int) (h1 : x < y) (h2 : y < x + 1) : False := by kairos
theorem t2 : ∀ i j : Int, ¬ (i < j ∧ j < i + 1) := by kairos
#print axioms t2
example (p q : Prop) (h : p ∧ q) (h' : ¬ q) : False := by kairos
example (p : Prop) (x : Int) (h : p → x > 3) (hp : p) (hx : x ≤ 2) : False := by kairos

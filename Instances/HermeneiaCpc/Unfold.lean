import Lean

/-!
# Definitions the tactics unfold

`@[hermeneia_unfold]` marks a definition (or an equation) that `telos` and
`kairos` rewrite with before reading the goal, by `simp only`: so a function
the reader would take as uninterpreted (`max' x y := if x ≤ y then y else x`)
is read through its body. It is lean-smt's `@[smt_normalize]` under our name.
A definition passed as a hint (`kairos [max']`) is unfolded the same way.

The rewriting is `simp`'s, with proofs: nothing is trusted.
-/

register_simp_attr hermeneia_unfold

-- Fixed rules used by the reader in Reify.lean.
register_simp_attr hermeneia_normalize
register_simp_attr hermeneia_rat

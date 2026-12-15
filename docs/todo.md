# To do (internal)

Working notes for whoever works on Hermeneia next: what is open, in order.
Results are in [`results.md`](results.md). The reasons, and the record of what
is done, are in [`tactics-roadmap.md`](tactics-roadmap.md), whose labels (S, T,
K, C) are used here. Last revised 2026-12-13.

Anything addressed to another project is a proposal that a person carries
([the island rule](background.md#an-island)).

1. **Prototype a kernel-only Kairos mode (K4).** Try
   `kairos (kernel := true)` for small proofs using the existing kernel
   replay through Logos's theorem (T1, K2, K3, K5). Exercise representative goals
   and use `#print axioms` to check that their proofs use only Lean's
   standard axioms. Measure which small cases fit practical limits. If a
   generated function blocks reduction, record the case for Logos.
2. **Reports to other projects.**
   - lean-smt: its failures on `%` and `/`, `max`/`min`/`abs`, `∣`, `ℕ → ℝ` casts,
     decimals and division by a variable. First recheck them with a matched cvc5.
   - Telos: `TelosTests/ArithRestart.lean` fails at the pinned commit
     ([`ledger.md`](ledger.md)); it tests behaviour Telos changed on purpose.
3. **Coverage.** No order set. Outside the fragment today: strings, arrays and
   datatypes; `to_int`, `is_int` and floor on reals; signed comparison, signed
   division and `bvashr` on bit-vectors; `∃ x : Nat` goals.

# To do (internal)

Working notes for whoever works on Hermeneia next: what is open, in order.
Results are in [`results.md`](results.md). The reasons, and the record of what
is done, are in [`tactics-roadmap.md`](tactics-roadmap.md), whose labels (S, T,
K, C) are used here. Last revised 2026-12-11.

Anything addressed to another project is a proposal that a person carries
([the island rule](background.md#an-island)).

1. **Time a precompiled lean-smt (S5).** Our producers run as native code and
   lean-smt does not, so the comparison is not like for like. Profiles of three
   goals put 70–85% of its default mode's time in the kernel, which compiling
   cannot help, but only about 26% of `+native`'s on chain 128 and diamonds 8.
   So expect the `+native` gap to narrow most.
   - Time every route in one run, on the CPU's fast cores (`taskset`), with
     nothing else running. The tactics were last timed on 2026-12-11 and
     lean-smt on 2026-12-10, so today's ratios combine two runs.
   - lean-smt needs 17 GB on diamonds 12: check the free memory first.
   - Run `+native` on lean-smt's own 236 goals too, which has not been done.
2. **Kernel-only mode (K4).** Small proofs already check in the kernel through
   Logos's theorem (T1; K2, K3, K5). Step-by-step replay was measured and is no
   faster (T2; K6). Decide between:
   - a `kairos (kernel := true)` mode for small proofs, on Hermeneia's own
     reducible copies of Logos's functions;
   - a proposal to Logos, with the measurements, to generate functions the
     kernel can evaluate.
3. **Reports to other projects.**
   - lean-smt: its failures on `%` and `/`, `max`/`min`/`abs`, `∣`, `ℕ → ℝ` casts,
     decimals and division by a variable. First recheck them with a matched cvc5.
   - Telos: `TelosTests/ArithRestart.lean` fails at the pinned commit
     ([`ledger.md`](ledger.md)); it tests behaviour Telos changed on purpose.
4. **Coverage.** No order set. Outside the fragment today: strings, arrays and
   datatypes; `to_int`, `is_int` and floor on reals; signed comparison, signed
   division and `bvashr` on bit-vectors; `∃ x : Nat` goals.

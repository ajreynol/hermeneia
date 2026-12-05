# R5: the same goals through Telos, cvc5 + Kairos, and lean-smt

> **Superseded by [`docs/comparison.md`](../docs/comparison.md)**, where all
> three routes are tactics that start from the same Lean goal (`compare.py`).
> This page is kept for its producer-only timings.

[`docs/replay.md`](../docs/replay.md) step R5. One family of goals, three
routes into Lean, timed on one machine on 2026-12-05.

**The goals.** `chain n`: `x₁ < x₂ ∧ … ∧ xₙ₋₁ < xₙ ∧ xₙ < x₁ + (n−1)` has no
solution in `Int`, though it has rational ones, so every route needs integer
reasoning. The Lean statement is `∀ x₁ … xₙ : Int, ¬ (…)` (lean-smt: hypotheses
⊢ `False`).

**The routes.**

| column | what is elaborated | pinned |
| --- | --- | --- |
| `telos` | `Frontend.solve sc = .ok .unsat` by `native_decide`: Telos solving inside Lean. **Producer step only.** | Telos `11f2d74`, Logos `926cb3a` |
| `kairos` | cvc5's proof, parsed and accepted by Kairos (plus its translation check), by `native_decide`. **Producer step only.** | Kairos `e98c461`, Logos `0fddfb6` |
| `kairos-full` | **The whole theorem**: the `kairos` step, the parsed assumptions compared with explicit terms, `Fragment.transfer` with `nEval` checked by kernel `rfl`, and `omega` | as `kairos`, plus `HermeneiaCpc/Fragment.lean` |
| `smt` | lean-smt's `smt [h₁, …]`: cvc5 plus its reconstruction. The whole theorem. | lean-smt `253c923` |

Run it with `bench/run.py` (it generates every file; `--help`). Each cell is
the minimum of three runs of `lake lean`, minus the same for a file with only
the imports. cvc5's own time is not in the `kairos` columns (the proof is made
before Lean runs); it is 0.06 s at `n = 256`.

## Results

Seconds; default limits unless marked.

| n | proof steps (cvc5) | `telos` | `kairos` | `kairos-full` | `smt` |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 21 | 0.13 | 0.01 | 0.28 | 0.09 |
| 8 | 123 | 0.17 | 0.08 | 0.43 | 0.18 |
| 32 | 411 | 0.31 | 0.12 | 0.84 | 0.79 |
| 64 | 795 | 0.50 | 0.23 | 1.75 | 2.63 |
| 128 | 1563 | 0.94 | 0.52 | fails (`maxRecDepth`); **3.85** raised | 9.75 |
| 256 | 3099 | 1.89 | 0.80 | fails (`maxRecDepth`); **10.36** raised | fails (`maxRecDepth`, then heartbeats); **39.31** raised |

"Raised" is `maxRecDepth 100000` and `maxHeartbeats 0` in the generated file
(`--raise-limits`), applied to every route alike
([`results-2026-12-05-raised.txt`](results-2026-12-05-raised.txt)); the rest is
[`results-2026-12-05.txt`](results-2026-12-05.txt). lean-smt at `n = 256` peaked
at 8 GB.

**Axioms.** lean-smt's theorems use **only** `propext`, `Classical.choice`,
`Quot.sound`: it reconstructs a kernel proof. Every Hermeneia route adds one
`native_decide` (the Lean compiler), on the producer step.

## What it says

- **The producer is not the cost.** Telos solving and Kairos checking inside
  Lean stay under 2 s up to 3099 proof steps, growing about linearly.
- **The transfer was, and then was not.** The first `kairos-full` used `simp`
  to decode constant names back to variables and took 4.6 s at `n = 32`, then
  failed; stating `nEval`'s value outright and checking it by kernel `rfl`
  brought `n = 32` to 0.84 s. The remaining cost is elaborating terms the size
  of the problem, which is what hits the recursion limit.
- **Against lean-smt the trade is speed for trust.** The full Hermeneia route
  is about 1.5× faster at `n = 64` and 4× at `n = 256`, and lean-smt's growth is
  steeper; but lean-smt needs only the kernel, and Hermeneia needs the
  compiler. Neither changes the other's position: making the checker run
  kernel-reducible is what would remove the difference.

## What it does not say

- **One family.** Linear integer chains, which suit every route. Nothing on
  Booleans-heavy, nonlinear, or quantified goals; nothing on where Telos
  answers `unknown`.
- **`telos` is the producer only.** A `telos-full` route needs the transfer
  generated from Telos's nodes, as `HermeneiaTelos/Arith.lean` does by hand;
  `kairos-full` shows what the transfer costs.
- **The Hermeneia routes are generated, not a tactic.** The script writes
  each file from the goal and the proof; lean-smt's `smt` starts from the Lean
  goal. A tactic would add its own `MetaM` time.

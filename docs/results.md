# Results (2026-12-10)

## Where we are against lean-smt

- **Coverage: slightly ahead, with differences both ways.** On lean-smt's own
  suite `kairos` proves 221 of 236 goals, `telos` 220 and lean-smt 217. `kairos`
  proves 13 that lean-smt does not, and lean-smt 9 that `kairos` does not.
- **Speed: a tie on small goals, ahead on every family as goals grow.** The
  better of the two tactics is about 4× to about 70× faster than lean-smt's
  default mode, and about 3× to about 110× faster than its `+native` mode. The
  70× is chain 256 (raised): 0.80 s on 2026-12-11, after the
  [cut in our overhead](#hermeneias-own-overhead-2026-12-11), against lean-smt's
  56.7 s on 2026-12-10. The two were not timed in one run.
- **Trust: behind.** Every Hermeneia proof relies on the Lean compiler through
  one `native_decide`. lean-smt's default mode needs only the kernel.
- **Open.** lean-smt was not precompiled, as our producers are, so part of the
  speed gap may close. Strings, arrays and datatypes are outside our fragment
  and were not compared.

## Setup

All figures: 2026-12-10, one machine, Lean v4.36.0, best of three runs, time
above the imports (2.2–3.7 s). Telos `48a7189`, Kairos `8c030e9` and Logos
`7d6ace3` run as native code; `kairos` uses the pinned cvc5 `e34f48e`; lean-smt
is `253c9233`, as before. Raw data:
[`bench/compare-2026-12-10.txt`](../bench/compare-2026-12-10.txt),
[`…-raised.txt`](../bench/compare-2026-12-10-raised.txt),
[`…-chain512.txt`](../bench/compare-2026-12-10-chain512.txt),
[`probes/lean-smt-demand/sites-2026-12-10.json`](../probes/lean-smt-demand/sites-2026-12-10.json).

**How far to trust a time.** To within about 0.7 s. Nothing else was using the
machine, but its CPU has fast and slow cores, and the runs were not pinned to
either: the same import-only file takes 30–40% longer on a slow core. So times
below about 1 s, and the ratios built on them (marked ~), are rough.

## Coverage: lean-smt's own test suite

Every `smt` call in lean-smt's tests, with the tactic swapped in
([`probes/lean-smt-demand/`](../probes/lean-smt-demand/README.md)). `telos` and
`kairos` were rerun, with the same verdict as on 2026-12-06 at every site;
lean-smt's column is from 2026-12-06:

| area | goals | `telos` | `kairos` | lean-smt |
| --- | ---: | ---: | ---: | ---: |
| bit-vectors | 37 | **36** | **36** | 24 |
| integers | 40 | 38 | 39 | 39 |
| rationals | 27 | 25 | 25 | 27 |
| propositional | 25 | 23 | 23 | 23 |
| Booleans | 26 | 24 | 24 | 24 |
| naturals | 13 | 12 | 12 | 12 |
| uninterpreted functions | 5 | 4 | 4 | 5 |
| examples and issues | 7 | 7 | 7 | 7 |
| linarith, quantifiers, `Auto` | 56 | 51 | 51 | 56 |
| **total** | **236** | **220** | **221** | **217** |

## Coverage: Hermeneia's comparison suite

All rerun, with the same verdicts as on 2026-12-06. lean-smt's `+native` mode
proves exactly what its default mode does here.

| suite | goals | `telos` | `kairos` | lean-smt |
| --- | ---: | ---: | ---: | ---: |
| small valid goals (linear, parity, `%`, nonlinear, UF) | 12 | 12 | 12 | 11 |
| `Nat`, `/` `%`, `if`/`max`/`min`/`abs`, `∣`, `Bool`, UF of any arity | 37 | 37 | 37 | 26 |
| real arithmetic (decimals, `/`, mixed `ℤ`/`ℝ`, real UF) | 15 | 15 | 15 | 11 |
| **false goals** (must all fail) | 8 | rejected | rejected | rejected |

lean-smt's failures here are `%` and `/`, `max`/`min`/`abs`, `∣`, `ℕ → ℝ`
casts, decimals and division by a variable. The Hermeneia tactics win them
through proved preprocessing before the solver runs.

## Speed at scale

Seconds above the imports; default limits unless *raised* (`maxRecDepth`
100000, no heartbeat limit, every route alike). The last two columns divide
lean-smt's time by the better Hermeneia tactic's. The `telos` and `kairos`
columns predate the cut in Hermeneia's own overhead
[below](#hermeneias-own-overhead-2026-12-11); the table is kept as one run, since
lean-smt has not been timed again.

| family | size | `telos` | `kairos` | lean-smt | lean-smt `+native` | speedup | over `+native` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| linear chain (`Int`) | 64 | 0.85 | 0.84 | 3.61 | 2.28 | ~4× | ~3× |
| | 128 | 1.05 | 1.04 | 13.8 | 7.33 | 13× | 7× |
| | 256 | 2.71 | 3.03 | fails | fails | — | — |
| | 256 (raised) | 2.91 | 2.35 | 56.7 | 25.6 | 24× | 11× |
| | 512 | 10.5 | 9.83 | fails | fails | — | — |
| linear chain (`ℝ`) | 64 | 0.37 | 0.80 | 5.61 | 4.31 | ~15× | ~12× |
| | 128 | 0.96 | 1.22 | fails | fails | — | — |
| mixed | 64 | 0.64 | 0.48 | 3.58 | 1.76 | ~7× | ~4× |
| | 128 | 0.94 | 1.05 | 12.8 | 6.28 | ~14× | ~7× |
| pigeonhole | 5 | 0.68 | 0.56 | 2.33 | 1.91 | ~4× | ~3× |
| | 6 | 0.62 | 1.09 | 7.00 | 7.29 | ~11× | ~12× |
| | 7 (raised) | 0.58 | 2.34 | 15.1 | 14.5 | ~26× | ~25× |
| diamonds (case splits) | 8 | 0.26 | 0.71 | 6.71 | 13.8 | ~26× | ~53× |
| | 10 | 0.91 | 1.77 | 33.8 | fails | ~37× | — |
| | 10 (raised) | 1.59 | 1.82 | 33.1 | 68.5 | 21× | 43× |
| | 12 | 3.49 | 7.29 | fails | fails | — | — |
| | 12 (raised) | 3.74 | 6.78 | 189 | 411 | 51× | 110× |

- **Neither tactic loses a row any more.** On 2026-12-06 `telos` was 2.6×
  slower than lean-smt on diamonds 12, and `kairos` was level with it on
  pigeonhole 7.
- **Small goals** (64 valid ones in the comparison suite): every
  route that proves one takes at most 1.3 s above the imports. The noise is
  nearly as large, so this run does not rank them.
- **Limits.** Both tactics now prove every goal in the table at default limits,
  except pigeonhole 7, tried only raised. lean-smt stops at chain 128, `ℝ` chain
  64 and diamonds 10 (`+native`: diamonds 8).
- **Memory.** On diamonds 12 both tactics peak at 4.4–4.5 GB, of which 4.1–4.3 GB
  is the imports. lean-smt peaks at 17–18 GB in either mode.
- **On large, easy goals what was left was Hermeneia's own cost**, since cut
  ([below](#hermeneias-own-overhead-2026-12-11)). A profile of chain 512 (one run,
  on fast cores) splits its 10 s into about 5.3 s in the tactic and 4 s in the
  kernel. Running the checked code takes 0.6 s for `telos` and 0.16 s for
  `kairos`; cvc5's own run is in the tactic's share.
- **Not measured.** Strings, arrays and datatypes (outside the fragment);
  lean-smt on chain 512 (about 25 GB on 2026-12-05); a precompiled lean-smt;
  interactive use.

### Hermeneia's own overhead (2026-12-11)

Three costs in Hermeneia's own code grew with the square of the number of
variables, and are gone ([`tactics-roadmap.md`](tactics-roadmap.md) §2, S4).
Seconds above the imports, before and after, raised limits, best of five
alternating runs on the CPU's fast cores
([`bench/overhead-2026-12-11.txt`](../bench/overhead-2026-12-11.txt)):

| goal | `telos` | `kairos` |
| --- | ---: | ---: |
| chain 128 (`Int`) | 1.57 → 0.93 | 0.99 → 0.45 |
| chain 256 | 3.15 → 0.87 | 2.98 → 0.80 |
| chain 512 | 10.6 → 1.87 | 11.4 → 1.63 |
| `ℝ` chain 128 | 1.20 → 0.63 | 1.41 → 0.75 |
| mixed 128 | 1.01 → 0.45 | 1.38 → 0.80 |
| pigeonhole 7 | 1.89 → 1.45 | 2.08 → 1.81 |
| diamonds 12 | 3.91 → 3.88 | 7.41 → 6.75 |
| 256 variables over `Nat` | 6.34 → 2.00 | 5.40 → 1.37 |
| over `ℚ` | 3.53 → 1.13 | 3.72 → 1.31 |
| over `Bool` | 6.08 → 2.03 | 4.36 → 1.10 |
| over an uninterpreted sort | 3.99 → 1.38 | 3.05 → 0.77 |

- **The gain grows with the number of variables:** 5.7–7.0× at 512, about 3–4×
  at 256. Goals where the producer does the work (diamonds) do not change, and
  differences below about 0.5 s are within the noise. `kairos` on diamonds 12
  is from eight runs; the first five gave 7.75 → 8.89.
- **Nothing proved or trusted changed.** Every verdict is the same on lean-smt's
  suite and on the comparison suite, and each proof still has one native axiom.

### What changed since 2026-12-06

**The two dates' seconds do not compare directly.** lean-smt is the same
version in both, yet its default mode took 1.2–1.5× longer this time on every
goal above 5 s. The cause was not found. Today's times are therefore, if
anything, pessimistic beside the older ones.

| goal (raised limits) | `telos` 12-06 → 12-10 | `kairos` 12-06 → 12-10 | lean-smt 12-06 → 12-10 |
| --- | ---: | ---: | ---: |
| diamonds 12 | 348 → 3.74 (93×) | 45.6 → 6.78 (6.7×) | 133 → 189 |
| diamonds 10 | 28.2 → 1.59 (18×) | 10.3 → 1.82 (5.7×) | 25.8 → 33.1 |
| pigeonhole 7 | 2.96 → 0.58 (~5×) | 14.0 → 2.34 (6.0×) | 12.3 → 15.1 |
| chain 256 | 3.81 → 2.91 (1.3×) | 3.09 → 2.35 (1.3×) | 39.8 → 56.7 |
| chain 512 | 11.9 → 9.82 (1.2×) | 9.85 → 9.79 (1.0×) | not rerun |

- **Goals where the solver or checker does the work gained most;** chains,
  where Hermeneia's own cost dominates, hardly moved.
- **Native code is not the only change.** Telos moved by 77 commits, some of
  them speeding up its SAT solver and certificates, and Kairos and cvc5 moved
  too. This run does not separate the causes.

The older tables: [`bench/compare-2026-12-06.txt`](../bench/compare-2026-12-06.txt)
and [`…-raised.txt`](../bench/compare-2026-12-06-raised.txt).

### lean-smt's native mode

lean-smt's default mode trusts only the kernel. Its opt-in `smt +native` hands
three kinds of step to `Lean.ofReduceBool` instead of the kernel:
- polynomial normalisation over `Int`, `ℚ` and `ℝ`;
- `evaluate`;
- `absorb`.

Every other step is still rebuilt as a kernel-checked term. Each native step
adds its own axiom, by the same mechanism as `native_decide`: 3,765 of them for
diamonds 8, and 67,673 for diamonds 12. A Hermeneia proof has exactly one.

- **It helps arithmetic-heavy proofs by up to about 2×** (chains and mixed). It
  does nothing for pigeonhole, which has no arithmetic. It is about 2× slower
  on diamonds, where each of many small steps compiles its own definition.
- **It narrows the gap on arithmetic and does not close it:** 7× instead of 13×
  on chain 128, 11× instead of 24× on chain 256.
- **It is not yet like for like.** lean-smt is not precompiled, so its native
  steps, like the rest of its tactic, run in Lean's interpreter. A precompiled
  lean-smt would be faster by an unknown amount
  ([`tactics-roadmap.md`](tactics-roadmap.md) §2, S5).
- **The trust comparison changes in form, not class.** With `+native`,
  lean-smt also trusts the compiler, but only for those three kinds of step.
  Hermeneia trusts it for the whole check.

Older results and method: [`docs/comparison.md`](comparison.md) (2026-12-05).

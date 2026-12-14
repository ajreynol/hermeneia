# Results (2026-12-11)

## Where we are against lean-smt

- **Coverage: slightly ahead, with differences both ways.** On lean-smt's own
  suite `kairos` proves 221 of 236 goals, `telos` 220 and lean-smt 217, in its
  default mode and with `+native` alike. `kairos` proves 13 that lean-smt does
  not, and lean-smt 9 that `kairos` does not.
- **Speed: a tie on small goals, ahead on every family as goals grow.** Against
  the fastest of lean-smt's four routes on each goal (default or `+native`,
  interpreted or precompiled), the better of the two tactics is about 5× to
  about 76× faster. Against lean-smt's default mode it is about 6× to about
  190× faster. The extremes are pigeonhole 5 and chain 256 (raised). Every
  route was timed in one session.
- **Precompiling lean-smt changes little:** 1.0–1.3× on arithmetic and
  pigeonhole, 1.2–1.6× on diamonds. Both sides' solving and checking code now
  runs as native code, so that difference between them is gone
  ([below](#precompiled-lean-smt)).
- **Trust: behind.** Every Hermeneia proof relies on the Lean compiler through
  one `native_decide`. lean-smt's default mode needs only the kernel.
- **Open.** Strings, arrays and datatypes are outside our fragment and were not
  compared.

## Setup

All figures: 2026-12-11, one machine, Lean v4.36.0, best of three runs, time
above the imports (2.5–3.4 s). Every route ran in one session on the CPU's fast
cores (`taskset -c 0-15`), with no other benchmark running. The tactics are
Hermeneia `dadca43`, after the cut in its own overhead. Telos `48a7189`, Kairos
`8c030e9` and Logos `7d6ace3` run as native code; `kairos` uses the pinned cvc5
`e34f48e`. lean-smt is `253c9233`, as before, in two builds:
- **as shipped** ([`bench/lean-smt`](../bench/lean-smt)). Its own `Smt` library
  runs in Lean's interpreter. Its cvc5 bindings and lean-auto are native code,
  because their packages build them that way.
- **precompiled** ([`bench/lean-smt-pre`](../bench/lean-smt-pre/setup.sh)). `Smt`
  is native code too, a shared library built by Lake's `precompileLibrary`, the
  option Telos and Kairos set.

Raw data:
[`bench/compare-2026-12-11.txt`](../bench/compare-2026-12-11.txt),
[`…-raised.txt`](../bench/compare-2026-12-11-raised.txt),
[`…-chain512.txt`](../bench/compare-2026-12-11-chain512.txt),
[`probes/lean-smt-demand/sites-2026-12-11.json`](../probes/lean-smt-demand/sites-2026-12-11.json).

**How far to trust a time.** To within about 0.5 s. Even on the fast cores, the
file with only the imports took between 2.5 and 3.4 s from one suite to the
next, and each suite subtracts the lowest. So times below about 1 s, and the
ratios built on them (marked ~), are rough.

## Coverage: lean-smt's own test suite

Every `smt` call in lean-smt's tests, with the tactic swapped in
([`probes/lean-smt-demand/`](../probes/lean-smt-demand/README.md)). lean-smt was
rerun on 2026-12-11, in its default mode and with every call made
`smt +native`. Both modes prove the same 217 sites, the same sites the default
mode proved on 2026-12-06. `telos` and `kairos` are from 2026-12-10:

| area | goals | `telos` | `kairos` | lean-smt (either mode) |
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

All rerun, with the same verdicts as on 2026-12-06. All four lean-smt routes
prove exactly the same goals.

| suite | goals | `telos` | `kairos` | lean-smt |
| --- | ---: | ---: | ---: | ---: |
| small valid goals (linear, parity, `%`, nonlinear, UF) | 12 | 12 | 12 | 11 |
| `Nat`, `/` `%`, `if`/`max`/`min`/`abs`, `∣`, `Bool`, UF of any arity | 37 | 37 | 37 | 26 |
| real arithmetic (decimals, `/`, mixed `ℤ`/`ℝ`, real UF) | 15 | 15 | 15 | 11 |
| **false goals** (must all fail) | 6 | rejected | rejected | rejected |

lean-smt's failures here are `%` and `/`, `max`/`min`/`abs`, `∣`, `ℕ → ℝ`
casts, decimals and division by a variable. The Hermeneia tactics win them
through proved preprocessing before the solver runs. (Results before 2026-12-11
counted 8 false goals; the suites have 6.)

## Speed at scale

Seconds above the imports; default limits unless *raised* (`maxRecDepth`
100000, no heartbeat limit, every route alike). *Compiled* is the precompiled
lean-smt. The last column divides the fastest lean-smt route's time by the
better Hermeneia tactic's.

| family | size | `telos` | `kairos` | lean-smt | `+native` | compiled | compiled `+native` | speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| linear chain (`Int`) | 64 | 0.41 | 0.27 | 4.55 | 2.77 | 3.90 | 2.47 | ~9× |
| | 128 | 0.67 | 0.43 | 16.5 | 7.63 | 15.6 | 7.16 | ~17× |
| | 256 | 0.65 | 0.84 | fails | fails | fails | fails | — |
| | 256 (raised) | 0.43 | 0.32 | 60.5 | 25.5 | 58.8 | 24.5 | ~76× |
| | 512 | 1.71 | 1.65 | fails | fails | fails | fails | — |
| | 512 (raised) | 1.68 | 1.80 | not run | not run | not run | not run | — |
| linear chain (`ℝ`) | 64 | 0.62 | 0.62 | 7.08 | 4.35 | 6.93 | 4.21 | ~7× |
| | 128 | 0.66 | 0.99 | fails | fails | fails | fails | — |
| mixed | 64 | 0.16 | 0.24 | 3.60 | 2.37 | 3.04 | 1.81 | ~11× |
| | 128 | 0.41 | 0.40 | 12.9 | 6.18 | 12.4 | 5.58 | ~14× |
| pigeonhole | 5 | 0.38 | 0.68 | 2.43 | 2.30 | 1.98 | 1.78 | ~5× |
| | 6 | 0.39 | 0.26 | 8.63 | 8.73 | 7.72 | 7.56 | ~29× |
| | 7 (raised) | 0.43 | 1.77 | 15.7 | 15.2 | 13.8 | 14.6 | ~32× |
| diamonds (case splits) | 8 | 0.62 | 1.24 | 7.55 | 14.8 | 4.84 | 11.6 | ~8× |
| | 10 | 0.93 | 2.21 | 33.7 | fails | 25.7 | fails | ~28× |
| | 10 (raised) | 0.66 | 1.52 | 33.7 | 69.7 | 25.7 | 59.2 | ~39× |
| | 12 | 3.74 | 8.25 | fails | fails | fails | fails | — |
| | 12 (raised) | 3.36 | 7.76 | 198 | 417 | 161 | 353 | 48× |

- **Neither tactic loses a row** to any of lean-smt's four routes.
- **lean-smt's fastest route** is compiled `+native` on arithmetic (the chains,
  mixed, and pigeonhole up to 6). On diamonds and pigeonhole 7 it is compiled
  without `+native`.
- **Against lean-smt's default mode** the better tactic is about 6× (pigeonhole
  5) to about 190× (chain 256, raised) faster, and 59× on diamonds 12 (raised).
- **Small goals** (64 valid ones in the comparison suite): every route that
  proves one takes at most 0.93 s above the imports. That is within the noise,
  so this run does not rank them.
- **Limits.** Both tactics prove every goal in the table at default limits,
  except pigeonhole 7, which was tried only raised. In every build and mode,
  lean-smt stops at chain 128, `ℝ` chain 64 and diamonds 10 (`+native`:
  diamonds 8). Precompiling it moves no limit.
- **Memory.** On diamonds 12 both tactics peak at 4.4–4.7 GB, most of it the
  imports. lean-smt peaks at 17–18 GB in every build and mode.
- **Against 2026-12-10,** lean-smt's default mode took 0–20% longer, though
  it now ran on the fast cores (chain 128: 13.8 → 16.5 s; diamonds 12 raised:
  189 → 198 s). The cause was not found. The tactics' times agree with the
  overhead measurement [below](#hermeneias-own-overhead-2026-12-11) to within
  about 1 s.
- **Not measured.** Strings, arrays and datatypes (outside the fragment);
  lean-smt on chain 512 (about 25 GB on 2026-12-05); interactive use.

### Precompiled lean-smt

Part of lean-smt's default build is already native code: its cvc5 bindings and
lean-auto, which their packages precompile. Its own `Smt` library, which
translates the goal and rebuilds cvc5's proof, ran in Lean's interpreter. Telos
and Kairos did the same before 2026-12-10.

[`bench/lean-smt-pre/setup.sh`](../bench/lean-smt-pre/setup.sh) sets Lake's
`precompileLibrary` on `Smt`, a one-line patch to lean-smt's lakefile. The
shared library needs only Lean, Qq, lean-auto and cvc5 as native code, so it
builds in seconds. A file that imports `Smt` then loads it, as the dynamic
loader's trace confirms.

| goal | lean-smt | compiled | gain | `+native` | compiled `+native` | gain |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| chain 128 | 16.5 | 15.6 | 1.06× | 7.63 | 7.16 | 1.07× |
| chain 256 (raised) | 60.5 | 58.8 | 1.03× | 25.5 | 24.5 | 1.04× |
| mixed 128 | 12.9 | 12.4 | 1.05× | 6.18 | 5.58 | 1.11× |
| pigeonhole 6 | 8.63 | 7.72 | 1.12× | 8.73 | 7.56 | 1.15× |
| pigeonhole 7 (raised) | 15.7 | 13.8 | 1.13× | 15.2 | 14.6 | 1.04× |
| diamonds 8 | 7.55 | 4.84 | 1.56× | 14.8 | 11.6 | 1.28× |
| diamonds 10 (raised) | 33.7 | 25.7 | 1.31× | 69.7 | 59.2 | 1.18× |
| diamonds 12 (raised) | 198 | 161 | 1.23× | 417 | 353 | 1.18× |

- **It buys 1.0–1.3× on arithmetic and pigeonhole, and 1.2–1.6× on diamonds.**
  Nothing else changes: verdicts, limits, memory and axioms are the same.
- **The expectation that `+native` would gain most did not hold.** Profiles put
  only about 26% of `+native`'s time in the kernel on chain 128 and diamonds 8,
  yet precompiling gained it just 1.07× and 1.28× there. So most of the rest is
  not lean-smt's own code either. The likeliest place is Lean itself, which is
  native code already: its elaborator, and the compiler that `+native` runs on
  each native step. At default limits on diamonds 10, interpreted `+native`
  runs out of heartbeats in that compiler. This run does not profile it.
- **The two sides now run their solving and checking code the same way.**
  lean-smt's whole tactic, like Hermeneia's producers, runs as native code.
  Hermeneia's own tactic code (reading the goal, building the proof) is still
  interpreted, so if anything the comparison now favours lean-smt.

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

### What changed from 2026-12-06 to 2026-12-10

**The two dates' seconds do not compare directly.** lean-smt is the same
version in both, yet its default mode took 1.2–1.5× longer on 2026-12-10 on
every goal above 5 s. The cause was not found. The 2026-12-10 times are
therefore, if anything, pessimistic beside the older ones.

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

- **It helps arithmetic-heavy proofs by up to about 2.4×** (chain 256 raised:
  60.5 → 25.5 s; chain 128 and mixed 128: about 2.1×). It does nothing for
  pigeonhole, which has no arithmetic. It is about 2× slower on diamonds, where
  each of many small steps compiles its own definition.
- **It narrows the gap on arithmetic and does not close it:** `kairos` is ~18×
  faster instead of ~38× on chain 128, and ~80× instead of ~190× on chain 256
  (raised).
- **Precompiled, it gains another 1.03–1.3×** ([above](#precompiled-lean-smt)).
- **On lean-smt's own suite it proves exactly what the default mode proves:**
  the same 217 of 236 sites.
- **The trust comparison changes in form, not class.** With `+native`,
  lean-smt also trusts the compiler, but only for those three kinds of step.
  Hermeneia trusts it for the whole check.

Older results and method: [`docs/comparison.md`](comparison.md) (2026-12-05).

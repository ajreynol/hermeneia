# Results (2026-12-06)

> Measured with Telos and Kairos running in Lean's interpreter. Since the pins
> of 2026-12-10 they run as native code; nothing here has been rerun since.

All figures: 2026-12-06, one machine, Lean v4.36.0, best of three runs, time
above the imports (about 2.2 s for every route). Raw data:
[`bench/compare-2026-12-06.txt`](../bench/compare-2026-12-06.txt),
[`…-raised.txt`](../bench/compare-2026-12-06-raised.txt),
[`probes/lean-smt-demand/sites-2026-12-06-c19.json`](../probes/lean-smt-demand/sites-2026-12-06-c19.json).

## Coverage: lean-smt's own test suite

Every `smt` call in lean-smt's tests, with the tactic swapped in
([`probes/lean-smt-demand/`](../probes/lean-smt-demand/README.md)):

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
100000, no heartbeat limit, every route alike).

| family | size | `telos` | `kairos` | lean-smt | best speedup |
| --- | ---: | ---: | ---: | ---: | ---: |
| linear chain (`Int`) | 64 | 0.54 | 0.47 | 2.62 | 5.6× |
| | 128 | 1.23 | 1.12 | 10.26 | 9.2× |
| | 256 | 3.46 | 2.95 | fails; 39.8 raised | 13× |
| | 512 | 11.05 | 9.46 | fails; 157 raised (25 GB, 2026-12-05) | 17× |
| linear chain (`ℝ`) | 64 | 0.69 | 0.81 | 4.53 | 6.6× |
| | 128 | 1.47 | 1.57 | fails | — |
| pigeonhole | 5 | 0.30 | 0.47 | 1.28 | 4.3× |
| | 6 | 0.73 | 2.11 | 5.21 | 7.1× |
| | 7 (raised) | 2.96 | 14.0 | 12.3 | 4.2× |
| diamonds (case splits) | 8 | 2.86 | 2.26 | 4.60 | 2.0× |
| | 10 | fails; 28.2 raised | 9.87 | 24.5 | 2.5× |
| | 12 (raised) | 348 | 45.6 | 133 | 2.9× |

- **Small goals** (72 in the comparison suite): every route between 0 and
  0.5 s. Differences below 0.2 s are noise.
- **Where each tactic loses.** `kairos` is level with lean-smt on pigeonhole 7
  (cvc5's proof is large to check); `telos` is 2.6× slower on diamonds 12
  (its search is weaker on case splits).
- **Why the gap grows.** lean-smt rebuilds a kernel term the size of cvc5's
  proof; the Hermeneia tactics check one Boolean. Telos and Kairos ran in
  Lean's interpreter here: a compiled `telos` was 20–65× faster on diamonds,
  so precompiled producers are the largest remaining lever (a projection; the
  pins of 2026-12-10 have them, not yet measured).
- **Not measured.** Strings, arrays and datatypes (outside the fragment);
  compiled producers at the pinned commits; interactive use.

### lean-smt's native mode (2026-12-07)

All lean-smt figures above are its default mode, which trusts only the kernel.
lean-smt also has an opt-in `smt +native`. It runs three kinds of step as
compiled code instead of in the kernel:
- polynomial normalisation over `Int`, `ℚ` and `ℝ`;
- `evaluate`;
- `absorb`.

Every other step is still rebuilt as a kernel-checked term. Each native step
adds its own axiom, by the same mechanism as `native_decide`. A proof of
diamonds 8 ends with about 1,000 such axioms. A Hermeneia proof has exactly one.

Default and native modes run side by side
([`bench/compare-2026-12-07-native.txt`](../bench/compare-2026-12-07-native.txt);
the machine was under heavy load, so compare within a row only):

| family | size | lean-smt | lean-smt `+native` | native / default |
| --- | ---: | ---: | ---: | ---: |
| linear chain (`Int`) | 64 / 128 | 5.21 / 11.57 | 3.71 / 8.70 | 0.71 / 0.75 |
| linear chain (`ℝ`) | 64 | 4.98 | 2.95 | 0.59 |
| mixed | 64 / 128 | 2.80 / 9.67 | 1.55 / 4.71 | 0.55 / 0.49 |
| pigeonhole | 5 / 6 | 3.75 / 10.18 | 3.33 / 10.71 | ~1 (no arithmetic) |
| diamonds | 6 / 8 | 2.90 / 6.09 | 4.12 / 11.46 | 1.4 / 1.9 |
| | 10 | 26.2 | fails (heartbeats, in the compiler) | — |

- **Native mode helps arithmetic-heavy proofs by up to 2×.** It does nothing
  for propositional proofs. It is slower on many small normalisation steps
  (diamonds), because each step compiles its own auxiliary definition.
- **It does not change the comparison's conclusion.** Hermeneia's own runs
  are on a different, unloaded day, so the following estimate scales the
  table above by each row's native/default ratio. On chain 128, lean-smt
  native would be about 7.7 s against `kairos`'s 1.1 s, a 7× gap where
  default mode's is 9×.
- **The trust comparison changes in form, not class.** With `+native`,
  lean-smt also trusts the compiler, but only for those three kinds of step.
  Hermeneia trusts it for the whole check.

Older results and method: [`docs/comparison.md`](comparison.md) (2026-12-05).

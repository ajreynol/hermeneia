# Three provers for Lean goals: `telos`, `kairos`, lean-smt

> The speeds here are from 2026-12-05, with Telos and Kairos running in Lean's
> interpreter. Both now run as native code and have been measured again, on
> 2026-12-10: [`results.md`](results.md) has the current figures.

2026-12-05. One machine, one set of goals, three tactics that start from the
same Lean goal and end in a kernel-checked theorem. Raw results:
[`bench/compare-2026-12-05.txt`](../bench/compare-2026-12-05.txt) and
[`…-raised.txt`](../bench/compare-2026-12-05-raised.txt) (with JSON beside them);
the harness is [`bench/compare.py`](../bench/compare.py).

## 1. Short answer

**Yes, Telos is usable as a theorem prover in its own right.** `telos` is a
tactic ([`HermeneiaTelos/Prover.lean`](../Instances/HermeneiaTelos/Prover.lean)).
It reads the goal, runs Telos's solver *inside Lean* and closes the goal. It
needs no external process and no proof certificate. Its soundness rests on
Telos's own `solve_unsat_correct` (standard axioms) and Hermeneia's `refute`
(standard axioms), plus one `native_decide`. `kairos` is the same tactic with
cvc5 + Kairos as the producer
([`HermeneiaKairos/Prover.lean`](../Instances/HermeneiaKairos/Prover.lean)).

On these tests the two Hermeneia tactics prove the same goals as each other.
As goals grow they are faster than lean-smt:
- **linear chains:** 4–19×.
- **case-split problems:** the better of the two is 3–8× faster. But each loses
  somewhere: `kairos` is slower than lean-smt on pigeonhole n=7, and `telos` is
  3× slower on diamonds n=12. lean-smt is the one that needs only the
kernel.

On coverage, after the work in [`tactics-roadmap.md`](tactics-roadmap.md) §4
(`Nat`, `Bool`, `if`, division by constants, `abs`, divisibility,
uninterpreted functions of any arity), the two Hermeneia tactics prove all 49
valid integer test goals; lean-smt proves 37. On real arithmetic (C8) they
prove 15 of 15 small goals against lean-smt's 11, and every real chain up to
n=128, where lean-smt fails at 128. No route proves any of the false goals
(§4).

**Correction (2026-12-05).** Until C8, the lean-smt project imported only
`Smt`, not `Smt.Real`, so goals needing its real reconstruction failed for
that reason alone. `lin_solve`, `parity` and `nat_parity` were counted as
lean-smt failures ("Failed to reconstruct sort Real"); with `Smt.Real`
imported it proves all three. The figures below are the corrected ones
([`compare-2026-12-05-c8.txt`](../bench/compare-2026-12-05-c8.txt)).

## 2. How each route works

All three tactics take hypotheses ⊢ `False`. A goal that is not `False` is
negated first.

| | `telos` | `kairos` | `smt` (lean-smt `253c923`) |
| --- | --- | --- | --- |
| reads the goal | Hermeneia's reifier ([`Reify.lean`](../Instances/HermeneiaCpc/Reify.lean)) | the same | lean-smt's translation |
| solver | **Telos, run inside Lean** | **cvc5 1.4.3.dev**, an external process at elaboration | cvc5 1.3.2, linked through FFI |
| what Lean checks | `checkT`: Telos answers `unsat`, and the term its theorem is about consists of conjuncts of the hypotheses | `checkK`: cvc5's CPC proof parses, Kairos accepts it, its translation checks, and its assumptions consist of conjuncts of the hypotheses | a Lean proof reconstructed step by step from cvc5's proof |
| how it is checked | `native_decide` (one Boolean) | `native_decide` (one Boolean) | the kernel |
| theorems relied on | `Telos.solve_unsat_correct`, `Reflect.refute` | `Kairos.Soundness.correct___kairos_check`, `Reflect.refute` | lean-smt's reconstruction lemmas |
| axioms of a proved goal | standard + `<goal>._native.native_decide.ax` | standard + `<goal>._native.native_decide.ax` | **standard only** |
| untrusted | the reifier; the constant-name table | the reifier; cvc5; the name table | cvc5 |

**The shared part, proved once.**
[`Reflect.lean`](../Instances/HermeneiaCpc/Reflect.lean) is proof by
reflection, in the style of `bv_decide`:
- Hypotheses are read into a syntax `BForm`, whose denotation *is* the
  hypothesis: the kernel checks that `AllHold vp vz hyps` unfolds to the
  hypotheses.
- `decode` maps the SMT term a producer refuted back to the goal's atoms.
  `decode_sound` proves it agrees with `nEval` (axioms `propext` and
  `Quot.sound`).
- `refute` proves the rest: a passing `checkCore`, together with *any*
  producer's `eo_satisfiability t false`, contradicts the hypotheses **for
  every assignment** of their atoms. Standard axioms.

Each producer adds about 30 lines: its check function and a 5-line soundness
theorem that applies its own correctness theorem.

**The fragment** is `∧ ∨ ¬ → ↔ True False` and `= ≠ < ≤ > ≥` on `Int`, `+ - *`
and negation, and literals. Any other proposition is a Boolean atom and any
other integer term an integer atom, so `x % 2 = 1 ∧ x % 2 = 0` is still proved
(§4).

## 3. Method

- **What is timed.** Each goal is one theorem in its own file, and the three
  files differ only in the tactic. The time is `lake lean` on that file (read,
  solve, check, kernel), minimum of three runs. From it is subtracted the
  minimum of five runs of a file with the imports alone: `telos` 2.08 s,
  `kairos` 1.87 s, `smt` 1.06 s. Differences below about 0.2 s are noise.
- **Limits.** Default limits (`maxRecDepth`, `maxHeartbeats 200000`) unless
  marked *raised*: `maxRecDepth 100000` and `maxHeartbeats 0` for every route
  alike. Timeouts: 300 s by default, 900 s raised.
- **Pins.**
  - Telos `11f2d74`, Kairos `e98c461`, Logos `926cb3a` / `0fddfb6`, Lean
    v4.36.0.
  - lean-smt fetches its own cvc5 (1.3.2); `kairos` uses the local cvc5
    1.4.3.dev (`a307c0f79e`). These are **not the same cvc5**.
- **lean-smt** is given every hypothesis by name: `smt [h0, h1, …]`.

## 4. Coverage: thirteen small goals

Every passing time here is below 0.3 s on every route, so only pass/fail is
reported.

| goal | what it tests | `telos` | `kairos` | `smt` |
| --- | --- | :-: | :-: | :-: |
| `lin_solve`: `2x+3y=7`, `x−y=1` ⊢ `x=2` | linear equations, goal not `False` | ✓ | ✓ | ✓ (✗ without `Smt.Real`) |
| `parity`: `2x = 2y+1` | integer reasoning | ✓ | ✓ | ✓ (✗ without `Smt.Real`) |
| `neg_lits` | negative literals | ✓ | ✓ | ✓ |
| `ne_cases`: `0≤x≤2`, `x≠0,1,2` | disequalities | ✓ | ✓ | ✓ |
| `iff_chain` | `↔`, propositional | ✓ | ✓ | ✓ |
| `not_iff` | propositional | ✓ | ✓ | ✓ |
| `imp_arith`: `p → x≥5`, `¬p → x≥7` ⊢ `x≥5` | Boolean structure over arithmetic | ✓ | ✓ | ✓ |
| `mod_atoms`: `x%2=1`, `x%2=0` | a term outside the fragment, as an atom | ✓ | ✓ | ✗ unsolved goals |
| `nonlin_sq`: `x*x < 0` | nonlinear | ✓ | ✓ | ✓ |
| `nonlin_pos`: `x>0`, `y>0`, `x*y≤0` | nonlinear | ✓ | ✓ | ✓ |
| `distrib`: `x*(y+z) ≠ x*y+x*z` | polynomial identity | ✓ | ✓ | ✓ |
| `uf_congr`: `x=y`, `f x ≠ f y` | uninterpreted function | ✓ | ✓ | ✓ |
| `not_a_theorem`: `x<y` ⊢ `y<x+1` | **false**: everything must fail | ✗ | ✗ | ✗ |

Score: `telos` 12/12, `kairos` 12/12, lean-smt 11/12, with no false theorem
proved by any route. lean-smt's one failure is `%`. (Before the correction
above it was 9/12: lean-smt routes integer reasoning through its real
reconstruction, which the bench project had not imported.)

- **`uf_congr` before the coverage work:** it failed on both Hermeneia routes.
  `f x` and `f y` were separate atoms, so cvc5 answered `sat` and Telos found
  no refutation.
- **After:** both prove it, through the function symbols in `Fragment.lean`.

### The coverage suite (`compare.py --suites coverage`)

40 goals for the reader and fragment extensions: 37 valid, 3 false
([`compare-2026-12-05-c8.txt`](../bench/compare-2026-12-05-c8.txt)).
Every passing time is below 0.35 s.

| group | goals | `telos` | `kairos` | `smt` |
| --- | ---: | :-: | :-: | :-: |
| `Nat`: comparison, `0 ≤ n`, truncated `-`, `%`, `/`, parity, `succ` | 8 | 8 | 8 | 6 (fails `%`, `/`) |
| `Int` `%` and `/` by constants | 2 | 2 | 2 | 0 |
| `if`, `max`, `min` | 3 | 3 | 3 | 1 (fails `max`, `min`) |
| `Bool`: `&&`, `decide`, `==`, `!` | 4 | 4 | 4 | 4 |
| uninterpreted functions and predicates (unary to ternary, nested, with arithmetic, with a `Nat` argument, division by a variable) | 9 | 9 | 9 | 8 (fails division by a variable) |
| C7: `abs`, divisibility on `Int` and `Nat` | 4 | 4 | 4 | 0 (`abs` and `∣` fail to translate: "incorrect number of universe levels") |
| C7: `Prop`-valued `if`; functions with four arguments, a `Prop` or `Nat` argument, a `Nat` or `Bool` result | 7 | 7 | 7 | 7 |
| **false goals**: a function that is not injective, a predicate at another point, `a - b + b = a` on `Nat` | 3 | rejected | rejected | rejected |

So 37/37 for both Hermeneia tactics, against 26/37 for lean-smt. That gives
49/49 against 37/49 over §4's two tables together.

### Real arithmetic (`compare.py --suites reals,rchain`)

Added with C8 ([`tactics-roadmap.md`](tactics-roadmap.md) C8). 17 small goals,
15 valid and 2 false, and real chains `xᵢ + 1 ≤ xᵢ₊₁`, `xₙ < x₁ + n − 1`.
Net seconds, best of 3.

| goal | what it tests | `telos` | `kairos` | `smt` |
| --- | --- | :-: | :-: | :-: |
| `r_cycle`, `r_solve`, `r_div_const`, `r_dense`, `r_ineq_sys` | linear real arithmetic, `x / 3`, `(x + y) / 2` | ✓ | ✓ | ✓ |
| `r_decimal`: `2x = 1` ⊢ `x = 0.5` | decimal numeral | ✓ | ✓ | ✗ "cannot translate 5" |
| `r_convex`: `a ≤ t·a + (1 − t)·b` | nonlinear | ✓ | ✓ | ✓ |
| `r_abs`, `r_max` | `abs`, `max` | ✓ ✓ | ✓ ✓ | ✓ ✗ (`max`: universe levels) |
| `r_uf`, `r_uf_mixed` | real functions, a mixed `ℝ → ℤ → ℝ` one | ✓ | ✓ | ✓ |
| `r_div_var`: `y = z`, `x / y ≠ x / z` | division by a variable | ✓ | ✓ | ✗ `poly_norm` |
| `mix_cast`, `mix_half` | `ℤ → ℝ` casts; `2·↑n = 1` needs integrality | ✓ | ✓ | ✓ |
| `mix_nat`: `(n : ℝ) < 0` | `ℕ → ℝ` cast | ✓ | ✓ | ✗ universe levels (`Nat.cast`) |
| **false**: `x < y` ⊢ `y ≥ x + 1`; `x / x = 1` | true over `ℤ` / except at 0 | rejected | rejected | rejected |

15/15 for both Hermeneia tactics, 11/15 for lean-smt. Every passing time is
below 0.5 s.

| real chain n | `telos` | `kairos` | `smt` |
| ---: | ---: | ---: | ---: |
| 2 | 0.05 | 0.28 | 0.24 |
| 8 | 0.24 | 0.39 | 0.27 |
| 32 | 0.28 | 0.54 | 1.30 |
| 64 | 0.66 | 0.96 | 4.17 |
| 128 | 1.49 | 1.87 | ✗ `simp` failed |

The real chains scale as the integer ones do (§5): about linearly for the
Hermeneia tactics, faster-growing for lean-smt.

What the Hermeneia tactics do differently is **preprocessing**: `Nat`
comparisons and `Bool` facts are rewritten, and facts about atoms are added
(`0 ≤ ↑n`, the two branches of an `if`, `omega`'s division identities). Each of
these is a proved step. The solvers see plain integer arithmetic with
uninterpreted functions.

## 5. Scaling

Seconds above the imports, default limits. ✗ = error, T/O = timeout.

**Linear chains** (`x₁<x₂<…<xₙ<x₁+(n−1)`, integer-infeasible):

| n | `telos` | `kairos` | `smt` |
| ---: | ---: | ---: | ---: |
| 8 | 0.08 | 0.19 | 0.14 |
| 32 | 0.36 | 0.37 | 0.85 |
| 64 | 0.66 | 0.55 | 2.62 |
| 128 | 1.20 | 1.01 | 11.19 |
| 256 | ✗ recursion depth; **3.17** raised | ✗; **2.39** raised | ✗; **37.72** raised |
| 512 | ✗; **10.11** raised | ✗; **8.21** raised | ✗; **156.66** raised, 25 GB |

**Pigeonhole** (`n+1` pigeons, `n` holes, propositional):

| n | `telos` | `kairos` | `smt` |
| ---: | ---: | ---: | ---: |
| 4 | 0.25 | 0.23 | 0.43 |
| 5 | 0.32 | 0.45 | 1.28 |
| 6 | 0.69 | 1.70 | 5.24 |
| 7 (raised) | **3.78** | 12.13 | 11.53 |

**Diamonds** (`x₀=0`, each step `+1` or `+2`, `xₙ > 2n`: case splits over
arithmetic):

| n | `telos` | `kairos` | `smt` |
| ---: | ---: | ---: | ---: |
| 4 | 0.31 | 0.27 | 0.32 |
| 6 | 0.60 | 0.60 | 1.05 |
| 8 | 2.95 | 2.10 | 4.58 |
| 10 | ✗ heartbeats; **23.73** raised | **8.65** | 23.85 |
| 12 (raised) | 388 | **42.3** | 128 |

Memory: `telos` and `kairos` stay at 4.2–5.6 GB, most of it the imported
Logos. lean-smt ranges from 1.8 GB at small sizes to 7.8 GB (chain256), 14.9 GB
(diamonds12) and 25 GB (chain512).

### Ratios against lean-smt

lean-smt's time divided by the route's: above 1× means faster than lean-smt.
Only goals every route proved are included.

| goal | `telos` | `kairos` |
| --- | ---: | ---: |
| chain 64 | 4.0× | 4.8× |
| chain 128 | 9.3× | 11× |
| chain 256 (raised) | 12× | 16× |
| chain 512 (raised) | 15× | 19× |
| pigeonhole 5 | 4.0× | 2.8× |
| pigeonhole 6 | 7.6× | 3.1× |
| pigeonhole 7 (raised) | 3.1× | 0.95× |
| diamonds 8 | 1.5× | 2.2× |
| diamonds 10 (`telos` raised) | 1.0× | 2.8× |
| diamonds 12 (raised) | **0.33×** | 3.0× |
| **geometric mean** | **≈3.6×** | **≈4.4×** |
| geometric mean without chains | ≈2× | ≈2× |

**In short:**
- **Small goals (under about 0.3 s):** about 1×, inside the noise. The Hermeneia
  imports load about 1 s slower per file (2.0 s against 1.06 s), so on a few
  tiny goals lean-smt is quicker end to end.
- **Linear integer arithmetic at scale:** 10–20× for both routes.
- **Propositional and case-split problems:** 2–4×. Each route has a family
  where it is about 1× or below.
- **The skew:** linear chains suit the Hermeneia routes and supply all the
  double-digit ratios.
- **Coverage is not in the means.** lean-smt failed 3 of the 12 valid small
  goals, the Hermeneia routes 1 (§4).
- **Trust is not in the means either.** The speed is bought with
  `native_decide`, which puts the compiler in the trust base.

**Projection, made before it was measured.** If Telos, Kairos and Logos
precompiled their modules (§8.1):
- The interpreted part would run 20–65× faster (§6).
- The fixed costs would stay: reading the goal, the tactic and the kernel, about
  1.5 s at chain256.
- That suggests roughly 10–20× over lean-smt on solve-heavy goals, including the
  diamonds cases near 1× today, and less gain on chains, where the fixed costs
  dominate.

**Measured 2026-12-10** ([`results.md`](results.md)), with newer producers as
well as native code: 21–51× over lean-smt on the larger diamonds, above the
projection, and 1.0–1.3× faster than before on chains 256 and 512, where fixed
costs dominate as expected.

## 6. Where the time goes

- **Telos and Kairos run in Lean's interpreter** at the commits measured here.
  They are precompiled from the pins of 2026-12-10 on.
  - `native_decide` evaluates the check with the interpreter, and none of
    Telos, Kairos or Logos precompiles its modules.
  - The profile of `diamonds10` under `telos` shows 23.7 s of 26 s in
    "interpretation".
  - A compiled `telos` binary (a local build from 2026-12-02, not the pinned
    commit) solves the same problems in 0.13 s (n=8), 0.68 s (n=10) and 6.1 s
    (n=12): roughly **20–65× faster** (2.95 s → 0.13 s, 23.7 s → 0.68 s, 388 s → 6.1 s).
  - This is the largest single lever, and it is in the producers' build
    configuration, not in their algorithms (§8).
- **cvc5 is cheap, and its proofs are large.**
  - cvc5 alone takes 0.14 s on chain512 (6,171 steps), 0.33 s on php7 (21,691
    steps), 0.51 s on diamonds10 (76,054 steps) and 3.35 s on diamonds12
    (344,392 steps, 26 MB).
  - The rest of `kairos`'s time is Kairos checking those steps, also
    interpreted.
  - At diamonds16 the printed proof is 549 MB (`--dag-thresh=0`, needed for
    Logos's parser) and takes 80 s just to print. **The diamonds family is
    exponential in proof size for this route.** Telos, which keeps no proof,
    is exponential there too, as the 388 s at n=12 shows.
- **`telos` against `kairos`.** On problems Telos's search handles well
  (chains, pigeonhole), it is level with or faster than cvc5 + Kairos. Where
  cvc5's search is much better (diamonds), checking cvc5's proof beats running
  Telos's search, even though Kairos checks every step.
- **lean-smt** spends its time in reconstruction: kernel-checkable terms the
  size of the proof. That costs time and memory, growing faster than linearly
  on chains (0.85 s → 11.2 s → 37.7 s → 157 s as n doubles), and it is what
  buys the standard-axioms-only result.
- **The default limits** stop every route at chain256. For `telos` and `kairos`
  the recursion depth is used up elaborating terms the size of the goal, not
  by the producer: with the limit raised, chain256 takes 3.2 s (1.4 s solving,
  0.8 s tactic, 0.7 s kernel).

## 7. What this does and does not show

**Shows:**
- Telos is a working, sound-by-construction decision procedure for
  quantifier-free Boolean + integer goals in Lean, with no external tools.
- Reflection gives both Hermeneia routes a fixed, small trusted core: one
  generic theorem plus each producer's own theorem.
- On these families, the Hermeneia routes are faster at scale and use a third
  to a fifth of lean-smt's memory at the largest sizes. The price is the
  compiler (`native_decide`) in the trust base.

**Does not show:**
- **Breadth.** Five families plus 69 small goals, all quantifier-free over
  `Int`, `Nat`, `Bool`, `ℝ` and uninterpreted functions. Nothing on
  bit-vectors, strings, arrays or quantifiers, where lean-smt and cvc5 are
  strong and the Hermeneia fragment has nothing.
- **Same solver.** The two cvc5s differ (1.3.2 against 1.4.3.dev), so some of
  lean-smt's failures may be its cvc5's proofs.
- **Compiled speeds.** Every Telos/Kairos number here is interpreted; for
  compiled ones see [`results.md`](results.md).
- **Interactive use.** No measurement of error messages, of partial goals, or
  of what happens on `sat` beyond failing.

## 8. Next steps

*As they stood on 2026-12-05. What is open now is in [`todo.md`](todo.md).*

The design choices behind these tactics, and the plans below in more detail
(with the options for removing `native_decide`), are in
[`tactics-roadmap.md`](tactics-roadmap.md).

1. **Precompile the producers (proposal to Telos, Kairos and Logos).** *Done
   by them and measured, 2026-12-10 ([`results.md`](results.md)).*
   - `precompileModules` (or a shipped shared library) would let
     `native_decide` call compiled code.
   - On §6's evidence this is a 20–65× gain on the solving and checking. It adds
     the C compiler that comes with Lean to what `native_decide` trusts.
   - A person would carry this. Hermeneia can measure it only once a producer
     offers it.
2. **Raise `maxRecDepth` inside the tactics.** The depth is spent on goal-sized
   terms, and a tactic can raise it locally; this would make chain256/512 pass
   at default settings.
3. ~~**Uninterpreted functions**~~ — done, with `Nat`, `Bool`, `if` and
   division by constants ([`tactics-roadmap.md`](tactics-roadmap.md) §4).
4. **Kernel-only checking.** The trust contrast with lean-smt goes away only if
   the check reduces in the kernel. That is the open item from
   [`replay.md`](replay.md) (`__eo_state_is_closed` is stuck in the kernel),
   and it would trade the speed shown here for the trust lean-smt has.
5. **The lean-smt failures** (`%`, `max`/`min`, `abs`, `∣`, `ℕ → ℝ` casts,
   decimals, division by a variable) are worth
   a report upstream, after rechecking with a matched cvc5. Hermeneia does not
   file it.

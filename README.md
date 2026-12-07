# Hermeneia

Hermeneia proves Lean goals with an SMT solver whose answer is checked against
a **formally verified semantics of SMT-LIB**, and compares the result with
[lean-smt][lean-smt].

It pursues **two reconstruction strategies** that share one bridge into Lean:

- **`telos`**: run [Telos][telos], a verified SMT solver written in Lean,
  *inside* Lean. Its `unsat` answer is itself a theorem.
- **`kairos`**: run cvc5 as an external process, and check its CPC proof inside
  Lean with [Kairos][kairos], a fast proof checker proven to refine
  [Logos][logos].

Both are working Lean tactics today.

## Executive summary (2026-12-06)

| | `telos` | `kairos` | lean-smt |
| --- | ---: | ---: | ---: |
| **lean-smt's own test suite** (236 goals, 10 areas) | 220 | **221** | 217 |
| **Hermeneia's comparison suite** (64 valid goals, 8 false) | **64** | **64** | 48 |
| **Tactic test suites** (144 goals each) | 144 | 144 | — |
| **Scaling families** (4 families, 25 sizes) | fastest on chains, pigeonhole | fastest on case splits | slowest at scale |
| **False goals proved** | 0 | 0 | 0 |
| **Trusted base** | kernel + compiler | kernel + compiler | kernel only |

- **Coverage.** Both tactics prove more of lean-smt's own test suite than
  lean-smt does: `Int`, `Nat`, `ℚ`, `ℝ`, `Bool`, bit-vectors, uninterpreted
  functions and sorts, and quantifiers. They prove 13 goals lean-smt cannot
  (bit-vector rewrites); lean-smt proves 9 they cannot (polymorphic `Set`
  goals, two `∃ x : ℚ` goals, one hard EUF problem, one lean-smt-only
  definition).
- **Speed.** Small goals take about 0.2 s on every route. As goals grow the
  Hermeneia tactics pull ahead: **8–9× on linear chains** (128 hypotheses:
  1.1 s against 10.3 s), **2–7× on propositional and case-split problems**, and
  goals up to 512 hypotheses pass at Lean's default limits, where lean-smt
  stops at 256. Each tactic has one family where it is not faster: `kairos` on
  large pigeonhole problems, `telos` on large case splits.
- **Memory.** 4–6 GB for both tactics at every size; lean-smt reaches 8–25 GB
  on the largest goals.
- **Trust.** The price of the speed: each proof ends in one `native_decide`,
  which trusts the Lean compiler. lean-smt rebuilds a kernel proof and trusts
  only the kernel. Everything else (the bridge, the reflection theorem, both
  producers) is proved with standard axioms.
- **Maturity.** A research prototype: interpreted producers (a compiled build
  would be 20–65× faster on solving), a ~2 GB dependency, no CI build.

## Results

All figures: 2026-12-06, one machine, Lean v4.36.0, best of three runs, time
above the imports (about 2.2 s for every route). Raw data:
[`bench/compare-2026-12-06.txt`](bench/compare-2026-12-06.txt),
[`…-raised.txt`](bench/compare-2026-12-06-raised.txt),
[`probes/lean-smt-demand/sites-2026-12-06-c19.json`](probes/lean-smt-demand/sites-2026-12-06-c19.json).

### Coverage: lean-smt's own test suite

Every `smt` call in lean-smt's tests, with the tactic swapped in
([`probes/lean-smt-demand/`](probes/lean-smt-demand/README.md)):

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

### Coverage: Hermeneia's comparison suite

| suite | goals | `telos` | `kairos` | lean-smt |
| --- | ---: | ---: | ---: | ---: |
| small valid goals (linear, parity, `%`, nonlinear, UF) | 12 | 12 | 12 | 11 |
| `Nat`, `/` `%`, `if`/`max`/`min`/`abs`, `∣`, `Bool`, UF of any arity | 37 | 37 | 37 | 26 |
| real arithmetic (decimals, `/`, mixed `ℤ`/`ℝ`, real UF) | 15 | 15 | 15 | 11 |
| **false goals** (must all fail) | 8 | rejected | rejected | rejected |

lean-smt's failures here are `%` and `/`, `max`/`min`/`abs`, `∣`, `ℕ → ℝ`
casts, decimals and division by a variable. The Hermeneia tactics win them
through proved preprocessing before the solver runs.

### Speed at scale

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
  proof; the Hermeneia tactics check one Boolean. Telos and Kairos run in
  Lean's interpreter today: a compiled `telos` was 20–65× faster on diamonds,
  so precompiled producers are the largest remaining lever (a projection).
- **Not measured.** Strings, arrays and datatypes (outside the fragment);
  compiled producers at the pinned commits; interactive use.

Older results and method: [`docs/comparison.md`](docs/comparison.md) (2026-12-05).

## How it works

Every route starts from a Lean goal and ends in a kernel-checked theorem. A
goal that is not `False` is negated first, so each tactic works on
hypotheses ⊢ `False`.

```
                  Lean goal:  h₁ … hₙ ⊢ False
                               │
                  Reify: read the hypotheses into a syntax BForm
                  whose denotation is the hypotheses        (checked by the kernel)
                               │
            ┌──────────────────┴───────────────────┐
     telos: Telos solves it              kairos: cvc5 emits a CPC proof;
     inside Lean                         Kairos parses and checks it inside Lean
            │                                      │
            └──────────────────┬───────────────────┘
                               │  either way: eo_satisfiability t false
                               │  (t is unsatisfiable in Logos's SMT-LIB semantics)
                               │  ── one native_decide per goal ──
                               │
                  decode t back to the goal's atoms; check t is
                  a conjunction of the hypotheses           (decode_sound)
                               │
                  refute: one generic theorem turns any producer's
                  conclusion into ¬(h₁ ∧ … ∧ hₙ) for every assignment
                               │
                             False
```

**The shared bridge is proved once, with standard axioms only.** It consists of:

- a model for every native Boolean/integer assignment, and for uninterpreted
  functions of any arity;
- a native evaluator that agrees with Logos's evaluation;
- `refute`, which turns any producer's `eo_satisfiability t false` into a
  contradiction with the hypotheses.

Each producer adds about 30 lines: a check function, plus a short theorem that
applies the producer's own correctness theorem (`Telos.solve_unsat_correct`, or
`Kairos.Soundness.correct___kairos_check`). Both producers end in the same
semantics, so the bridge needs no change for either. Building the second one
tested that claim.

**Lean goals the tactics accept.** `∧ ∨ ¬ → ↔`, `= ≠ < ≤ > ≥`, `+ - *` on
`Int` and `Nat`, `if`, `max`, `min`, `%` and `/` by constants, `Bool`
operators, and uninterpreted functions and predicates. Any other proposition is
treated as an opaque atom, as is any other term.
[`Instances/HermeneiaTelos/ProverTest.lean`](Instances/HermeneiaTelos/ProverTest.lean)
has 30 examples:

```lean
example (x y : Int) (h1 : x < y) (h2 : y < x + 1) : False := by telos
example (a b : Nat) (h : a - b > 0) : b < a := by kairos
example (f : Int → Int) (a b : Int) (h1 : a ≤ b) (h2 : b ≤ a) (h3 : f a < f b) : False := by telos
```

### The three routes side by side

| | `telos` | `kairos` | lean-smt (`smt`) |
| --- | --- | --- | --- |
| solver | Telos, **inside Lean** | cvc5, external process | cvc5, linked through FFI |
| what Lean checks | Telos answers `unsat` on (conjuncts of) the hypotheses | cvc5's CPC proof parses, Kairos accepts it, its assumptions are (conjuncts of) the hypotheses | a Lean proof rebuilt step by step from cvc5's proof |
| how | one `native_decide` | one `native_decide` | the kernel |
| axioms of a proved goal | standard + `native_decide` | standard + `native_decide` | **standard only** |
| untrusted, but checked | reifier, constant-name table | reifier, cvc5, its proof, the parser | cvc5 |

How each tactic calls its producer, what crosses as data and what as text,
and what is not borrowed from lean-smt: [`docs/architecture.md`](docs/architecture.md).
Measured side by side: [`docs/comparison.md`](docs/comparison.md) §2.

## Trust and limits

### The `native_decide` tradeoff

This is the central issue. Both tactics end with one Boolean fact about a
computation: *the producer refutes `t`, and `t` decodes to conjuncts of the
hypotheses.* Lean can discharge that fact in two ways.

- **`native_decide`** (what the tactics use): compile and run the check, then
  admit the result as an axiom (`<goal>._native.native_decide.ax`). This
  **adds the Lean compiler and runtime to the trusted base**, in the same trust
  class as `bv_decide`.
- **The kernel** (`decide` / `rfl`): currently **stuck**, not merely slow. The
  translation side conditions now reduce in the kernel. The checker run gets
  stuck at `__eo_state_is_closed`, a function defined by well-founded
  recursion. Telos (a SAT core) and Kairos (hash tables, a mutable store) were
  not written to reduce in the kernel either.

**Why it matters more now.** In September, Logos's own soundness proof used
`native_decide` 604 times, so trusting the compiler added nothing new. **At
December's pins Logos, Kairos and Telos all certify standard axioms only.** That
makes the reflection step in Hermeneia the first link in the chain to trust the
compiler. The speedups above are bought with exactly that trust, and lean-smt
does not pay it.

**The ways out**, from [`docs/tactics-roadmap.md`](docs/tactics-roadmap.md) §3:

| option | trust | expected speed | status |
| --- | --- | --- | --- |
| **T1:** make the checker reduce in the kernel, then use `decide +kernel` | standard | slow; probably small proofs only | stuck; needs changes in Logos (proposal only) |
| **T2:** replay proofs step by step against Logos's per-rule soundness theorems | standard; soundness still comes from Logos | between today's tactics and lean-smt; unknown | **unexplored**; Hermeneia can try it alone (plan K1–K4) |
| **T3:** rebuild the proof in Lean's own logic | standard | lean-smt's | exists: it is lean-smt |
| current: `native_decide` | + compiler | fastest | built |

Meanwhile the intended positioning is that `native_decide` is the fast mode.
A proof that must be kernel-only uses lean-smt today, and T2 if it works out.
Evidence: [`docs/replay.md`](docs/replay.md) §§0 and 5,
[`docs/lean-smt.md`](docs/lean-smt.md) §4.

### What is proved, and what is not

- **Machine-checked, standard axioms:** the bridge
  ([`Bridge.lean`](Instances/HermeneiaCpc/Bridge.lean),
  [`Fragment.lean`](Instances/HermeneiaCpc/Fragment.lean)); the reflection
  theorem `refute` ([`Reflect.lean`](Instances/HermeneiaCpc/Reflect.lean)); and
  a generated classifier of all 149 `SmtTerm` constructors with no wildcard
  ([`Coverage.lean`](Instances/HermeneiaCpc/Coverage.lean)). If Logos adds a
  term constructor, the build breaks instead of the classifier silently
  misreporting coverage.
- **Plus one `native_decide` per goal:** every tactic proof, and the
  end-to-end examples for both paths
  ([`HermeneiaTelos/`](Instances/HermeneiaTelos/),
  [`HermeneiaKairos/`](Instances/HermeneiaKairos/)).
- **Not covered:** strings, arrays and datatypes, where lean-smt and cvc5 are
  strong; on reals, `to_int`/`is_int`/floor; on bit-vectors, signed
  comparisons and division, and `bvashr`. A universal over an
  uninterpreted sort is accepted only at positive polarity. The fragment
  reaches 46 of Logos's 149 `SmtTerm` constructors, including function
  application, bound variables, `exists` and bit-vectors at numeral widths.
- **Not measured:** compiled speeds at the pinned commits, interactive use
  (error messages, what happens on `sat`), and breadth beyond four goal
  families plus 42 small goals.

The full inventory, with an axiom report for each claim:
[`docs/background.md`](docs/background.md#status) and
[`docs/ledger.md`](docs/ledger.md).

### Other high-level issues

- **Dependency weight.** The tactics import Logos's proof development:
  820 files, about 690k lines, and a full build of more than two hours. Each
  pin fetches about 2 GB of prebuilt oleans from Logos CI, so that CI build is
  trusted. Building Kairos peaks at about 20 GB of memory. This is a
  distribution problem for anyone adopting the tactics, including lean-smt
  ([`docs/lean-smt.md`](docs/lean-smt.md) §5.4).
- **One Logos, one project.** Telos and Kairos are pinned only at revisions
  whose Logos is the same (now `c88e4c2`, for Telos `24ef7bf` and Kairos
  `f129cb1`), so both routes rest on one semantics, and one instance project
  holds both tactics and compiles the bridge once. Until 2026-12-06 the pins
  differed and there were two projects
  ([`docs/replay.md`](docs/replay.md) §5). The discipline means a new Telos
  or Kairos waits until the other is on its Logos.
- **Maintenance grows with what is certified, not with CPC.** The bridge
  depends on 45 declarations of the SMT-LIB semantics, 5 of the calculus, and no
  proof rules. A new CPC rule costs nothing, and a new `SmtTerm` constructor
  costs one law ([`docs/generality.md`](docs/generality.md)).
- **The seam where two translations meet.** The theorem is about the terms the
  check compares, not about what the parser produced. That takes the parser and
  the reifier out of the trusted base, but the comparison has to run for every
  goal ([`docs/replay.md`](docs/replay.md) §0).
- **There is no CI build.** CI runs only the policy check: the instance
  projects need more memory than hosted runners have (Kairos alone needs about
  15 GB to elaborate). Instead, [`scripts/pin-check.sh`](scripts/pin-check.sh)
  builds both instances and their test suites, prints the reflection
  theorems' axioms, reruns `bench/compare.py`, and writes a dated record
  `bench/pin-<date>-<commit>.txt`, to be committed with the pin.

## Next steps

In order of priority, from [`docs/tactics-roadmap.md`](docs/tactics-roadmap.md) §5:

1. **Fixed costs:** raise `maxRecDepth` locally inside the tactics, and time a
   compiled Kairos (S1, S4).
2. **Kernel-only feasibility:** survey Logos's per-rule theorems, then replay
   the one-step `p ∧ ¬p` proof with standard axioms only (K1, K2).
3. **Precompiled producers:** try `precompileModules` in the instance
   projects (S2, time-boxed). Then propose it to Telos, Kairos and Logos with
   the measured gains (S3). A person carries any such proposal.
4. **Coverage:** on lean-smt's own test suite the tactics prove 220–221 of 236
   goals against lean-smt's 217 ([`probes/lean-smt-demand/`](probes/lean-smt-demand/README.md)),
   bit-vectors included (C17, C19), and definitions unfolded by
   `@[hermeneia_unfold]` or a hint (C18).
5. **Upstream:** recheck lean-smt's failures with a matched cvc5 before anyone
   reports them.

## Repository layout

| path | what |
| --- | --- |
| [`Hermeneia/`](Hermeneia/) | The generic contract library: no Logos, no external dependencies |
| [`Instances/HermeneiaCpc/`](Instances/HermeneiaCpc/) | The bridge for Logos's CPC semantics: models, evaluator, reflection, coverage classifier |
| [`Instances/HermeneiaTelos/`](Instances/HermeneiaTelos/) | The `telos` tactic, its examples and tests (Logos `c88e4c2`, Telos `24ef7bf`) |
| [`Instances/HermeneiaKairos/`](Instances/HermeneiaKairos/) | The `kairos` tactic, its examples and tests (Logos `c88e4c2`, Kairos `f129cb1`) |
| [`bench/`](bench/) | The three-way comparison harness and dated results |
| [`probes/cpc-coverage/`](probes/cpc-coverage/) | cvc5 → CPC → `logos` on small queries |
| [`probes/lean-smt-demand/`](probes/lean-smt-demand/) | lean-smt's own test goals: what they need, and what each tactic proves (C9) |
| [`scripts/`](scripts/) | Generator for the coverage classifier |

All pins use `leanprover/lean4:v4.36.0`. [`Instances/README.md`](Instances/README.md)
explains why the instances sit outside the package build.

## Running the checks

```bash
lake build                        # contract library only; no external dependencies
Instances/check-cpc.sh --telos    # bridge, real discharge, and the telos path
Instances/check-kairos.sh         # the kairos path (≈20 GB memory)
bench/compare.py                  # telos vs kairos vs lean-smt
scripts/gen-coverage.py --check   # the classifier matches the pinned Logos
```

## Documents

| document | what it holds |
| --- | --- |
| [`docs/architecture.md`](docs/architecture.md) | **How the two tactics are built:** producers as Lean libraries, cvc5 as a subprocess, CPC as text, and the differences from lean-smt |
| [`docs/comparison.md`](docs/comparison.md) | **The three-way comparison:** coverage, scaling, memory, trust |
| [`docs/tactics-roadmap.md`](docs/tactics-roadmap.md) | Design choices; plans for speed (S), trust (T, K) and coverage (C) |
| [`docs/replay.md`](docs/replay.md) | The two replay paths, what changed in Logos since September, the R0–R5 build log |
| [`docs/lean-smt.md`](docs/lean-smt.md) | What serving lean-smt would take (September assessment, plan L0–L5) |
| [`docs/generality.md`](docs/generality.md) | The dependency boundary, and what growth costs to maintain |
| [`docs/ledger.md`](docs/ledger.md) | Per-sort and per-symbol status, semantic mismatches, pinned revisions, measurements |
| [`docs/contract.md`](docs/contract.md), [`docs/plan.md`](docs/plan.md) | The original contract design and H0–H5 plan |
| [`docs/background.md`](docs/background.md) | The charter (question, goals, out of scope) and full status inventory |
| [`bench/README.md`](bench/README.md) | Earlier producer-only timings (superseded by `comparison.md`) |

## The name

*Hermeneia* (Greek ἑρμηνεία, "interpretation") is carrying meaning from one
account into another: here, from the embedded SMT-LIB semantics into Lean's own
logic.

## How this repository is maintained

This repository is part of the **Eunoia ecosystem** and follows its shared
repository policy, kept by [kanon](https://github.com/ajreynol/kanon) in
[`docs/policy.md`](https://github.com/ajreynol/kanon/blob/main/docs/policy.md).
Its CI runs the `anoieu / policy` check at policy contract `1`.

The work is written largely by AI coding agents at a human maintainer's
direction, and the maintainer decides what is committed. That supervision is
not independent review of every line: what [Status](docs/background.md#status) calls
machine-checked rests on Lean's kernel, and what it calls measured rests on the
scripts that produced the numbers, not on a person having re-derived them.

[lean-smt]: https://github.com/ufmg-smite/lean-smt
[telos]: https://github.com/ajreynol/telos
[kairos]: https://github.com/ajreynol/kairos
[logos]: https://github.com/cvc5/logos

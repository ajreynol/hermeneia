# Hermeneia

Hermeneia proves Lean goals with an SMT solver, and checks the solver's answer
against a **formally verified semantics of SMT-LIB** ([Logos][logos]). It
offers two Lean tactics:

- **`telos`** runs [Telos][telos], a verified SMT solver written in Lean,
  *inside* Lean. Its `unsat` answer is itself a theorem.
- **`kairos`** runs cvc5 as an external process, and checks its CPC proof inside
  Lean with [Kairos][kairos], a fast proof checker proven to refine Logos.

```lean
example (x y : Int) (h1 : x < y) (h2 : y < x + 1) : False := by telos
example (a b : Nat) (h : a - b > 0) : b < a := by kairos
example (f : Int → Int) (a b : Int) (h1 : a ≤ b) (h2 : b ≤ a) (h3 : f a < f b) : False := by telos
```

More examples:
[`Instances/HermeneiaTelos/ProverTest.lean`](Instances/HermeneiaTelos/ProverTest.lean).

**What the tactics accept.** Propositional structure (`∧ ∨ ¬ → ↔`), equalities
and orders, and arithmetic over `Int`, `Nat`, `ℚ` and `ℝ`: `+ - *`, `%` and `/`
by constants, `if`, `max`, `min`, `abs` and `∣`. Also `Bool`, bit-vectors,
uninterpreted functions, predicates and sorts, and quantified hypotheses. Any
other proposition or term is an opaque atom.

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

The bridge from Logos's semantics into Lean is proved once, with standard
axioms only, and both tactics share it. Each producer adds about 30 lines on
top: [`docs/architecture.md`](docs/architecture.md).

## Compared with lean-smt

[lean-smt][lean-smt] also runs cvc5, but rebuilds its proof step by step as a
Lean term for the kernel to check. Hermeneia checks the producer's answer in a
single computation instead.

| | `telos` | `kairos` | lean-smt (`smt`) |
| --- | --- | --- | --- |
| solver | Telos, **inside Lean** | cvc5, external process | cvc5, linked through FFI |
| what Lean checks | Telos answers `unsat` on (conjuncts of) the hypotheses | cvc5's proof parses, Kairos accepts it, its assumptions are (conjuncts of) the hypotheses | a Lean proof rebuilt step by step from cvc5's proof |
| axioms of a proved goal | standard + one `native_decide` | standard + one `native_decide` | **standard only** |
| untrusted, but checked | reifier, constant-name table | reifier, cvc5, its proof, the parser | cvc5 |

Results on 2026-12-11, every route timed in one session:

| | `telos` | `kairos` | lean-smt | lean-smt, fastest |
| --- | ---: | ---: | ---: | ---: |
| lean-smt's test suite (236 goals) | 220 | **221** | 217 | 217 |
| our comparison suite (64 goals) | **64** | **64** | 48 | 48 |
| false goals proved (of 6) | 0 | 0 | 0 | 0 |
| chain, 128 hyps | 0.7 s | **0.4 s** | 16.5 s | 7.2 s |
| chain, 256 hyps, raised limits | 0.4 s | **0.3 s** | 60.5 s | 24.5 s |
| diamonds 12, raised limits | **3.4 s** | 7.8 s | 198 s | 161 s |
| largest chain at default limits | 512 | 512 | 128 | 128 |

*lean-smt* is its default mode. *Fastest* is, goal by goal, the quickest of
its default and `+native` modes, each as shipped and precompiled. Times are
seconds above the imports, best of three runs.

- **Coverage is slightly ahead, with differences both ways.** `kairos` proves 13
  of lean-smt's own goals that lean-smt does not, and lean-smt proves 9 that
  `kairos` does not.
- **Speed is a tie on small goals.** As goals grow, the better tactic is faster
  in every family timed. It is about 6× to 190× faster than lean-smt's default
  mode, and about 5× to 76× faster than lean-smt's fastest route.
- **The price is trust** (next section).

Full tables and caveats: [`docs/results.md`](docs/results.md).

## What it does not claim

- **The tactics trust the Lean compiler.** Every proof ends in one
  `native_decide`, which adds the Lean compiler to the trusted base, as
  `bv_decide` does. Logos, Kairos and Telos themselves certify with standard
  axioms only, so this is the one link that needs the compiler. lean-smt's
  default mode needs only the kernel; a proof that must be kernel-only should
  use lean-smt today. Checking in the kernel alone works for small proofs, but
  is 20–35× slower than lean-smt.
- **The fragment is not all of SMT-LIB.** Strings, arrays and datatypes are not
  covered, nor `to_int`, `is_int` and floor on reals, signed comparison and
  division and `bvashr` on bit-vectors, or `∃ x : Nat` goals.
- **Not measured:** interactive use (error messages, what happens on `sat`),
  and breadth beyond the goals above.
- **The dependency is heavy.** The tactics import Logos's proof development,
  about 690k lines, and each pin fetches about 2 GB of prebuilt files from
  Logos's CI.

The detail: [`docs/trust-and-limits.md`](docs/trust-and-limits.md).

## Running it

```bash
lake build                        # contract library only; no external dependencies
Instances/check-cpc.sh --telos    # bridge, real discharge, and the telos path
Instances/check-kairos.sh         # the kairos path (≈4 min, ≤5 GB per process)
bench/compare.py                  # telos vs kairos vs lean-smt
scripts/gen-coverage.py --check   # the classifier matches the pinned Logos
scripts/check-cvc5-pin.py         # the cvc5 pin agrees with the Logos pin
```

All pins use `leanprover/lean4:v4.36.0`. `kairos` runs the `cvc5` binary on
`PATH`, or the one set by `set_option kairos.cvc5 "<path>"`. It warns when that
binary is not the commit pinned in [`cvc5.toml`](cvc5.toml).
[`Instances/README.md`](Instances/README.md) explains how the instances are
built.

## Repository layout

| path | what |
| --- | --- |
| [`Hermeneia/`](Hermeneia/) | The generic contract library: no Logos, no external dependencies |
| [`Instances/HermeneiaCpc/`](Instances/HermeneiaCpc/) | The bridge for Logos's semantics: models, evaluator, reflection, coverage classifier |
| [`Instances/HermeneiaTelos/`](Instances/HermeneiaTelos/) | The `telos` tactic, its examples and tests |
| [`Instances/HermeneiaKairos/`](Instances/HermeneiaKairos/) | The `kairos` tactic, its examples and tests |
| [`bench/`](bench/) | The comparison harness and dated results |
| [`probes/`](probes/) | Experiments: cvc5's proofs under lean-smt's options, lean-smt's own test goals, kernel-only checking |
| [`scripts/`](scripts/) | Generator for the coverage classifier; the cvc5 pin check; the dated pin record |
| [`docs/`](docs/README.md) | Everything else, indexed in [`docs/README.md`](docs/README.md) |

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

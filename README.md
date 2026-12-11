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

Both are working Lean tactics.

**Where we are against lean-smt (2026-12-10).** The tactics prove slightly more
of lean-smt's own test suite: `kairos` 221 and `telos` 220 of 236 goals, against
217, though each side proves some the other does not. Small goals are a tie. As
goals grow, the better of the two tactics is faster in every family timed, from
about 4× to about 50×, and it is also ahead of lean-smt's opt-in `+native` mode,
which trusts the compiler for some steps. The price is trust: every Hermeneia
proof relies on the Lean compiler, where lean-smt by default needs only the
kernel. Two caveats: lean-smt was not precompiled, as our producers are, and
strings, arrays and datatypes are outside our fragment and were not compared.
Details: [`docs/results.md`](docs/results.md).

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
semantics, so the bridge needs no change for either.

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

## Results in brief (2026-12-10)

| | `telos` | `kairos` | lean-smt |
| --- | ---: | ---: | ---: |
| lean-smt's own test suite (236 goals) | 220 | **221** | 217 |
| Hermeneia's comparison suite (64 valid goals) | **64** | **64** | 48 |
| false goals proved (8) | 0 | 0 | 0 |
| linear chain, 128 hypotheses | **about 1 s** | **about 1 s** | 13.8 s (`+native` 7.3 s) |
| diamonds 12 (case splits), limits raised | **3.7 s** | 6.8 s | 189 s (`+native` 411 s) |
| largest goal passing at default limits | 512 hyps | 512 hyps | 128 hyps |
| trusted base | kernel + compiler | kernel + compiler | **kernel only** (default mode) |

- **Coverage:** `Int`, `Nat`, `ℚ`, `ℝ`, `Bool`, bit-vectors, uninterpreted
  functions and sorts, quantifiers.
- **Speed:** no measurable difference on small goals; faster than lean-smt in
  every family as goals grow, from about 4× to about 50× at the largest sizes.
- **The price:** each proof ends in one `native_decide`, which trusts the Lean
  compiler. lean-smt by default trusts only the kernel. Its opt-in `+native`
  mode trusts the compiler for arithmetic normalisation and evaluation steps.
  That mode is up to 2× faster on arithmetic and slower on case splits; the
  gap narrows (7× on the chain above) but stays
  ([`docs/results.md`](docs/results.md#lean-smts-native-mode)).
- **Like for like?** Telos and Kairos run as native code inside Lean; lean-smt
  is not precompiled, in either mode.

Full tables, per-area breakdown and caveats: [`docs/results.md`](docs/results.md).

## Trust and limits

### The `native_decide` tradeoff

This is the central issue. Both tactics end with one Boolean fact about a
computation: *the producer refutes `t`, and `t` decodes to conjuncts of the
hypotheses.* Lean can discharge that fact in two ways.

- **`native_decide`** (what the tactics use): compile and run the check, then
  admit the result as an axiom (`<goal>._native.native_decide.ax`). This
  **adds the Lean compiler and runtime to the trusted base**, in the same trust
  class as `bv_decide`. The producers are precompiled, so this includes the C
  compiler that comes with Lean.
- **The kernel** (`decide +kernel`): works for Logos, but slowly. Logos's
  checker is stuck in the kernel as shipped: 33 of its functions use
  well-founded recursion, which the kernel will not evaluate. Hermeneia
  supplies kernel-reducible copies, each proved equal to Logos's code, for the
  rules our proofs reach. With them, cvc5's propositional, arithmetic and
  case-split proofs check through Logos's soundness theorem with standard axioms
  only, 20–35× slower than lean-smt
  ([`probes/kernel-replay/`](probes/kernel-replay/README.md)). Proofs are added
  to the environment directly rather than printed as Lean source, which would
  lose sharing and take minutes to read back. Telos (a SAT core) and Kairos
  (hash tables, a mutable store) were not written to reduce in the kernel.

**Why it matters.** **At the pinned revisions, Logos, Kairos and Telos all
certify with standard axioms only.** That makes the reflection step in Hermeneia
the only link in the chain that trusts the compiler. The speedups above are
bought with exactly that trust, and lean-smt does not pay it in its default
mode. lean-smt's opt-in `+native` mode pays it too, one axiom per normalisation
step, and stays slower
([`docs/results.md`](docs/results.md#lean-smts-native-mode)).

**The ways out**, from [`docs/tactics-roadmap.md`](docs/tactics-roadmap.md) §3:

| option | trust | expected speed | status |
| --- | --- | --- | --- |
| **T1:** make the checker reduce in the kernel, then use `decide +kernel` | standard | measured: 20–35× slower than lean-smt (5–8 s on 200–400-step proofs) | **works without changing Logos** for the rules our proofs reach (K2–K5); a change to Logos's code generator would cover all rules |
| **T2:** replay proofs step by step against Logos's per-rule soundness theorems | standard; soundness still comes from Logos | first measurement: the kernel work alone, done step by step, is about 3× slower than T1 | measured, not built: no faster than T1 unless the kernel can avoid evaluating each step |
| **T3:** rebuild the proof in Lean's own logic | standard | lean-smt's | exists: it is lean-smt |
| current: `native_decide` | + compiler | fastest | built |

Meanwhile the intended positioning is that `native_decide` is the fast mode.
A proof that must be kernel-only uses lean-smt today. T1 already works for
small proofs, with no reconstruction code.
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
- **Not measured:** a precompiled lean-smt; interactive use
  (error messages, what happens on `sat`), and breadth beyond four goal
  families plus 42 small goals.

The full inventory, with an axiom report for each claim:
[`docs/background.md`](docs/background.md#status) and
[`docs/ledger.md`](docs/ledger.md).

### Other high-level issues

- **Dependency weight.** The tactics import Logos's proof development:
  820 files, about 690k lines, and a full build of more than two hours. Each
  pin fetches about 2 GB of prebuilt oleans from Logos CI, so that CI build is
  trusted. This is a distribution problem for anyone adopting the tactics,
  including lean-smt ([`docs/lean-smt.md`](docs/lean-smt.md) §5.4). Memory is
  no longer part of it: Kairos now splits its generated proofs into modules
  that build in parallel, so the whole Kairos path builds in about 4 minutes
  and no Lean process needs more than 5 GB (it peaked at 20 GB before
  2026-12-08; see [`docs/ledger.md`](docs/ledger.md#rebuilt-2026-12-05)).
- **One Logos, one project.** Telos and Kairos are pinned only at revisions
  whose Logos is the same (now `7d6ace3`, for Telos `48a7189` and Kairos
  `8c030e9`), so both routes rest on one semantics, and one instance project
  holds both tactics and compiles the bridge once
  ([`docs/replay.md`](docs/replay.md) §5). The discipline means a new Telos
  or Kairos waits until the other is on its Logos.
- **Hermeneia pins cvc5.** [`cvc5.toml`](cvc5.toml) names the cvc5 commit that
  `kairos` runs (now `e34f48e`, which pins Logos `82b5d70`; `7d6ace3`
  descends from it with the same CPC signature). The pin is Hermeneia's, not
  Kairos's: Kairos checks CPC whatever produced it, and Hermeneia is the only
  consumer that runs cvc5. cvc5 pins Logos, so the invariant is that the
  pinned cvc5's Logos is Hermeneia's, or an ancestor of it with the same
  signature; [`scripts/check-cvc5-pin.py`](scripts/check-cvc5-pin.py) checks
  it. Telos's own cvc5 pin (the cvc5 its port follows) is a default for this
  one, not a constraint. The tactic still runs a binary, `cvc5` on `PATH` or
  `set_option kairos.cvc5 "<path>"`, and warns when that binary's
  `--version` is not the pinned commit (`kairos.warnCvc5Pin` turns it off).
- **Maintenance grows with what is certified, not with CPC.** The bridge
  depends on 45 declarations of the SMT-LIB semantics, 5 of the calculus, and no
  proof rules. A new CPC rule costs nothing, and a new `SmtTerm` constructor
  costs one law ([`docs/generality.md`](docs/generality.md)).
- **The seam where two translations meet.** The theorem is about the terms the
  check compares, not about what the parser produced. That takes the parser and
  the reifier out of the trusted base, but the comparison has to run for every
  goal ([`docs/replay.md`](docs/replay.md) §0).
- **There is no CI build yet.** CI runs only the policy check. Memory was the
  reason (the Kairos path peaked at about 20 GB), and it no longer applies:
  Kairos's own CI now builds its proofs, `Soundness.lean` included, on a
  standard hosted runner in about 24 minutes. A CI build of the instances is
  now feasible but not set up. Until it is,
  [`scripts/pin-check.sh`](scripts/pin-check.sh) builds both instances and
  their test suites, prints the reflection theorems' axioms, reruns
  `bench/compare.py`, and writes a dated record
  `bench/pin-<date>-<commit>.txt`, to be committed with the pin.

## Next steps

In order of priority, from [`docs/tactics-roadmap.md`](docs/tactics-roadmap.md) §5:

1. **Hermeneia's own fixed costs** (S4). With native producers, over 90% of the
   time on a 512-hypothesis chain is Hermeneia's tactic and the kernel's check,
   not the solver or checker. Then time a precompiled lean-smt (S5).
2. **Kernel-only feasibility:** survey Logos's per-rule theorems, then replay
   the one-step `p ∧ ¬p` proof with standard axioms only (K1, K2).
3. **Coverage:** on lean-smt's own test suite the tactics prove 220–221 of 236
   goals against lean-smt's 217 ([`probes/lean-smt-demand/`](probes/lean-smt-demand/README.md)),
   bit-vectors included (C17, C19), and definitions unfolded by
   `@[hermeneia_unfold]` or a hint (C18).
4. **Upstream:** recheck lean-smt's failures with a matched cvc5 before anyone
   reports them.

## Repository layout

| path | what |
| --- | --- |
| [`Hermeneia/`](Hermeneia/) | The generic contract library: no Logos, no external dependencies |
| [`Instances/HermeneiaCpc/`](Instances/HermeneiaCpc/) | The bridge for Logos's CPC semantics: models, evaluator, reflection, coverage classifier |
| [`Instances/HermeneiaTelos/`](Instances/HermeneiaTelos/) | The `telos` tactic, its examples and tests (Logos `7d6ace3`, Telos `48a7189`) |
| [`Instances/HermeneiaKairos/`](Instances/HermeneiaKairos/) | The `kairos` tactic, its examples and tests (Logos `7d6ace3`, Kairos `8c030e9`) |
| [`bench/`](bench/) | The three-way comparison harness and dated results |
| [`probes/cpc-coverage/`](probes/cpc-coverage/) | cvc5 → CPC → `logos` on small queries |
| [`probes/lean-smt-demand/`](probes/lean-smt-demand/) | lean-smt's own test goals: what they need, and what each tactic proves (C9) |
| [`probes/kernel-replay/`](probes/kernel-replay/README.md) | Kernel-only checking of cvc5 proofs with Logos's checker and theorem, standard axioms only: works on propositional, arithmetic and case-split proofs (T1); 20–35× slower than lean-smt; a first measurement of T2 |
| [`cvc5.toml`](cvc5.toml) | The cvc5 that `kairos` runs, and the Logos commit it pins |
| [`scripts/`](scripts/) | Generator for the coverage classifier; the cvc5 pin check; the dated pin record |

All pins use `leanprover/lean4:v4.36.0`. [`Instances/README.md`](Instances/README.md)
explains why the instances sit outside the package build.

## Running the checks

```bash
lake build                        # contract library only; no external dependencies
Instances/check-cpc.sh --telos    # bridge, real discharge, and the telos path
Instances/check-kairos.sh         # the kairos path (≈4 min, ≤5 GB per process)
bench/compare.py                  # telos vs kairos vs lean-smt
scripts/gen-coverage.py --check   # the classifier matches the pinned Logos
scripts/check-cvc5-pin.py         # the cvc5 pin agrees with the Logos pin
```

## Documents

| document | what it holds |
| --- | --- |
| [`docs/architecture.md`](docs/architecture.md) | **How the two tactics are built:** producers as Lean libraries, cvc5 as a subprocess, CPC as text, and the differences from lean-smt |
| [`docs/analysis.md`](docs/analysis.md) | **Why the three routes behave as they do:** reflection against reconstruction, coverage per rule against per symbol, what each design makes expensive, the empty kernel-checked corner, and which tactic to build on |
| [`docs/results.md`](docs/results.md) | **Current results:** coverage on lean-smt's suite by area, our suite, speed at scale, with lean-smt's `+native` mode (2026-12-10) |
| [`docs/comparison.md`](docs/comparison.md) | **The three-way comparison:** coverage, scaling, memory, trust |
| [`docs/tactics-roadmap.md`](docs/tactics-roadmap.md) | Design choices; plans for speed (S), trust (T, K) and coverage (C) |
| [`docs/replay.md`](docs/replay.md) | The two replay paths and the R0–R5 build log |
| [`docs/lean-smt.md`](docs/lean-smt.md) | What serving lean-smt would take (plan L0–L5) |
| [`docs/generality.md`](docs/generality.md) | The dependency boundary, and what growth costs to maintain |
| [`docs/ledger.md`](docs/ledger.md) | Per-sort and per-symbol status, semantic mismatches, pinned revisions, measurements |
| [`docs/contract.md`](docs/contract.md), [`docs/plan.md`](docs/plan.md) | The contract design and H0–H5 plan |
| [`docs/background.md`](docs/background.md) | The charter (question, goals, out of scope) and full status inventory |
| [`bench/README.md`](bench/README.md) | Producer-only timings (see `comparison.md` for the full comparison) |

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

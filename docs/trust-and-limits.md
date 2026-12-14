# Trust, limits and open issues

2026-12-14. The detail behind the front page's [*What it does not
claim*](../README.md#what-it-does-not-claim): what the tactics trust, the ways
out of `native_decide`, what is proved and what is not, and the issues that
affect anyone adopting the tactics. Moved here from the front page, unchanged in
substance. The numbers are in [`results.md`](results.md).


## The `native_decide` tradeoff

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
  ([`probes/kernel-replay/`](../probes/kernel-replay/README.md)). Proofs are added
  to the environment directly rather than printed as Lean source, which would
  lose sharing and take minutes to read back. Telos (a SAT core) and Kairos
  (hash tables, a mutable store) were not written to reduce in the kernel.

**Why it matters.** **At the pinned revisions, Logos, Kairos and Telos all
certify with standard axioms only.** That makes the reflection step in Hermeneia
the only link in the chain that trusts the compiler. The speedups in [`results.md`](results.md) are
bought with exactly that trust, and lean-smt does not pay it in its default
mode. lean-smt's opt-in `+native` mode pays it too, one axiom per normalisation
step, and stays slower
([`results.md`](results.md#lean-smts-native-mode)).

**The ways out**, from [`tactics-roadmap.md`](tactics-roadmap.md) §3:

| option | trust | expected speed | status |
| --- | --- | --- | --- |
| **T1:** make the checker reduce in the kernel, then use `decide +kernel` | standard | measured: 20–35× slower than lean-smt (5–8 s on 200–400-step proofs) | **works without changing Logos** for the rules our proofs reach (K2–K5); a change to Logos's code generator would cover all rules |
| **T2:** replay proofs step by step against Logos's per-rule soundness theorems | standard; soundness still comes from Logos | first measurement: the kernel work alone, done step by step, is about 3× slower than T1 | measured, not built: no faster than T1 unless the kernel can avoid evaluating each step |
| **T3:** rebuild the proof in Lean's own logic | standard | lean-smt's | exists: it is lean-smt |
| current: `native_decide` | + compiler | fastest | built |

Meanwhile the intended positioning is that `native_decide` is the fast mode.
A proof that must be kernel-only uses lean-smt today. T1 already works for
small proofs, with no reconstruction code.
Evidence: [`replay.md`](replay.md) §§0 and 5,
[`lean-smt.md`](lean-smt.md) §4.

## What is proved, and what is not

- **Machine-checked, standard axioms:** the bridge
  ([`Bridge.lean`](../Instances/HermeneiaCpc/Bridge.lean),
  [`Fragment.lean`](../Instances/HermeneiaCpc/Fragment.lean)); the reflection
  theorem `refute` ([`Reflect.lean`](../Instances/HermeneiaCpc/Reflect.lean)); and
  a generated classifier of all 149 `SmtTerm` constructors with no wildcard
  ([`Coverage.lean`](../Instances/HermeneiaCpc/Coverage.lean)). If Logos adds a
  term constructor, the build breaks instead of the classifier silently
  misreporting coverage.
- **Plus one `native_decide` per goal:** every tactic proof, and the
  end-to-end examples for both paths
  ([`HermeneiaTelos/`](../Instances/HermeneiaTelos/),
  [`HermeneiaKairos/`](../Instances/HermeneiaKairos/)).
- **Not covered:** strings, arrays and datatypes, where lean-smt and cvc5 are
  strong; on reals, `to_int`/`is_int`/floor; on bit-vectors, signed
  comparisons and division, and `bvashr`. A universal over an
  uninterpreted sort is accepted only at positive polarity. The fragment
  reaches 46 of Logos's 149 `SmtTerm` constructors, including function
  application, bound variables, `exists` and bit-vectors at numeral widths.
- **Not measured:** interactive use
  (error messages, what happens on `sat`), and breadth beyond five goal
  families, 64 small goals and lean-smt's own 236.

The full inventory, with an axiom report for each claim:
[`background.md`](background.md#status) and
[`ledger.md`](ledger.md).

## Other high-level issues

- **Dependency weight.** The tactics import Logos's proof development:
  820 files, about 690k lines, and a full build of more than two hours. Each
  pin fetches about 2 GB of prebuilt oleans from Logos CI, so that CI build is
  trusted. This is a distribution problem for anyone adopting the tactics,
  including lean-smt ([`lean-smt.md`](lean-smt.md) §5.4). Memory is
  no longer part of it: Kairos now splits its generated proofs into modules
  that build in parallel, so the whole Kairos path builds in about 4 minutes
  and no Lean process needs more than 5 GB (it peaked at 20 GB before
  2026-12-08; see [`ledger.md`](ledger.md#rebuilt-2026-12-05)).
- **One Logos, one project.** Telos and Kairos are pinned only at revisions
  whose Logos is the same (now `7d6ace3`, for Telos `48a7189` and Kairos
  `8c030e9`), so both routes rest on one semantics, and one instance project
  holds both tactics and compiles the bridge once
  ([`replay.md`](replay.md) §5). The discipline means a new Telos
  or Kairos waits until the other is on its Logos.
- **Hermeneia pins cvc5.** [`cvc5.toml`](../cvc5.toml) names the cvc5 commit that
  `kairos` runs (now `e34f48e`, which pins Logos `82b5d70`; `7d6ace3`
  descends from it with the same CPC signature). The pin is Hermeneia's, not
  Kairos's: Kairos checks CPC whatever produced it, and Hermeneia is the only
  consumer that runs cvc5. cvc5 pins Logos, so the invariant is that the
  pinned cvc5's Logos is Hermeneia's, or an ancestor of it with the same
  signature; [`scripts/check-cvc5-pin.py`](../scripts/check-cvc5-pin.py) checks
  it. Telos's own cvc5 pin (the cvc5 its port follows) is a default for this
  one, not a constraint. The tactic still runs a binary, `cvc5` on `PATH` or
  `set_option kairos.cvc5 "<path>"`, and warns when that binary's
  `--version` is not the pinned commit (`kairos.warnCvc5Pin` turns it off).
- **Maintenance grows with what is certified, not with CPC.** The bridge
  depends on 45 declarations of the SMT-LIB semantics, 5 of the calculus, and no
  proof rules. A new CPC rule costs nothing, and a new `SmtTerm` constructor
  costs one law ([`generality.md`](generality.md)).
- **The seam where two translations meet.** The theorem is about the terms the
  check compares, not about what the parser produced. That takes the parser and
  the reifier out of the trusted base, but the comparison has to run for every
  goal ([`replay.md`](replay.md) §0).
- **There is no CI build yet.** CI runs only the policy check. Memory was the
  reason (the Kairos path peaked at about 20 GB), and it no longer applies:
  Kairos's own CI now builds its proofs, `Soundness.lean` included, on a
  standard hosted runner in about 24 minutes. A CI build of the instances is
  now feasible but not set up. Until it is,
  [`scripts/pin-check.sh`](../scripts/pin-check.sh) builds both instances and
  their test suites, prints the reflection theorems' axioms, reruns
  `bench/compare.py`, and writes a dated record
  `bench/pin-<date>-<commit>.txt`, to be committed with the pin.

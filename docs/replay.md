# Two replay paths: cvc5 + Kairos, and Telos

**The question.** Hermeneia's job is to carry an embedded refutation,
`eo_satisfiability t false`, into a Lean proposition. Until now the only
producer of that conclusion considered here was Logos, run on a CPC proof that
cvc5 emitted ([`lean-smt.md`](lean-smt.md)). Two neighbouring projects have
since produced better ones:

- **[Kairos][kairos]**, a fast CPC checker in Lean, proven to refine Logos for
  all of CPC, so it reaches the same conclusion on the same proofs, quickly.
- **[Telos][telos]**, a verified SMT solver in Lean whose `unsat` answer is
  *itself* a theorem ending at `eo_satisfiability ... false`, with no proof text
  and no external solver.

These give two paths into Lean. They are related: both end in the **same
semantics**, so the bridge Hermeneia builds serves both unchanged. What differs
is what produces the embedded term, and what has to be trusted on the way.

Sections 1–5 were written on 2026-12-05 from reading the working trees named
in [§7](#7-evidence-read-2026-12-05). **R0–R3 were then built the same day**;
[§0](#0-what-was-built-2026-12-05) reports what they established, and where
building corrected the reading.

## 0. What was built, 2026-12-05

**Both paths work end to end, on the same query, through the same bridge
source.** `p` and `(not p)`, a Boolean constant and its negation, refuted
once by Telos running inside Lean and once by cvc5 with Kairos checking its
proof inside Lean, and each carried to the Lean theorem
`∀ b : Bool, ¬ (b = true ∧ (!b) = true)`. No `sorry`, no hypothesis left over.
These are the first solver-produced refutations to go through the bridge.
The proposition is trivial in Lean: what has been shown is the pipeline, not
the reach.

| step | where | axioms beyond `propext`, `Classical.choice`, `Quot.sound` |
| --- | --- | --- |
| R0: bridge on `v4.36.0`, Logos `926cb3a` (and `0fddfb6`); `ℝ` carrier; `usortDom` threaded through | `Instances/HermeneiaCpc/Bridge.lean` | **none** — `exists_model` lost the two `native_decide`s it inherited in September |
| R0: the real `correct___eo_is_refutation` discharge, first time compiled | `Instances/HermeneiaCpc/Refutation.lean` | one `native_decide`: the checker run (`checked`) |
| R1: `realCover`; `no_true_model_term`, the seam for one term | `Bridge.lean` | none |
| R2: **Path T** | `Instances/HermeneiaTelos/Example.lean` | two `native_decide`s: the solver run (`solved`), and Telos's front-end assertion check (`assertions`) |
| R3: **Path K** | `Instances/Kairos/HermeneiaKairos/Example.lean` | one `native_decide`: parse, compare assumptions, Kairos check, translation check, as one computation (`accepted`) |

**Corrections to §§3–5 from building.**

- **Kernel reduction is closer than §5 said, but not there.** Logos's
  translation side condition (`TranslatableAssumptionList`) is now decided by
  `decide +kernel`, and the command side condition by `rfl`, so neither needs
  the compiler any more. The checker run still gets stuck, now at
  `__eo_state_is_closed` (September: `__eo_is_closed_rec`).
- **Telos's trusted translation is checked, not by `rfl`.** `Node.toEo`
  does not reduce in the kernel (`rfl` and `decide +kernel` both fail), but
  unfolding its equations by `simp` proves the exact SMT term of the input,
  with standard axioms only. So on Path T the specification Telos trusts
  becomes a checked equation, as §4 hoped. Telos's front-end step
  (`inputAssertions`, through `castMixedArith`) does not unfold that way and
  took a second `native_decide`: the same kind of trust as the solver run, on
  a much smaller computation.
- **On Path K the parser leaves the trusted base.** The checked computation
  compares the parsed assumptions with explicit terms, so the theorem is about
  those terms whatever the parser did, and the commands need only be accepted
  by Kairos. This is better than §3's "build `CArgList`s in `MetaM`" and needs
  nothing new from Logos.
- **The two pins forced two Lake projects** (§5 item 2): `Instances/`
  (Logos `926cb3a`, Telos) and `Instances/Kairos/` (Logos `0fddfb6`, Kairos).
  `Bridge.lean` is one file compiled by both (`srcDir = ".."`), and needed no
  change for either: the producer-independence §2 claims held.

**R4 and R5, the same day.**

- **R4: one transfer for the fragment, both producers.**
  [`Fragment.lean`](../Instances/HermeneiaCpc/Fragment.lean) proves, with
  standard axioms only: a well-formed model for *every* native assignment of
  Boolean and integer constants (`nativeModel_wf`); a native evaluator `nEval`
  for `true`/`false`, integer literals and constants, `not`, `and`, `or`, `=>`,
  `xor`, `=`, `ite`, `+`, `-`, `*`, `<`, `<=`, `>`, `>=`, sound against Logos's
  evaluation (`nEval_sound`, by functional induction); and `transfer`: from
  any `eo_satisfiability t false`, a Lean Boolean fact. A generated classifier
  ([`Coverage.lean`](../Instances/HermeneiaCpc/Coverage.lean), from
  [`scripts/gen-coverage.py`](../scripts/gen-coverage.py)) has one arm per
  `SmtTerm` constructor and no wildcard, so a constructor Logos adds breaks the
  build; `coverage_sound` checks it never calls supported what `nEval` refuses.
  Integer `div`/`mod` are excluded and reported as such. With it,
  `∀ i j : Int, ¬ (i < j ∧ j < i + 1)` — false over the rationals — is proved
  from Telos and from cvc5 + Kairos with no per-assumption work
  ([`HermeneiaTelos/Arith.lean`](../Instances/HermeneiaTelos/Arith.lean),
  [`Kairos/HermeneiaKairos/Arith.lean`](../Instances/Kairos/HermeneiaKairos/Arith.lean)).
- **R5: measured against lean-smt** ([`bench/`](../bench/README.md)), on a
  family of integer chains up to 256 variables and 3099 cvc5 proof steps.
  Telos solving and Kairos checking inside Lean stay under 2 s throughout. The
  whole Hermeneia theorem (Kairos route) is 1.5× faster than lean-smt at 64
  variables and about 4× at 256 (10.4 s vs 39.3 s, both with Lean's limits
  raised). **But lean-smt's proofs use only the standard axioms**, and every
  Hermeneia route adds a `native_decide`: on this family the trade is speed
  for trust, not a win. The transfer, not the producer, was the bottleneck
  until `nEval`'s result was checked by kernel `rfl` rather than `simp`.

**After R5: tactics.** `telos` and `kairos` are proof-by-reflection tactics
over one generic theorem (`Reflect.refute`, standard axioms), compared with
lean-smt in [`comparison.md`](comparison.md).

**What it cost to build** (this machine, from scratch except Mathlib's cache):

| | time | note |
| --- | --- | --- |
| Logos semantics and type-preservation layer | ≈4 min | enough for the bridge |
| Logos's rule proofs | ≈2 min | fetched: Logos CI's published build, ≈2 GB; **trusts that CI run** |
| Telos and `TelosFull` | ≈3 min | |
| Kairos, its generated verification, `KairosSoundness` | ≈7 min | **19.7 GB peak memory** |
| each example, once its imports are built | ≈1–2 s | including the solver or checker run under `native_decide` |

The examples are tiny, so the last row says nothing yet about speed on real
goals; R5 is that measurement.

## 1. What changed since September

Five facts, each of which changes a conclusion in `lean-smt.md` or the ledger.

| change | where it is read | what it does to Hermeneia |
| --- | --- | --- |
| **`Real` is Mathlib's `ℝ`.** `SmtValue.Real : native_Real`, and `native_Real := Real`. The checker still computes with `native_Rat`; a literal denotes its image under `native_rat_to_real`. | Logos `Cpc/SmtReal.lean`, `Cpc/SmtModelDefs.lean` | The ledger's decision *"there is no `ℝ` bridge"* is **reversed**: an `ℝ`-valued assignment now has a model. The coverage regression against lean-smt is gone. `ratSort` in the instance no longer type-checks (it names `SmtValue.Rational`, which is gone). |
| **Uninterpreted sorts are capped at the size of the reals**, not countable. Model identifiers (`ModelId`) are real numbers. | Logos `docs/smt-lib-conformance.md` | Any Lean type of at most continuum cardinality now realises, and every quantifier-free goal still realises by the finite-image argument. Of the three narrowings, only **almost-constant arrays** remains in its September form. |
| **Logos's proofs use no `native_decide`.** 604 occurrences under `Cpc/` in September; 0 at both pins below. Telos's `#assert_axioms` and Kairos's CI both check for Lean's three standard axioms only. | `grep` over both pinned `Cpc` packages; Telos `verification/README.md` | `lean-smt.md` §4 said `native_decide` on the checker run "adds no new kind of assumption", because Logos already relied on it. **That is no longer true.** A reflection step by `native_decide` now adds the Lean compiler to a base that was otherwise the kernel and three axioms. See [§5](#5-the-reflection-step-is-now-the-whole-question). |
| **Logos is split into a checker package and a verification package.** `Cpc` builds without Mathlib; `LogosVerification` adds Mathlib and the proofs, and Logos's CI publishes a prebuilt `build-<commit>` for each commit of main. | Logos `verification/lakefile.toml`; Kairos `soundness/README.md` | The packaging problem of `lean-smt.md` §5.4 is half solved by someone else: a consumer can import the theorem without building the proofs. The price is trusting the CI run that built them, which Kairos and Telos both state. |
| **The ecosystem moved to `leanprover/lean4:v4.36.0`.** Logos, Kairos and Telos all pin it. | each `lean-toolchain` | Hermeneia still pins `v4.33.0`, as does the instance it was checked against. Moving is a precondition for either path. |

The instance in [`Instances/HermeneiaCpc/`](../Instances/HermeneiaCpc) was
checked against Logos `be47912` on `v4.33.0`. It has **not** been rebuilt
against any of this, and at least `ratSort` cannot be. The files it imports
(`Nonvacuity.lean`, `Helpers.lean`, `Assumptions.lean`) still exist, now on the
verification side of the split. Porting it is the first step on both paths.

## 2. The shared spine

Both paths end at the same proposition, in the same semantics:

```
             cvc5 ──CPC text──▶ Kairos ─┐
                                        ├──▶ eo_satisfiability t false ──Hermeneia──▶ ¬ (P₁ ∧ … ∧ Pₙ)
  Lean goal ──Node──▶ Telos.solve ──────┘
```

Hermeneia's layers are stated about `SmtTerm` and models, and name no proof
rule and no checker ([`generality.md`](generality.md)). So layers 1–3 —
realisation, sorts, symbol laws — are **the same work for both paths**, and
nothing on either path adds a per-rule or per-lemma obligation to Hermeneia.
That is the relation between the two: one bridge, two producers.

Only layer 0, the seam, has to be stated twice, because the two producers
shape `t` differently:

| | Kairos | Telos |
| --- | --- | --- |
| theorem | `correct___kairos_is_refutation` (Kairos `soundness/`) | `Telos.solve_unsat_correct` (Telos `verification/TelosFull/Main.lean`) |
| hypothesis | `kairos_checker_is_refutation F C = true`, plus Logos's two translation side conditions | `Frontend.solve sc u vs = .ok .unsat` |
| conclusion | `eo_satisfiability (argListAssumes F) false` | `sc.satisfiability false`, i.e. `∃ as, inputAssertions sc = .ok as ∧ eo_satisfiability (Preprocess.inputNode as).toEo false` |
| `t` is | the `and`-fold of an assumption list | Telos's conjunction of its input `Node`s, translated by `Node.toEo` |

The existing seam, `no_realizing_model`, is about `argListAssumes F`, so it
serves Kairos as it stands. For Telos it needs a sibling about
`(inputNode as).toEo`; if `inputNode` folds with the same `and` (read, not
checked) that is a corollary rather than new work.

## 3. Path K — cvc5 → CPC → Kairos, inside Lean

This is the path `lean-smt.md` already proposed, with Kairos in place of Logos.

**What Kairos removes.**

- **Speed.** Kairos is hash-consed and memoised, with a stated invariant that
  no operation costs more than the DAG size of its inputs. Logos is
  tree-recursive, and its two translation side conditions can walk trees of
  10^40 nodes on real proofs (Kairos README). A reflection step on Logos would
  have inherited that; `kairos_check_translation` decides the same two
  propositions once per shared node, proved equal to Logos's
  (`kairos_check_translation_eq`).
- **The parser, optionally.** `kairos_checker_is_refutation F C` takes Logos's
  `CArgList` and `CCmdList`, which a tactic can build in `MetaM`, as
  `lean-smt.md` §2 proposed for Logos's native front end.
- **The seam of §5.3, partly.** Kairos's `--reference` checks every assumption
  against the assertions of the original problem by interned id, with
  `correct___kairos_check_reference` proving the assertions unsatisfiable. In a
  tactic the "reference" is the list of terms the tactic itself built, so the
  same check closes the gap between what cvc5 was asked and what the proof
  assumes — *as embedded terms*. Hermeneia's `denote ρ Aᵢ ↔ Pᵢ` obligation is
  still needed to connect those terms to the Lean hypotheses.
- **Composability is Kairos's stated aim.** Its vision lists "whether other
  verified Lean developments can call the fast checker and keep their
  theorems" as a measured axis, and calls Kairos "a library first".

**What it keeps.**

- **cvc5 and a CPC proof.** lean-cvc5 prints CPC in-process
  (`lean-smt.md` §2), so no file is needed, but the proof object is still
  carried into the goal. `lean-smt.md` §5.5 (proof size in the olean) applies
  unchanged.
- **A dependency on Logos's verification build**, through Kairos `soundness/`,
  prebuilt.
- **Coverage is cvc5's.** Whatever cvc5 proves and Kairos accepts. Kairos
  covers all 616 CPC rules at its pin.

**Kairos's pin.** Logos `0fddfb6` (2026-12-04).

## 4. Path T — Telos, directly

This is the new path. Telos is an SMT solver written in Lean, and its `unsat`
is a theorem about the input, not a certificate for someone else to check:

```lean
theorem Telos.solve_unsat_correct (h : Frontend.solve sc u vs = .ok .unsat) : sc.satisfiability false
```

**What it removes.**

- **cvc5, the proof format and every parser.** A tactic builds Telos `Node`s
  from the goal, runs `Frontend.solve`, and has the theorem. There is no proof
  text, no external process and no FFI. `Script.assertions` already carries
  each assertion as a `Node`, so a script can be built without reading text
  (read, not tried).
- **The proof term.** The olean stores the input nodes and one evaluation, not
  a command list. `lean-smt.md` §5.5 disappears.
- **Telos's own trusted translation.** Telos trusts `Node.toEo`
  (`Telos/Core/Node/ToEo.lean`) to give each node its cvc5 meaning; that is in
  its `TRUSTED.md`. Hermeneia's per-assumption obligation,
  `denote ρ (toEo nᵢ) ↔ Pᵢ`, *checks* that meaning against the Lean hypothesis
  for every term the tactic uses. On this path the obligation makes a trusted
  specification of Telos's into a checked step. This is the strongest point in
  Path T's favour.

**What it costs.**

- **Coverage is Telos's**, which is much smaller than cvc5's today. Its own
  README: linear arithmetic not yet combined with other theories; nonlinear
  arithmetic, sets, strings and quantifiers in part; **no bit-vector solver**.
  Any `unknown` is a failed tactic call. This path is only as useful as Telos
  is complete, and Telos does not claim to be.
- **Speed is unmeasured.** Kairos's vision says Telos calls Logos's
  tree-recursive functions at run time (Telos's `scripts/logos-runtime.py`
  inventories them) and plans to serve them from Kairos instead (Kairos
  milestone 5, not done). Inside a `native_decide` this cost
  is paid in the elaborator.

**A second use: counterexamples.** `Telos.solve_sat_correct` gives
`sc.satisfiability true`, a well-formed model making the input true. Turning
that into a Lean assignment needs Hermeneia's *cover* direction (`SortCover`,
model to native), which `boolCover` and `intCover` already prove for two sorts.
The result would be a checked counterexample to a false goal, which neither
lean-smt nor Path K offers.

**Telos's pin.** Logos `926cb3a` (2026-12-04), not Kairos's.

## 5. The reflection step is now the whole question

Both paths end with a decidable fact about a computation, discharged inside
Lean: `kairos_checker_is_refutation F C = true` or
`Frontend.solve sc u vs = .ok .unsat`. There are two ways to discharge it.

**`decide` / `rfl` in the kernel** is out of reach on both. September already
found Logos's checker stuck under kernel reduction on well-founded recursion
(`__eo_is_closed_rec`, still present). Kairos runs on a mutable store with hash
tables, and Telos is a whole solver with a SAT core. Neither was written to be
kernel-reducible, and neither should be asked to be.

**`native_decide`** works on both, and adds the Lean compiler and runtime to
the trusted base. In September that cost nothing new, because Logos's own
proofs used it 604 times. **Logos has since removed every one**, Kairos and
Telos both certify standard axioms only, and so a Hermeneia tactic using
`native_decide` would be the first thing in the chain to trust the compiler.
This has to be said in every axiom report, and it cannot be designed away on
either path: it is the price of running a solver or a fast checker inside a
proof.

Two things to measure, before choosing a path:

1. **How fast each runs under `native_decide` as a dependency.** An imported
   definition runs in the IR interpreter unless its package is precompiled.
   September's 21 s measurement was Logos, on `v4.33.0`, and does not transfer.
2. **Whether the two pins can be one.** Kairos and Telos pin different Logos
   commits (same day). A tactic offering both paths needs one Logos, or two
   instances of the bridge.

## 6. Which to do first

They share all of their mathematics, so the order is about which end-to-end
demonstration is cheapest and which closes the most important gap: *no
solver-produced refutation has ever gone through the bridge.*

| step | what | check | both / K / T |
| --- | --- | --- | --- |
| **R0** | Move Hermeneia to `v4.36.0` and port the instance to one current Logos pin. Replace `ratSort` with an `ℝ` carrier, realise *and* cover. Re-open the uninterpreted-sort decision. | `check-cpc.sh` passes; axiom reports print standard axioms only. | both |
| **R1** | Layer-0 sibling for a single term `t`, and the `inputNode` corollary. | Compiles; no `native_decide`. | both (T needs it) |
| **R2** | Path T, smallest end to end: `p ∧ ¬p` built as `Node`s, `Frontend.solve` by `native_decide`, carried to `∀ b : Bool, ¬(b = true ∧ (!b) = true)`. | The first refutation produced by a solver, not by hand, carried into Lean. Axiom report shows `Lean.ofReduceBool` and nothing else beyond the three. | T |
| **R3** | Path K, the same with a cvc5-produced proof of the same query, checked by `kairos_checker_is_refutation` by `native_decide`. | Same theorem, second producer, same bridge lemmas. | K |
| **R4** | The `Int` and `eq` laws (plan H4 / `lean-smt.md` L1), and a decidable fragment classifier ([`generality.md`](generality.md) §5 M1–M2). | Linear integer goals close on both paths; symbols outside the fragment are reported. | both |
| **R5** | Measure: one table, the same goals, Path K vs Path T vs lean-smt, time and axioms. | A table. | both |

**Status: R0–R5 done (§0).** R1's `inputNode` corollary turned out to be
unnecessary: the Telos example reads the conjunction's SMT term off directly.

**Recommendation, as originally made: R0, R1, then R2 before R3.** Path T is the smaller
demonstration — no external solver, no proof object, no parser, and a trusted
translation turned into a checked one — and the bridge it needs for `p ∧ ¬p`
is the bridge that already exists. Path K is the path with coverage, and its
demonstration (R3) reuses everything R2 built except the producer. Doing them
in this order makes the second one a test that the bridge really is
producer-independent, which is the claim this document rests on.

Telos printing CPC (`--dump-proofs`) links the two paths in a third way: a
Telos refutation can be checked by Kairos, so Path K can be exercised on
Telos's output without cvc5. That is a test harness, not a third path.

## 7. Evidence, read 2026-12-05

| tree | revision |
| --- | --- |
| Kairos | `e98c461` (2026-12-04), working tree with untracked files |
| Kairos's Logos pin | `0fddfb6` (2026-12-04) |
| Telos | `11f2d74` (2026-12-05), working tree modified |
| Telos's Logos pin | `926cb3a1` (2026-12-04) |
| Logos checkout | `ee84b416` (2026-11-24); not the pin of either |
| toolchain of all three | `leanprover/lean4:v4.36.0` |

Read in them: Kairos `README.md`, `docs/vision.md`, `soundness/README.md`;
Telos `README.md`, `TRUSTED.md`, `verification/README.md`,
`Telos/Frontend/Script.lean`, `Telos/Frontend/Solve.lean`,
`Telos/Frontend/PostAsserts.lean`; Logos `Cpc/SmtReal.lean`,
`Cpc/SmtModelDefs.lean`, `docs/smt-lib-conformance.md`,
`verification/lakefile.toml`. Counted at Kairos's pin: 149 `SmtTerm`
constructors (148 in September), 15 `SmtType`, 14 `SmtValue`.

Working trees with uncommitted changes are read as evidence of direction, not
as policy; claims above about Kairos and Telos are from their committed
READMEs.

## 8. What this does not establish

- **One query.** `p ∧ ¬p` exercises the seam, model realisation, `Bool`, and
  the `and`/`not`/constant laws, on both paths. No arithmetic, no equality, no
  quantifier, and no measurement of speed: R4 and R5.
- **No tactic.** The nodes, the proof text and the models are written by hand
  in each example; turning that into `MetaM` code is lean-smt's L3.
- **No proposal to Kairos or Telos.** A node-level corollary of
  `solve_unsat_correct` (stated about `List Node` rather than a `Script`) and a
  common Logos pin would help; they stay here, as
  [the island rule](background.md#an-island) requires, until a person carries
  them.
- **Telos's coverage was not measured.** Its own testbed script reports how
  many cvc5 regressions it solves; that number, on lean-smt's test suite, is
  Path T's L0.

[kairos]: https://github.com/ajreynol/kairos
[telos]: https://github.com/ajreynol/telos

# Hermeneia

Graduated from a child project of the [Eudaimonia](https://github.com/ajreynol/eudaimonia) build framework (its
history up to eudaimonia `c402a1f` is preserved here): a correspondence between
the embedded SMT-LIB semantics and Lean's own logic, so that a theorem about an
embedded formula can become a theorem about the values and propositions a Lean
development uses.

**Where it is right now.** An assessment with a working demonstration under it,
not a usable component. [Status](#status) is the honest inventory — what is
machine-checked, what is only measured, and what does not exist. The two
questions it is currently being asked are
[(A) what serving lean-smt would take](#a-what-serving-lean-smt-would-take) and
[(B) what maintaining it would cost](#b-what-maintaining-it-would-cost).

**Reassessed 2026-12-05: two producers, one bridge.** Since September two
neighbouring projects have produced the conclusion this bridge consumes, in the
same semantics: [Kairos][kairos], a fast CPC checker proven to refine Logos,
and [Telos][telos], a verified SMT solver in Lean whose `unsat` is itself a
theorem. That gives two related ways into Lean — **replay a cvc5 proof through
Kairos**, or **run Telos directly** — sharing every layer of the bridge except
the seam. Logos also changed under the instance: `Real` is now Mathlib's `ℝ`,
its proofs no longer use `native_decide`, and the toolchain is `v4.36.0`.
[`docs/replay.md`](docs/replay.md) is the assessment and its R0–R5 plan.
**R0–R5 are built** (§0 there): both paths carry a solver's refutation into a
Lean theorem through one shared bridge — `p ∧ ¬p`, then integer goals through a
single `transfer` for the Boolean/integer fragment — and [`bench/`](bench/README.md)
times them against lean-smt: faster at scale, but trusting the compiler where
lean-smt trusts only the kernel.

## The charter

**The question.** What must be proved to carry a checked refutation out of the
embedded semantics and into an ordinary Lean proposition, with the meaning of
every supported sort and symbol preserved?

**The artifact.** A Lean library of correspondence definitions and lemmas,
together with examples composing them with a checker's soundness theorem. Its
coverage is explicit: which sorts and operations correspond directly, which
need hypotheses or a different representation, and which are unsupported.

**The goals, in order.**

1. **State the bridge.** Treat correspondence as a contract for configurable
   semantics, then choose one pinned configuration to instantiate it. Relate
   embedded values, native Lean values, and their environments. State the
   typing, translation and model assumptions needed to transfer a result.
2. **Prove one small fragment.** Start with Boolean variables, literals,
   conjunction and negation. Prove their correspondence and compose it with a
   refutation theorem to obtain a native Lean proposition. This is the first
   milestone; theory coverage comes after the whole connection works.
3. **Keep the correspondence ledger.** For each supported sort and symbol,
   record its embedded meaning, its Lean counterpart, the lemma connecting
   them, and any side conditions. Record mismatches and exclusions alongside
   successful correspondences.
4. **Extend by theory.** Integers first, then bit-vectors and strings, one
   stated fragment at a time. Choose representations and exceptional behavior
   before attempting the lemmas that depend on them.
5. **Identify what can be generated.** Once the hand-written examples establish
   the shape, determine which correspondence statements the Eunoia compiler
   could emit beside its existing per-symbol artifacts, and which still need
   mathematical choices from a person.

**The wishue (stretch goal).** A Lean development obtains a solver refutation,
checks it, and derives a theorem stated entirely in its own terms. The example
must account for the connection between the intended proposition and the
actual assumptions checked, as well as for the semantic correspondence.

**What is out of scope.**

- Replacing the SMT-LIB semantics, changing CPC, or deciding what either means.
- Proving the checker's soundness or completing the framework's proof stubs.
  Hermeneia composes with that proof and retains any hypotheses it requires.
- Verifying the compiler, the solver, or a parser; building a new checker.
- A general SMT tactic, solver orchestration, or a production integration in
  the initial milestone.
- Claiming all of SMT-LIB is covered, or hiding semantic differences behind
  identically spelled operations.
- Integrating this library into Eudaimonia's build or generated checkers.

**Publishing stance.** No `report/` exists and no paper is planned at launch.
Revisit that after a proved fragment and its correspondence ledger provide a
result worth writing up.

## What the bridge has to establish

The framework's [checker theorem template][checker] concludes
`eo_satisfiability (argListAssumes F) false`: the conjunction of the embedded
assumptions is unsatisfiable. Its hypotheses include translatability of the
assumptions, translation conditions on the commands, and a refutation. That
conclusion does not itself state a proposition about Lean's native `Int`,
`BitVec`, or `String`.

Hermeneia supplies the next connection. Each native assignment in the supported
fragment must have a corresponding well-formed embedded model, and interpreting
each translated formula in that model must agree with its native proposition.
This direction matters: agreement only for some embedded models would not
justify a conclusion about every native assignment.

With that connection proved, embedded unsatisfiability rules out the
corresponding native assumptions. To derive a goal from hypotheses by
refutation, the checked assumptions must represent those hypotheses together
with the negation of that goal. The final theorem must expose any remaining
conditions; it cannot silently discard them.

**Acceptance alone is not a proof of this chain.** A fresh generated checker
contains unfinished soundness proofs, as Eudaimonia's
[limitations](https://github.com/ajreynol/eudaimonia/blob/c402a1f/docs/limitations.md#open-proof-obligations) explain. An
example here counts as complete only when its correspondence proofs and the
soundness result it uses have been checked, with their axioms and dependencies
reported. An example parameterized by an unproved soundness hypothesis is a
conditional result and is labeled as such.

Nor does correspondence verify that a parsed problem was the one a caller
intended. The relation to the actual checked assumptions is a separate
obligation. A solver or checker printing `unsat` or `correct` cannot discharge
it.

## Where the difficult choices live

The [original proposal][proposal] identifies the central difficulty: operations
with similar names may make different choices at their boundaries. Division
by zero, out-of-range string operations, and bit-vector widths belong in the
correspondence statement, not in an unstated convention.

For each such case, the ledger must say whether the bridge uses a direct
equality, a theorem with explicit side conditions, a representation that carries
the extra semantic choices, or no correspondence yet. Testing examples can
expose a wrong choice; the transfer claim requires a proof.

## What it builds on

| source | what Hermeneia takes from it |
| --- | --- |
| [Ynoia's Hermeneia proposal][proposal] and [work register][work] | The project scope: connecting the embedded semantics to Lean's own logic, and the per-symbol obligations that entails. |
| Eudaimonia's [signature contract](https://github.com/ajreynol/eudaimonia/blob/c402a1f/README.md#the-signature-contract) | The conjunction of assumptions and its SMT translation are part of what the checker theorem means. |
| The [checker theorem template][checker] and [generated-checker guide](https://github.com/ajreynol/eudaimonia/blob/c402a1f/docs/generated-checker.md#invariants-proofs-and-the-runtime-boundary) | The interface to compose with, its side conditions, and the distinction between acceptance and proved soundness. |
| [Kairos][kairos] | A fast CPC checker in Lean, proven to refine Logos (`kairos_refines_logos`, all CPC rules, standard axioms). The producer for replaying cvc5 proofs inside Lean — [`docs/replay.md`](docs/replay.md) §3. |
| [Telos][telos] | A verified SMT solver in Lean; `Telos.solve_unsat_correct` ends at `eo_satisfiability ... false`. A producer with no proof text and no external solver — [`docs/replay.md`](docs/replay.md) §4. |
| [Noesis](https://github.com/ajreynol/eudaimonia/blob/c402a1f/tools/noesis/README.md) | Related work on defining the semantics and compiler in Lean. It could make correspondence easier to maintain; it is not a prerequisite for starting this project. |

The initial source is the semantics already carried by Logos and used by the
framework. The first implementation must record the exact revisions and Lean
toolchain it uses. Noesis and Hermeneia answer different questions: preserving
meaning through compilation, and relating that meaning to native Lean
statements. Neither project's completion is assumed here.

## Status

**This is an assessment, not a service.** Nothing here is usable by anyone yet.
What exists is enough evidence to answer two questions — what serving
[lean-smt][lean-smt] would take, and what maintaining it would cost — and the
tables below say exactly which parts of that evidence are machine-checked.

Everything below was rebuilt on 2026-12-05 on `leanprover/lean4:v4.36.0`
against the revisions in [the ledger](docs/ledger.md#evidence-baseline): Logos
`926cb3a` with Telos, and Logos `0fddfb6` with Kairos. The instances are Lake
projects under `Instances/` that fetch their dependencies by commit; no
neighbouring checkout is read or written. There is no CI; every check is a
script a person runs.

### What is machine-checked

"Standard axioms" means `propext`, `Classical.choice`, `Quot.sound` and nothing
else.

| claim | where | status |
| --- | --- | --- |
| Generic contract interfaces and their refutation transfer | [`Hermeneia/Contract.lean`](Hermeneia/Contract.lean) | **compiles.** No Logos instance; parameters uninstantiated |
| Changing a literal's meaning, its translation, or addition breaks a fixed correspondence; a vacuous model class cannot realise an inhabited assignment space | [`Hermeneia/Checks.lean`](Hermeneia/Checks.lean) | **compiles.** Synthetic fixtures, not generated from `.eos` |
| The refutation seam, for an assumption list and for one term | `Bridge.lean`, `no_realizing_model`, `no_true_model_term` | **compiles against full CPC.** Standard axioms |
| Every finite native assignment reaches a globally well-formed model | `Bridge.lean`, `exists_model` | **compiles.** Standard axioms — the two `native_decide`s it inherited in September are gone with Logos's |
| Sort carriers with their obligations | `Bridge.lean`, `boolSort`/`intSort`/`realSort`, `boolCover`/`intCover`/`realCover` | **compiles.** `Bool`, `Int` and **`ℝ`**, each in both directions (realise *and* cover). **3 of 15** sorts |
| Symbol laws for `and`, `not`, Bool literals, `UConst` | `Bridge.lean` | **compiles.** Superseded by `Fragment.lean`'s 18 |
| A hand-written CPC refutation carried to a Lean proposition, discharged by the real `correct___eo_is_refutation` | [`Refutation.lean`](Instances/HermeneiaCpc/Refutation.lean) | **compiles** — first time; September's attempt ran out of disk. One `native_decide` (the checker run) |
| **Path T:** Telos's solver, run inside Lean on `p`, `¬p`, its `unsat` carried to `∀ b, ¬(b = true ∧ (!b) = true)`; Telos's trusted `Node.toEo` checked by unfolding | [`HermeneiaTelos/Example.lean`](Instances/HermeneiaTelos/Example.lean) | **compiles.** Two `native_decide`s (the solver run; the front end's assertion check) |
| **Path K:** cvc5's proof of the same query, parsed and checked by Kairos inside Lean, carried to the same theorem; the parser checked against explicit assumptions | [`Kairos/HermeneiaKairos/Example.lean`](Instances/Kairos/HermeneiaKairos/Example.lean) | **compiles.** One `native_decide` (parse + Kairos + translation check) |
| **The `telos` and `kairos` tactics**: read a Lean goal, refute it with Telos inside Lean or with cvc5 checked by Kairos, close it by reflection through one generic theorem | [`Reflect.lean`](Instances/HermeneiaCpc/Reflect.lean), [`HermeneiaTelos/Prover.lean`](Instances/HermeneiaTelos/Prover.lean), [`Kairos/HermeneiaKairos/Prover.lean`](Instances/Kairos/HermeneiaKairos/Prover.lean) | **compiles.** `refute`, `refuteT`, `refuteK`: standard axioms; each proved goal adds one `native_decide`. Goals over `Int`, `Nat`, `Bool`, `if`, division by constants and uninterpreted functions. Compared with lean-smt in [`docs/comparison.md`](docs/comparison.md) |
| **The fragment, once:** a model for every Boolean/integer assignment, a native evaluator `nEval` sound against Logos's evaluation, and `transfer` from any producer's conclusion | [`Fragment.lean`](Instances/HermeneiaCpc/Fragment.lean) | **compiles.** Standard axioms. 18 of 149 `SmtTerm` constructors (Booleans, integer arithmetic and order, equality, `ite`) |
| **Uninterpreted functions**: a model for every assignment of function symbols over `Int`/`Bool`, any arity; `nEvalF` (with `Apply`) sound; `transferF` | [`Functions.lean`](Instances/HermeneiaCpc/Functions.lean) | **compiles.** Standard axioms |
| A wildcard-free classifier of all 149 constructors, generated; never calls supported what `nEval` refuses | [`Coverage.lean`](Instances/HermeneiaCpc/Coverage.lean), `coverage_sound` | **compiles.** `propext` only |
| `∀ i j : Int, ¬ (i < j ∧ j < i + 1)` from Telos and from cvc5 + Kairos, by `transfer` alone | [`HermeneiaTelos/Arith.lean`](Instances/HermeneiaTelos/Arith.lean), [`Kairos/HermeneiaKairos/Arith.lean`](Instances/Kairos/HermeneiaKairos/Arith.lean) | **compiles.** That path's `native_decide`s only |

### What is measured but not proved

| measurement | result |
| --- | --- |
| Reflection cost: `native_decide` vs `#eval!` on a 2244-command, 1.6 MB CPC proof | 20.99 s vs 21.07 s — producing the proof term is free |
| Kernel reduction of a checker run (`decide`, `rfl`) | **stuck**, not slow — in September at `__eo_is_closed_rec`, in December at `__eo_state_is_closed`. The translation side conditions now reduce in the kernel |
| Building the instances from scratch (2026-12-05) | Logos semantics ≈4 min; Logos's rule proofs fetched (≈2 GB) rather than built; Telos ≈3 min; Kairos ≈7 min at 19.7 GB peak memory; each example ≈1–2 s — [`docs/replay.md`](docs/replay.md) §0 |
| `native_decide` inside Logos's own proofs | 604 occurrences under `Cpc/` in September. **0 at December's pins** — so the compiler is no longer in that trusted base, and a reflection step by `native_decide` would be the first thing to add it ([`docs/replay.md`](docs/replay.md) §5) |
| Integer chains up to 256 variables: Telos, cvc5 + Kairos, and lean-smt inside Lean ([`bench/`](bench/README.md)) | Producer steps under 2 s throughout; the whole Hermeneia theorem 1.5× faster than lean-smt at 64 variables, ≈4× at 256. **lean-smt uses standard axioms only; Hermeneia adds `native_decide`** |
| cvc5 → CPC → `logos` under lean-smt's own solver options | 12 of 12 `correct` ([`probes/cpc-coverage/`](probes/cpc-coverage/README.md)). A granularity sanity check on small queries, **not** a coverage result |

### What does not exist

- **Nothing beyond quantifier-free goals over `Int`, `Nat`, `Bool` and
  uninterpreted functions** (up to three integer arguments): no reals'
  operations, bit-vectors, strings, arrays, datatypes or quantifiers.
- **No kernel-only mode.** Every tactic proof has one `native_decide`
  ([`docs/tactics-roadmap.md`](docs/tactics-roadmap.md) §3).
- No tactic, no `MetaM` code, no lean-smt integration, and nothing proposed to
  lean-smt. `docs/lean-smt.md` is an assessment written here.
- No generated obligations, and no recorded semantics digest.

## (A) What serving lean-smt would take

[`docs/lean-smt.md`](docs/lean-smt.md) is the assessment; its staged plan is
L0–L5. The shape of the answer:

**The deliverable is a term of a type lean-smt already consumes.** Its
`reconstructProof` returns `¬ andN as`; Logos concludes the same shape in the
embedded logic. So the baseline is a second justification for the same
interface, not a new one — usable whole-proof, or as a gap-filler for the steps
lean-smt today leaves as goals.

**Four things make the seam short**, all of them already built by someone else:
Logos states soundness about a *decidable function*; it has a second front end
that skips the parser; lean-cvc5 already prints `ProofFormat.CPC` in-process;
and all three projects pinned `leanprover/lean4:v4.33.0` in September (Logos has since moved to `v4.36.0`; Hermeneia has not).

**The hard parts are not the rules.** They are (i) the per-sort narrowings —
in September `Real` was `Rat`, a coverage *regression* against lean-smt; Logos
has since made it `ℝ`, which leaves almost-constant arrays as the one narrowing
still standing; (ii) the seam where two
unverified translations meet, which must be closed by a *checked* obligation per
assumption rather than by trust; and (iii) packaging a dependency an order of
magnitude larger than lean-smt itself.

**Kairos makes the checker half fast and Telos offers a second route
altogether** — see [`docs/replay.md`](docs/replay.md), which supersedes this
section's sequencing.

**The cheapest next step is L0**, which needs no Lean: run lean-smt's own test
suite through cvc5 → CPC → `logos` and publish the pass rate.
`probes/cpc-coverage/run.sh` already does this for a directory of queries.

## (B) What maintaining it would cost

[`docs/generality.md`](docs/generality.md) draws the boundary. Measured, the
reusable bridge names **45** declarations of the SMT-LIB semantics, **5** of the
calculus, and **zero** proof rules, operators or Logos proofs.

| if this changes | Hermeneia's cost |
| --- | --- |
| a CPC proof rule is added (591 today) | **none** — not in the interface |
| a CPC operator is added (189 today) | **none**, unless it makes Logos add an `SmtTerm` constructor |
| an `SmtTerm` constructor is added (149 today) | one evaluation law, or classify it unsupported |
| an `SmtType` is added (15 today) | a carrier and a realisation proof; a coverage proof too if quantifiers are in scope — and coverage proofs are **not** independent per sort, so this can reopen existing ones |
| an existing `smt.eos` symbol changes meaning | the affected law fails to prove — loud and local |
| the checker theorem's statement changes | `Refutation.lean` stops compiling — three lines |

So the maintenance burden scales with **how much has been certified**, not with
how fast CPC moves. Today that is about 360 lines of bridge, and a semantics
regeneration would break its proofs loudly. What is missing is the other half:
nothing yet *reports* a newly added constructor, so coverage could rot silently
while every existing proof still passes. `generality.md` §5 lists the five
mechanisms that fix that — an exhaustive classifier, a Hermeneia-side
`incomplete`, generated obligations, statements naming actual declarations, and
a recorded semantics identity. **None is built.** Until they are, this is a
demonstration that the layering works, not a system that stays honest by itself.

## What is written down

| document | what it is for |
| --- | --- |
| [`docs/contract.md`](docs/contract.md) | What is being related, per configuration; the proposed `.eos` annotation fields (not accepted by the compiler today) |
| [`docs/plan.md`](docs/plan.md) | Ordered deliverables H0–H5 with completion checks, and why H5 now precedes H4 |
| [`docs/generality.md`](docs/generality.md) | The dependency boundary and what growth costs — question (B) |
| [`docs/lean-smt.md`](docs/lean-smt.md) | The baseline-reconstruction assessment and its L0–L5 plan — question (A), as of September |
| [`docs/tactics-roadmap.md`](docs/tactics-roadmap.md) | The tactics' design choices, and plans for speed (compiled producers), trust (removing `native_decide`) and coverage (`Nat`, functions) |
| [`docs/comparison.md`](docs/comparison.md) | **Three provers on the same Lean goals**: the `telos` and `kairos` tactics against lean-smt, for coverage, scaling, memory and trust |
| [`bench/README.md`](bench/README.md) | R5: integer chains up to 256 variables through Telos, cvc5 + Kairos and lean-smt, with axioms |
| [`docs/replay.md`](docs/replay.md) | The two replay paths — cvc5 + Kairos, and Telos directly — what changed in Logos since September, and the R0–R5 plan |
| [`docs/ledger.md`](docs/ledger.md) | Per-sort and per-symbol status, semantic boundaries, inspected revisions, and every measurement above |
| [`Instances/README.md`](Instances/README.md) | What an instance is, and why it is outside this package's build |

## Running the checks

The package itself has no external Lake dependencies:

```bash
lake build
```

The instances require Logos, Mathlib, Telos and Kairos by commit, so they are
separate Lake projects with their own scripts:

```bash
Instances/check-cpc.sh            # bridge + conditional example
Instances/check-cpc.sh --full     # also the real discharge
Instances/check-cpc.sh --telos    # also the Telos path
Instances/check-kairos.sh         # the Kairos path
bench/compare.py                  # telos vs kairos vs lean-smt (docs/comparison.md)
bench/run.py                      # R5's benchmark (needs both instance projects built, and cvc5)
scripts/gen-coverage.py --check   # the classifier matches the pinned Logos
```

`--full`, `--telos` and the Kairos path fetch Logos CI's published build of
its proofs (≈2 GB each pin) instead of building them for hours, which trusts
that CI run; the Kairos path wants about 20 GB of memory. See
[`Instances/README.md`](Instances/README.md).

## The name

*Hermeneia* (Greek **ἑρμηνεία**, "interpretation") names the act of carrying
meaning from one account into another. Here the two accounts are the embedded
SMT-LIB semantics and Lean's native logic.

The name and this scope were already paired in [Ynoia's name register][names],
the page consulted at launch, when the project started in Eudaimonia. The
register is now [Kanon's glossary][glossary]; read on 2026-12-05, its entry
still names `hermeneia` a child project of eudaimonia and links the old
charter path. Updating it is a person's edit in somebody else's tree, and
nothing here makes one.

## An island

Hermeneia began under the ecosystem's [child-project policy][policy] and keeps
its island stance as its own repository. It reads Eudaimonia and neighboring
projects and writes only inside this repository. It imports nothing from
Eudaimonia, and Eudaimonia imports nothing from it. It is on no other project's
build path, CI, generated artifacts or documentation index.

Its account is additive. The existing semantics remains the authority for the
embedded side; disagreements are findings to explain, not changes this project
can impose. Candidate feedback stays here until a person carries it through
Eudaimonia's reporting process. Hermeneia has no separate correspondence
channel and speaks on no other project's behalf.

## Endings

**Started 2026-09-16 by explicit maintainer instruction**, and everything above
dates from that day. [Status](#status) is the current inventory; this section is
only about how the project can end.

No dependency on this project has been introduced anywhere, and the instance is
outside this package's build, so retiring it costs nothing.

**Graduated 2026-12-05** into its own repository by maintainer decision: the
contents of eudaimonia's `tools/hermeneia/` at [`c402a1f`](https://github.com/ajreynol/eudaimonia/tree/c402a1f/tools/hermeneia),
with their history. Links into Eudaimonia are pinned to that commit. Eudaimonia
keeps nothing of Hermeneia's: no code, build target or role depended on it.

From here a person decides whether it is **folded** back, **retired** with a
note recording what was learned, or continues. A proposal to put its output on
another project's build path requires revisiting its island status.

## How this repository is maintained

This repository is part of the **Eunoia ecosystem** and follows its shared
repository policy, kept by [kanon](https://github.com/ajreynol/kanon) in
[`docs/policy.md`](https://github.com/ajreynol/kanon/blob/main/docs/policy.md).
Its CI runs the `anoieu / policy` check at policy contract `1`.

The work is written largely by AI coding agents at a human maintainer's
direction, and the maintainer decides what is committed. That supervision is
not independent review of every line: what [Status](#status) calls
machine-checked rests on Lean's kernel, and what it calls measured rests on the
scripts that produced the numbers, not on a person having re-derived them.

[checker]: https://github.com/ajreynol/eudaimonia/blob/c402a1f/new_checker/templates/pkg/Proofs/Checker.lean.in
[proposal]: https://github.com/ajreynol/kanon/blob/4c4a78ae23c424e4fb6cc5e1cc8c4c3a4cec2f76/tools/ynoia/why-eunoia.md#hermeneia--from-the-embedded-semantics-to-leans-own-logic
[work]: https://github.com/ajreynol/kanon/blob/4c4a78ae23c424e4fb6cc5e1cc8c4c3a4cec2f76/tools/ynoia/tools.md#hermeneia--from-the-embedded-semantics-to-leans-own-logic
[names]: https://github.com/ajreynol/kanon/blob/4c4a78ae23c424e4fb6cc5e1cc8c4c3a4cec2f76/tools/ynoia/names.md#reserved-and-free-to-take
[policy]: https://github.com/ajreynol/kanon/blob/main/docs/policy.md#child-projects
[lean-smt]: https://github.com/ufmg-smite/lean-smt
[glossary]: https://github.com/ajreynol/kanon/blob/main/docs/glossary.md#hermeneia
[kairos]: https://github.com/ajreynol/kairos
[telos]: https://github.com/ajreynol/telos

# How the two tactics are built

2026-12-05. How `telos` and `kairos` turn a Lean goal into a proof: what runs
where, what crosses as data and what as text, and how this differs from
lean-smt. The design choices behind it, and what each costs, are in
[`tactics-roadmap.md`](tactics-roadmap.md) §1; the measurements are in
[`comparison.md`](comparison.md).

## The shared front and back

Both tactics share everything except the producer.

1. **Read the goal.** [`Reify.lean`](../Instances/HermeneiaCpc/Reify.lean),
   Hermeneia's own reifier (`MetaM`), negates a goal that is not `False`,
   preprocesses it (`Nat`, `Bool`, `if`, division facts, Skolemization:
   [`tactics-roadmap.md`](tactics-roadmap.md) §4), and reads each hypothesis
   into a `BForm`, universals as binders. A `BForm`'s denotation is by definition the hypothesis, and
   the kernel checks that `AllHold V hyps` unfolds to the hypotheses.
2. **Produce and check.** The producer refutes some term, and one Boolean
   check, evaluated by `native_decide`, confirms the refutation and that the
   refuted term consists of conjuncts of the hypotheses, and that each
   hypothesis's quantifiers are ones its encoding is sound for (`checkCore` in
   [`Reflect.lean`](../Instances/HermeneiaCpc/Reflect.lean)).
3. **Close the goal.** The producer's soundness theorem gives
   `eo_satisfiability t false`; the generic theorem `refute` turns that and a
   passing `checkCore` into `False` from the hypotheses.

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

Neither tactic runs the `telos` or `kairos` executables. Both use the projects
as **Lean libraries**, pinned by commit in the instance lakefiles, whose
functions are evaluated by `native_decide`.

## `telos`: Telos as a library, no text

[`HermeneiaTelos/Prover.lean`](../Instances/HermeneiaTelos/Prover.lean).

- `nodeT` builds each `BForm` directly as a Telos `Node`, Telos's term data
  structure (a function symbol's Telos type comes from its argument sorts;
  uninterpreted sort `j` is Telos's `.sort j`; a universal is a `FORALL` over a
  `boundVar`, binder `k` from the outside named `b{k}`), and `script` packages
  the nodes as a `Frontend.Script`. No SMT-LIB is printed or parsed.
- `checkT` evaluates `Frontend.solve` on that script, which is Telos's solver
  as a Lean function, with enumerative instantiation enabled (`optsT`), and
  requires `.ok .unsat`. It then takes the term
  Telos's theorem is about (`Preprocess.inputNode … |>.toEo`) and runs
  `checkCore` on its SMT translation.
- `refuteT` applies `Telos.solve_unsat_correct`, then `refute`.

No external process runs, and nothing beyond the Lean dependencies needs to be
installed.

## `kairos`: cvc5 as a subprocess, CPC as text

[`HermeneiaKairos/Prover.lean`](../Instances/HermeneiaKairos/Prover.lean).

- **The query.** `smtT` prints the `BForm`s as an SMT-LIB query with
  declarations (`p{i}`, `x{i}`, `r{i}`, `u{i}`, and `f{j}` with
  `Bool`/`Int`/`Real`/`U{k}` argument sorts; an `Int → ℝ` cast is printed as
  `to_real`; uninterpreted sort `k` is `(declare-sort U{k} 0)`; a universal
  is `(forall ((b{k} S)) …)`, binder `k` from the outside),
  written to a temporary file.
- **cvc5, at elaboration time.** The tactic runs the `cvc5` binary found on
  `PATH` (or `kairos.cvc5`), warns if its `--version` is not the commit
  pinned in [`cvc5.toml`](../cvc5.toml), and runs it with `IO.Process.output`, with `--dump-proofs --proof-format=cpc
  --dag-thresh=0 --proof-granularity=dsl-rewrite --enum-inst` among its options, and reads
  `unsat` and the CPC proof from stdout. `--dag-thresh=0` is required by
  Logos's parser.
- **Into the proof term.** The proof text is embedded in the proof term as a
  string literal, with two name tables read off the proof's `declare-const`
  lines: Logos's constant numbers back to atoms, and functions to Logos
  numbers. Logos numbers the proof's sorts `1, 2, …` in the order the proof
  declares them, which need not be the query's; the tactic renumbers the
  goal's sorts to match before stating the check (`Goal.renameSorts`), so the
  trusted side maps goal sort `j` to `USort j` and needs no table.
- **The check.** `native_decide` evaluates `checkK` in three steps.
  1. Logos's parser (`parseProof`) reads the proof text in Lean.
  2. Kairos must return `some true` from `kairos_checker_verdict` and pass
     its translation check. A rejection (`some false`) or incomplete check
     (`none`) fails the tactic.
  3. `checkCore` compares the SMT translation of the parsed assumptions with
     the hypotheses.
- **The theorem.** `refuteK` applies `Kairos.Soundness.correct___kairos_check`,
  then `refute`.

**What is not trusted.** cvc5, the proof text, the parser and the name tables.
The check compares the parsed assumptions with the hypotheses, so a wrong
proof, a wrong parse or a wrong table fails the tactic; it cannot prove a wrong
theorem.

## What is not borrowed from lean-smt

lean-smt links cvc5 through **lean-cvc5's FFI**, receives the proof as an
in-process object, and **reconstructs** a Lean proof step by step, which the
kernel checks. Hermeneia uses none of this: no lean-cvc5 dependency, no
reconstruction, and not lean-smt's goal translation. It checks the whole
proof by running a verified checker under `native_decide`.

| | `telos` | `kairos` | lean-smt |
| --- | --- | --- | --- |
| goal reading | Hermeneia's reifier | Hermeneia's reifier | lean-smt's translation |
| solver | Telos, a Lean function | `cvc5` binary on `PATH`, subprocess | cvc5 via lean-cvc5 FFI, in-process |
| solver input | Telos `Node`s | SMT-LIB text in a temp file | lean-cvc5 terms |
| proof | none (the solver's theorem) | CPC text, a string literal in the proof term | proof object, reconstructed |
| checked by | `native_decide` on the solve | `native_decide` on parse + Kairos check | the kernel |

## Costs of the `kairos` choices, and an alternative

- **cvc5 version drift.** The tactic uses whatever `cvc5` is on `PATH`: the
  2026-12-05 comparison ran 1.4.3.dev, while lean-smt bundles 1.3.2. Since
  2026-12-09 [`cvc5.toml`](../cvc5.toml) pins the cvc5 Hermeneia is tested
  with, and the tactic and `bench/run.py` warn on another one; the binary is
  still the user's to provide.
- **A process and a temporary file per goal.**
- **Proof size in the proof term.** The proof text is a literal; diamonds n=16
  printed 549 MB ([`comparison.md`](comparison.md) §6).

**An alternative, not planned.** lean-cvc5 already prints CPC in-process
(`Solver.proofToString` with `ProofFormat.CPC`;
[`lean-smt.md`](lean-smt.md) §2). Using it would pin cvc5's version with the
Lean dependencies and remove the subprocess. The proof would still cross as
CPC text, because Logos's parser and Kairos consume text.

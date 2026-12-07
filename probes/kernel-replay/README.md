# Kernel-only checking of CPC proofs with Logos's checker

2026-12-06 (K2, K3), 2026-12-07 (K5). Steps K2, K3 and K5 of [`docs/tactics-roadmap.md`](../../docs/tactics-roadmap.md)
§3: can Lean's kernel, with no `native_decide`, check a cvc5 proof using
Logos's checker and Logos's soundness theorem? If so, a route would get
lean-smt's trust base (the kernel only) without lean-smt's per-rule
reconstruction work.

## Method

For each proof, the `kernel_refute` command of [`Check.lean`](Check.lean)
parses the CPC text with Logos's parser and turns the result into a Lean
`Expr` in memory (derived `ToExpr`), with every repeated subterm shared
(`ShareCommon`). It adds that `Expr` as two definitions, the assumptions and
the commands, without printing it as Lean text. It then:

- decides Logos's three checks with `decide +kernel`
  (`logos_check_refutation`, `logos_check_translatableAssumptionList`,
  `logos_check_cmdListTranslationOk`);
- applies `correct___eo_is_refutation` to get
  `eo_satisfiability (argListAssumes …) false`;
- prints its axioms.

This evaluates the whole checker run in the kernel: it is T1 of the roadmap,
done without changing Logos. T2's step-by-step alternative is measured in the
last section.

`probes/kernel-replay/run.sh` reruns everything in one Lean file, so
`Reducible.lean` is elaborated once (it needs cvc5 on `PATH`).

## Results

All with standard axioms only, through Logos's unmodified
`correct___eo_is_refutation`. Kernel time is for `logos_check_refutation`; the
two translation checks add under 0.2 s. `kairos` and lean-smt times are from
[`docs/results.md`](../../docs/results.md), where "–" means the size is not in
that suite.

| proof | CPC steps | kernel-only | `kairos` | lean-smt |
| --- | ---: | ---: | ---: | ---: |
| `p-not-p.cpc` | 1 | 0.04 s | | |
| `between.cpc` (arithmetic) | 21 | 0.4 s | | |
| pigeonhole 3 / 4 | 43 / 170 | 1.3 / 9.3 s | 0.14 / 0.20 s | 0.12 / 0.31 s |
| chain 8 / 16 / 32 | 123 / 219 / 411 | 2.5 / 4.7 / 10.5 s | 0.11 / – / 0.26 s | ~0 / – / 0.81 s |
| diamonds 2 / 4 | 227 / 379 | 4.1 / 7.5 s | 0.13 / 0.26 s | 0.11 / 0.26 s |

"Kernel-only" is the whole `kernel_refute` command: parsing, building and
adding the proof term (under 50 ms on every proof), and all three checks. The
file also pays once for elaborating `Reducible.lean` (about 13 s, which a
compiled module would remove) and for the first kernel check (7–8 s, even of
`1 + 1 = 2`). All nine proofs take 55 s wall-clock together.

### Printing the proof as text (K2/K3) versus building it in memory (K5)

The first version printed each proof as Lean source (Logos's `Repr` output is
valid Lean), one file per proof, and the kernel times above were about the
same. The wall-clock time was not: diamonds 2 took 54 s, of which the kernel
check was 3.7 s. Reading back the 2.8 MB of printed, unshared terms took about
38 s, and re-elaborating `Reducible.lean` 13 s; diamonds 4 (8 MB) took
2.5 minutes. Building the `Expr` in memory takes 28 ms for diamonds 2.

So sharing did not change the kernel's cost: that is the cost of evaluating
Logos's checker itself. Term equality is not the cause (100 equalities of
`Term`s take about 4 ms in the kernel).

### Profiling the kernel's evaluation

Timing the kernel on each step from the state before it (computed natively)
showed a flat cost of about 5 ms per step, even for a step that does nothing.
The cause was Logos's step dispatch, `__eo_cmd_step_proven`: one `match` over
all 631 rules, whose compiled matcher has a body of about 190,000 nodes, which
the kernel instantiates at every step. [`gen_dispatch.py`](gen_dispatch.py)
generates [`Dispatch.lean`](Dispatch.lean) from Logos's source: one function
per rule, a dispatch `stepD` that only selects the rule, a proof per rule that
it agrees with Logos's dispatch (case splits, then `rfl`), and `stepD_eq`.
`run.sh` regenerates it on every run, so new rules need nothing. It costs
about 45 s of elaboration, once.

The gain was 10–20% (diamonds 4: 6.7 → 5.3 s; chain 32: 9.5 → 8.5 s; the
table above predates it). No other function on the checker's path has a
matcher of comparable size. What remains is spread across rules. On diamonds 2,
`arith_poly_norm` (our fuel copy) takes about a third, at 70 ms a step, and
`trans`, `cong` and `nary_cong` take 15–25 ms a step.

## Making the kernel evaluate Logos's checker

Logos's code is unchanged. [`Reducible.lean`](Reducible.lean) (about 370
lines, all proved, standard axioms) gives kernel-reducible copies of what the
kernel cannot evaluate, each with a proof that it equals the original:

- **Closedness** (`__eo_is_closed_rec`, used by input assumptions and
  `assume-push`): a structural copy, `closedS_eq`.
- **`arith_poly_norm`**:
  - fuel copies of the two list merges, `__mvar_mul_mvar` and `__poly_add`
    (`mvarT_eq`, `polyAddT_eq`);
  - a fuel copy of the mutually recursive normaliser
    `__get_arith_poly_norm`/`…_summands`, using Logos's own measures
    (`getSum_eq`);
  - structural copies of the six functions between them and the rule;
  - the rule itself (`progS_eq`).

  The normaliser's copy is generated mechanically from Logos's source.
- **`process_scope`**: a fuel copy of the mutual pair
  `__extract_antec_rec`/`__eo_l_1___extract_antec_rec` (`antec_eq`), and
  copies of the three functions above it.
- **The checker loop**:
  - `stepS` is Logos's step dispatch with those two rules sent to the copies
    (`stepS_eq`);
  - `invokeCmdP` and `invokeListP` are Logos's loop with the dispatch as a
    parameter (`invokeCmdP_eq`, `invokeListP_eq`);
  - `check_eq` rewrites `logos_check_refutation` into this form, and the
    kernel decides the rest.

Each copy took one pattern of proof: induction on the fuel (or
`fun_induction` on the original), unfolding both sides with `eq_def`, then
`split` and `simp`. The fuel is `tsize`, a count of `Apply` nodes, because
`sizeOf` on `Term` cannot be compiled.

## Findings

1. **The trust side works.** Logos's soundness theorem composes with a kernel
   decision of its checker. Nothing about rules is needed from Hermeneia.
2. **The kernel blocker is fixable outside Logos, rule by rule.** Each blocked
   rule needs copies of the functions defined by well-founded recursion that it
   reaches, and of the functions in between. For `arith_poly_norm` that was 4
   recursive functions and 7 others; for `process_scope`, 2 and 3. The cost is
   per function family, not per rule, and the proofs follow one template.
3. **Speed is now the open question.** It is linear in the number of steps on
   chains, at 20–25 ms per step, and 25–45× slower than lean-smt on these
   proofs. Printing without sharing cost wall-clock time but not kernel time
   (K5, above). What remains is the kernel's evaluation of the checker.
   Candidates not yet measured: the kernel's reduction strategy on large
   `match`es (Logos's rules match on `Term`, which has 26 constructors, and
   on 222 operators), recomputing `__eo_typeof` at each step, and looking
   premises up by index in a list-shaped state.

## Which rules are affected

[`Cone.lean`](Cone.lean) finds the rules whose side condition reaches a
function defined by well-founded recursion. Only **22 of Logos's 631 rules**
do. They include:

- `arith_poly_norm` and two string-arithmetic rules
  (`__get_arith_poly_norm_summands`);
- `bv_poly_norm` and `bv_bitblast_step`;
- `process_scope` (`__eo_l_1___extract_antec_rec`);
- `absorb` and `distinct_values`;
- datatype, regular-expression and quantifier rules.

58 other functions lie between those rules and the 33 well-founded ones.
A kernel-reducible copy would need them too, if it were copied rule by rule.
Callees inside the well-founded functions are not explored, so this count is a
lower bound on the work.

## What it means for T1

- **The trust side is settled.** No Lean lemma per rule is needed.
- **The kernel blocker has two fixes.** Logos's code generator could emit
  structural or fuel-based recursion for the 33 functions, which would fix it
  for every client and for T1. Or Hermeneia can keep copies like
  `Reducible.lean`, covering the 22 affected rules as proofs need them. The
  copies are proved equal to Logos's code, so a Logos update that changes a
  copied function breaks the build: it cannot prove anything wrong.
- **Sharing is done (K5).** The proof is built in memory, shared, and added
  directly, so its size costs milliseconds. The comparison with lean-smt is
  now fair, and the gap is the kernel's evaluation of the checker.
- **Profiling found one fixed cost, now removed:** the step dispatch
  (`Dispatch.lean`, 10–20%). The rest is spread across rules, with
  `arith_poly_norm`'s normaliser the largest single part.

## T2: the same kernel work, step by step (K6)

T2 would not run Logos's checker as one computation. A tactic would keep the
proof state itself and chain Logos's generic per-step soundness lemma
(`cmd_step_proven_facts_of_invariants`, which covers every rule, so T2 also
needs no per-rule code). For each step the kernel still has to evaluate three
things:
- the rule's result from its premises;
- that the result has type `Bool`;
- the step's translation side condition.

[`T2.lean`](T2.lean) (`T2=1 run.sh`) measures exactly that kernel work. For
each step it builds a state holding only that step's premises, and times
`addDecl` of a `decide` proof of each obligation.

On diamonds 2 (219 steps, not counting the scope pops), this took 37 ms a step:
- the rule's result, 21 ms;
- the type, 12 ms;
- the side condition, 6 ms.

The whole T1 run takes about 14 ms a step. A trivial check costs 0.5 ms, so
the difference is not per-declaration overhead. In one run, the kernel's cache
shares work between steps: a premise's type, for example, is computed once.
Separate checks lose that. Even `trans` costs 16 ms for the rule and 13 ms for
the type, and its rule does little but compare terms. Evaluating term
equality, or a type, costs time in proportion to the term's size; for
lean-smt the same comparison is a defeq check, which is close to free for
identical terms.

**So T2 is not faster than T1 if each step is checked by evaluation.** It
would be faster only if a step's obligations were proved without evaluating
them, for example by rewriting with lemmas so that the kernel compares terms
by defeq. That is lean-smt's technique applied to Logos's programs, and it is
a much larger piece of work than the replay itself.

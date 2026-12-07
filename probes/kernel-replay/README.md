# Kernel-only checking of CPC proofs with Logos's checker

2026-12-06. Steps K2 and K3 of [`docs/tactics-roadmap.md`](../../docs/tactics-roadmap.md)
§3: can Lean's kernel, with no `native_decide`, check a cvc5 proof using
Logos's checker and Logos's soundness theorem? If so, a route would get
lean-smt's trust base (the kernel only) without lean-smt's per-rule
reconstruction work.

## Method

For each proof, [`Gen.lean`](Gen.lean) parses the CPC text with Logos's
parser and prints the result as Lean terms (Logos's `Repr` output is valid
Lean). The generated file then:

- decides Logos's three checks with `decide +kernel`
  (`logos_check_refutation`, `logos_check_translatableAssumptionList`,
  `logos_check_cmdListTranslationOk`);
- applies `correct___eo_is_refutation` to get
  `eo_satisfiability (argListAssumes …) false`;
- prints its axioms.

This evaluates the whole checker run in the kernel. It is T1's mechanism, not
yet T2's step-by-step chaining, but it is what T2 must also do for each
step's side conditions.

`probes/kernel-replay/run.sh` reruns everything (it needs cvc5 on `PATH`).

## Results

All with standard axioms only, through Logos's unmodified
`correct___eo_is_refutation`. Kernel time is for `logos_check_refutation`; the
two translation checks add under 0.2 s. `kairos` and lean-smt times are from
[`docs/results.md`](../../docs/results.md), where "–" means the size is not in
that suite.

| proof | CPC steps | kernel-only | `kairos` | lean-smt |
| --- | ---: | ---: | ---: | ---: |
| `p-not-p.cpc` | 1 | 0.04 s | | |
| `between.cpc` (arithmetic) | 21 | 0.33 s | | |
| pigeonhole 3 / 4 | 43 / 170 | 1.2 / 9.6 s | 0.14 / 0.20 s | 0.12 / 0.31 s |
| chain 8 / 16 / 32 | 123 / 219 / 411 | 2.1 / 4.2 / 10.1 s | 0.11 / – / 0.26 s | ~0 / – / 0.81 s |
| diamonds 2 / 4 | 227 / 379 | 3.8 / 6.9 s | 0.13 / 0.26 s | 0.11 / 0.26 s |

Every file also pays a one-time 7–8 s for the first kernel check, even of
`1 + 1 = 2`, which is not counted above.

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
   proofs. Likely causes, none yet measured:
   - every term is printed without sharing (diamonds 4: 8 MB of Lean);
   - equality checks run on unshared trees;
   - premises are looked up by index in a list-shaped state.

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

## What it means for T2

- **The trust side is settled.** No Lean lemma per rule is needed.
- **The kernel blocker has two fixes.** Logos's code generator could emit
  structural or fuel-based recursion for the 33 functions, which would fix it
  for every client and for T1. Or Hermeneia can keep copies like
  `Reducible.lean`, covering the 22 affected rules as proofs need them. The
  copies are proved equal to Logos's code, so a Logos update that changes a
  copied function breaks the build: it cannot prove anything wrong.
- **Next: sharing.** Print each shared subterm once, with a `let`, or with a
  definition, as cvc5's `define` does. Then measure again. Only then is the
  comparison with lean-smt fair.

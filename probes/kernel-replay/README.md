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

| proof | CPC steps | kernel time | axioms | `kairos` | lean-smt |
| --- | ---: | ---: | --- | ---: | ---: |
| `p-not-p.cpc` | 1 | 0.02 s | standard | | |
| pigeonhole 3 | 43 | 1.1–1.5 s | standard | 0.07 s | 0.12 s |
| pigeonhole 4 | 170 | 7.9–8.9 s | standard | 0.20 s | 0.31 s |
| `between.cpc` (arithmetic) | 21 | stuck at step 1 | — | | |

The `kairos` and lean-smt times are from
[`docs/results.md`](../../docs/results.md). Every file also pays a one-time
7–8 s for the first kernel check, even of `1 + 1 = 2`, which is not counted
above.

## Findings

1. **It works, with standard axioms only, on propositional proofs.** Logos's
   theorem composes with a kernel decision of its checker, and nothing else
   is needed from Hermeneia.
2. **One closedness check needed a workaround.** Logos's `__eo_is_closed_rec`
   (the check that an input formula has no free variables) is defined by
   well-founded recursion, which the kernel cannot evaluate.
   [`Closed.lean`](Closed.lean) defines the same function by structural
   recursion and proves that the two agree (`closedS_eq`). The goal is
   rewritten with that lemma before `decide +kernel`. The fix lives in
   Hermeneia, and Logos is unchanged.
3. **Arithmetic is blocked by the same cause, deeper in.** Polynomial
   normalisation (`arith_poly_norm`, the first step of `between.cpc`) calls
   `__poly_add`, `__mvar_mul_mvar` and `__get_arith_poly_norm_summands`, all
   defined by well-founded recursion. [`WF.lean`](WF.lean) lists 33 such
   functions in Logos's generated code. They also cover bit-vector
   normalisation, datatypes, strings, sets and bit-blasting. The workaround in
   point 2 does not scale to them: each is called from inside other
   definitions, so a rewrite cannot reach it without copying every caller up
   to the checker. Rational arithmetic itself evaluates fine (core `Rat`,
   kernel-accelerated `Nat`).
4. **The speed is the real question.** On pigeonhole 4 it takes about 40 ms
   per step, 25× lean-smt and 40× `kairos`, and the cost grows faster than
   the step count (php3 to php4: 4× the steps, 7× the time). Likely causes,
   not yet profiled:
   - terms printed without sharing (php5's 72 KB of CPC becomes 26 MB of
     Lean);
   - structural equality on unshared terms;
   - premise lookup by index in a list-shaped state.

## What it means for T2

- **The trust side is settled.** Logos's soundness theorem can be used in a
  kernel-checked proof with nothing added but a decision of its checker, so
  no Lean lemma per rule is needed.
- **The kernel needs Logos's generated code to be kernel-reducible.** That is
  T1's blocker too, and it is the same 33 functions. The fix belongs in
  Logos's code generator: emit structural recursion (both shapes here,
  mutual recursion over terms and merges of two lists, have standard
  structural or fuel-based encodings), with proofs of agreement where needed.
  That would serve T1 and T2 at once.
- **Performance needs sharing before anything else.** A T2 emitter should
  name each shared subterm once, as cvc5's `define` does, rather than print
  trees. Only then is a per-step comparison with lean-smt meaningful.

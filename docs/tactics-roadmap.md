# The `telos` and `kairos` tactics: choices made, and plans

2026-12-05. This follows [`comparison.md`](comparison.md), which measured the two
tactics against lean-smt. It records the design choices that page relies on,
and three lines of further work: **speed** (compiled code), **trust** (removing
`native_decide`) and **coverage** (more of Lean).

Under Hermeneia's [island rule](background.md#an-island), every item addressed to
another project is a **proposal**: a person carries it, and Hermeneia changes
nothing outside this repository.

## 1. Choices made

| choice | why | what it costs |
| --- | --- | --- |
| **Proof by reflection** through one generic theorem (`Reflect.refute`), not per-goal proof terms | the trusted core is fixed and small: `refute` (standard axioms) plus each producer's own soundness theorem; a producer adds about 30 lines | every goal rests on one evaluated Boolean |
| **That Boolean is checked by `native_decide`** | the checker does not reduce in the kernel (`__eo_state_is_closed` is stuck), and kernel evaluation of a whole solver or checker run would be far too slow at scale | the compiler joins the trust base; lean-smt's proofs use standard axioms only |
| **Everything else in the kernel**: reading the goal, `AllHold` unfolding to the hypotheses, decoding | the untrusted parts (reifier, name tables, cvc5) cannot cause a wrong theorem, only a failed tactic | goal-sized terms reach `maxRecDepth` at about 256 hypotheses |
| **A syntactic match between the producer's term and the hypotheses**, in the producers' own nil-terminated encoding | `checkCore` stays a simple membership check, proved once | a producer that rewrote its input would fail the check rather than prove anything (none does today) |
| **Unread terms become atoms** | sound for any goal; many goals still follow (`x % 2 = 1 ∧ x % 2 = 0`) | incomplete where a term is read neither as arithmetic nor as a function (e.g. a function of a `Bool` argument) |
| **The same `native_decide` trade as Lean's `bv_decide`** | `bv_decide` checks its LRAT certificate through `Lean.ofReduceBool`, the same compiler trust | none beyond what Lean itself ships |

## 2. Speed: compiled producer code

**Done by the producers and measured here, 2026-12-10.** Telos
(`48a7189`) and Kairos (`8c030e9`) set `precompileLibrary`, and Logos
(`7d6ace3`) names its parser library so that the shared libraries load in
order. A file that imports either tactic now runs the solver, the checker and
Logos's parser as native code, with nothing to set in Hermeneia. The producers'
lakefiles report 10–20× (Kairos, checking) and 15–20× (Telos, where solving
dominates).

**What it bought** ([`results.md`](results.md), with newer producers as well as
native code):
- Diamonds and pigeonhole at the largest sizes: 5–93× faster than on
  2026-12-06, and 21–51× faster than lean-smt on diamonds 10 and 12.
- Chains 256 and 512: 1.0–1.3× faster. The producer was then 0.6 s or less of the
  10 s at chain 512; the rest was Hermeneia's own, since cut (S4).

What follows is the plan as it stood before, when all of it was interpreted.

**The finding.** `native_decide` runs the check in Lean's **interpreter**,
because none of Telos, Kairos or Logos precompiles its modules. A compiled
`telos` binary (a local build from 2026-12-02, not the pinned commit) was 20–65×
faster on the diamonds goals (`comparison.md` §6).

**What it would buy, and what it would not.** The gain falls on solve-heavy
goals, the ones where the tactics are about 0.3–3× lean-smt's speed today. It
would not help small goals, which are dominated by imports and fixed cost, and
would help chains only partly: about half of `telos`'s time at chain256 is not
producer code.

**The "10–20× over lean-smt" figure was a projection.** It rested on one
producer, one family and an unpinned binary. The measurement is above.

**Who acts:**

| package | code run by `native_decide` | needed by |
| --- | --- | --- |
| Telos | solver, preprocessing | `telos` |
| Kairos | checker, translation check | `kairos` |
| Logos (`Cpc`) | parser, `__eo_to_smt`, generated checker code | both |
| Hermeneia | `checkCore`, `decode` | both (Hermeneia's own) |

The natural model is the one Logos already uses for proofs: CI publishes a
build for each commit. A producer would publish its native library the same
way.

**Plan:**

- **S1. Measure Kairos compiled (Hermeneia only).** *Superseded by
  running `compare.py` at the new pins.* Time the local `kairos`
  binary on the cvc5 proofs `compare.py` already writes. This gives a
  compiled-checking estimate for the `kairos` route.
- **S2. Try `precompileModules` in Hermeneia's own instance projects.** *Not
  needed: the producers set it themselves.*
  - **The question:** whether Lake then also compiles the imported Telos,
    Kairos and Logos modules.
  - **If it does:** it measures the real gain at the pinned commits, with all
    output inside Hermeneia's `.lake/`.
  - **The risk:** build time and size, since Logos's generated code and Mathlib
    come in through the imports.
  - Time-boxed.
- **S3. Proposal to Telos, Kairos and Logos:** ship compiled modules
  (`precompileModules`, or a published shared library per commit). Make it
  only with S1/S2's numbers in hand. *Done 2026-12-10, with
  `precompileLibrary`. One thing does change in what is trusted:
  `native_decide` now also rests on the C compiler that comes with Lean.*
- **S5. Compare against lean-smt's `+native` too.** It is lean-smt's mode in
  our trust class: polynomial normalisation, `evaluate` and `absorb` go through
  `Lean.ofReduceBool`, so it trusts the compiler for those steps. From the
  2026-12-10 rerun on, `smt-native` is a route of the main comparison, beside
  default `smt`, which stays the kernel-only reference.
  - **Measured 2026-12-10** ([`results.md`](results.md#lean-smts-native-mode)):
    up to 2× faster than default on arithmetic, about 2× slower on diamonds. The
    tactics stay 7–11× ahead of it on chains 128 and 256.
  - **Precompiled and timed in one session, 2026-12-11; done**
    ([`results.md`](results.md#precompiled-lean-smt)). Lake's
    `precompileLibrary` is set on lean-smt's `Smt` library in a copy of
    `bench/lean-smt` (`bench/lean-smt-pre/setup.sh`, a one-line patch to its
    lakefile). Its cvc5 bindings and lean-auto were native code already.
    - *What it buys:* 1.0–1.3× on arithmetic and pigeonhole, and 1.2–1.6× on
      diamonds. No verdict or limit changes.
    - *The expectation that `+native` would gain most did not hold:* 1.07× on
      chain 128 and 1.28× on diamonds 8, though profiles had put only about 26% of
      its time there in the kernel. The rest is most likely in Lean itself,
      which is native already.
    - *Where it leaves the comparison:* against lean-smt's fastest route on each
      goal, the better tactic is about 5× to about 76× faster, in one session
      on the fast cores.
    - *Coverage:* `+native` was also run on lean-smt's own 236 goals. It proves
      the same 217 sites as the default mode.
  - Its other fast mode, `+trust`, closes the goal with `sorry` when cvc5 says
    `unsat`. It checks nothing, so it is not comparable.
- **S4. Hermeneia's own fixed costs.**
  - ~~Raise `maxRecDepth` locally inside the tactics, so chain256/512 pass at
    default settings.~~ Not needed: both pass at default limits.
  - **Quadratic costs removed, 2026-12-11.** Chain 512 went from about 11 s to
    under 2 s for either tactic ([`results.md`](results.md#hermeneias-own-overhead-2026-12-11)).
    - *Looking up an atom.* The kernel found atom `i` by walking a list. The
      assignment's tables are now `Lean.RArray`s, decision trees made for lookup
      in the kernel. `refute` holds for every assignment, so it did not change.
    - *Checking the reading twice.* The tactic had the kernel compare the reading
      with the hypotheses, for a clear error, and the kernel did it again for the
      theorem. It is now a lemma of its own, checked once; a mismatch still fails
      the tactic.
    - *Reading.* Each variable was compared, up to unfolding, with every atom
      before it. Atoms are now indexed, and variables are compared only where they
      could be equal (`varOf?` in `Reify.lean`).
  - **Checking the reading and preparing simp rules, 2026-12-19.** On the
    December 18 pins, median theorem time for chain 512 fell from 1.23 to
    0.86 s for `telos` and from 1.58 to 1.19 s for `kairos` (three runs).
    - The kernel checks the conjunction using `Tm.rec`, `Args.rec` and
      `List.rec` directly. In `Reify.lean`, `readTm_eq` proves agreement with
      Hermeneia's `Tm.denote` and `readHyps_sound` supplies the original
      `AllHold` premise. Extend `foldReading` when adding goal constructors
      in `Reflect.lean`. The cases are independent of CPC proof rules.
    - The tactics reuse two named simp sets for normalization and for
      casting rational comparisons to the reals. On the 64 small valid
      goals, this change alone cut the total for `telos` from 1.64 to 1.18 s.

## 3. Trust: removing `native_decide`

**Where it is used.** Exactly once per goal, on "the producer refutes, and its
term decodes to conjuncts of the hypotheses". Nothing else needs it.

**Options, from cheapest trust to cheapest speed:**

| | route | trust | expected speed | status |
| --- | --- | --- | --- | --- |
| T1 | **Kernel-reducible checker**: unstick `__eo_state_is_closed`, kernel-friendly data and recursion, then `decide +kernel` | standard axioms | measured 20–35× slower than lean-smt: the kernel rewrites terms rather than running code | **Works in Hermeneia (K2–K5)**: kernel-reducible copies of Logos's functions, proved equal; a change to Logos's code generator would make the copies unnecessary |
| T2 | **Step-by-step replay against Logos's per-rule soundness theorems**: the tactic emits a proof term chaining the theorems Logos already proves for each rule, and the kernel checks only each step's small side conditions | standard axioms; soundness still comes from Logos, not re-proved | first measurement (K6): each step's kernel work on its own costs about 3× T1's whole run per step | measured, not built |
| T3 | **Reconstruction in Lean's own logic** (lean-smt's approach) | standard axioms | lean-smt's: §5 of `comparison.md` | exists; it is lean-smt |
| — | current: `native_decide` | + compiler | fastest | built |

**T2 is the Hermeneia-specific direction:**
- It reuses Logos's proofs rather than duplicating them, as T3 does.
- It applies to both routes: cvc5's proofs, and Telos's (`telos` can print
  CPC proofs).

**Unknowns:**
- whether Logos's per-rule theorems are exposed in a form that chains;
- how its side conditions (`__eo_…` computations) behave in the kernel, since
  that is where T1 is stuck;
- what kernel time per step does to the speed advantage.

**Plan:**

- **K1. Survey.** Find Logos's per-rule soundness statements and how
  `correct___eo_is_refutation` composes them. Write down what a chained proof
  term would need.
- **K2. Smallest replay. Done 2026-12-06**
  ([`probes/kernel-replay/`](../probes/kernel-replay/README.md)). Logos's
  three checks decided by `decide +kernel`, then
  `correct___eo_is_refutation`: `p ∧ ¬p` (1 step) in 0.02 s; pigeonhole 3
  and 4 (43 and 170 steps) in 1.1 s and 7.9 s, standard axioms only.
  - **Workaround:** Logos's closedness check `__eo_is_closed_rec` is defined
    by well-founded recursion, so the kernel cannot evaluate it. A structural
    copy, proved equal (`closedS_eq`), stands in for it.
  - **Untried:** the per-rule soundness lemmas share one dispatch,
    `cmd_step_proven_facts_of_invariants` (`RuleLemmas.lean`), which covers
    every rule through `cases r`. So K1's composition question is answered:
    a chained proof would not need to name rules.
- **K3. A real proof. Done 2026-12-06.** `between.cpc` checks in 0.33 s, and
  chains, diamonds and pigeonhole proofs of up to 411 steps check too
  (chain 32: 10.1 s, against 0.81 s for lean-smt). All use standard axioms
  only.
  - **The blocker:** 33 functions of Logos's generated code are defined by
    well-founded recursion, which the kernel cannot evaluate. They are
    reached by 22 of its 631 rules.
  - **The fix, in Hermeneia:** for each blocked rule a proof needs,
    kernel-reducible copies of the functions it reaches, each proved equal to
    Logos's (fuel for the list merges and mutual recursions). Then a patched
    dispatch, proved equal to Logos's, and the kernel decides the rest.
    `arith_poly_norm` and `process_scope` are done
    ([`Reducible.lean`](../probes/kernel-replay/Reducible.lean)).
  - **Speed:** about 25 ms per step, 25–45× lean-smt. Sharing (K5) did not
    change this.
- **K5. Sharing.** Done (2026-12-07). The proof is parsed by Logos's parser
  and added as a shared `Expr`, with no printed text (`kernel_refute` in
  `probes/kernel-replay/Check.lean`). Building it takes under 50 ms; printing
  and re-reading it took 38 s for diamonds 2 and 2.5 minutes for diamonds 4.
  Kernel time did not change (20–25 ms a step): it is the kernel's evaluation
  of the checker. Profiling found the step dispatch's 190,000-node matcher,
  instantiated at every step; a generated per-rule dispatch
  (`Dispatch.lean`, proved equal) saves 10–20%. The remaining cost is spread
  across rules, with `arith_poly_norm`'s normaliser the largest part.
- **K6. T2's kernel work. Measured 2026-12-07.** For each step, the rule's
  result, its type and its side condition, decided from a state holding only
  the step's premises (`probes/kernel-replay/T2.lean`): 37 ms a step on
  diamonds 2, against 14 ms a step for T1's single run. Separate checks lose
  the kernel's cache between steps. T2 pays off only if steps are proved by
  rewriting rather than by evaluation.
- **K4. Prototype a kernel-only Kairos mode.** Set as the next task on
  2026-12-13. Use T1 for an opt-in `kairos (kernel := true)` on small proofs,
  check the resulting goal's axioms and measure where the mode is practical.
  If a side condition blocks reduction, record the case for Logos.
  [Current tasks](todo.md)

The existing `kairos` tactic uses `native_decide`, with the same compiler
trust as `bv_decide`. The prototype would add a path for goals that need only
the kernel.

## 4. Coverage: more of Lean

**Status, 2026-12-05: C1–C3 are done, and C4 for constant divisors.** Each is
tested on both tactics (`ProverTest.lean` in each project) and in
`compare.py`'s `coverage` suite (`comparison.md` §4).

- **C1. `Nat` — done, in the reader only.**
  - Comparisons are rewritten into `Int` comparisons of casts, with a proof
    (`← Int.ofNat_lt` and the like).
  - Casts of `+`, `*`, successor, literals, `/` and `%` are definitionally the
    `Int` operations, so they need no proof step.
  - Any other `Nat` term is an integer atom, with `0 ≤ ↑x` added as a proved
    fact.
  - Truncated `a - b` is an atom plus a proved two-case fact
    (`natSub_cases`).
- **C2. Uninterpreted functions — done, a fragment change.**
  - [`Fragment.lean`](../Instances/HermeneiaCpc/Fragment.lean) interprets
    every function symbol over the fragment's sorts, of any arity, for every
    assignment (`nativeModel`, `nativeModel_wf`). Its evaluator `nEval`
    handles Logos's `Apply`, and is proved sound with standard axioms. (Until
    C6 this was a separate `Functions.lean`.)
  - `Reflect.lean` carries function symbols of any arity over `Prop` and
    `Int` (since C7). The name tables are checked, not trusted: `lkF (nm f) =
    f`.
  - Division by a variable is read as a function, which is sound and enough
    for congruence.
- **C3. `Bool` and `if-then-else` — done, in the reader.**
  - `Bool` facts become propositions by rewriting (`Bool.and_eq_true`,
    `decide_eq_true_eq`, `beq_iff_eq`, …).
  - An integer `if c then a else b` is an atom with the proved facts
    `c → t = a` and `¬c → t = b`.
  - `max` and `min` unfold to `if`.
- **C4. `div`/`mod` by a positive constant — done**, as `omega` reads them: an
  atom, with `k * (a / k) + a % k = a`, `0 ≤ a % k` and `a % k < k` as proved
  facts. Division by a variable is an uninterpreted function (C2), never given
  the model's value at zero.
- **Then missing, and closed by C7:** functions with `Prop` or `Nat`
  arguments or `Nat` results, more than three arguments, `Prop`-valued `if`.
- **C5. Reals, bit-vectors, strings, arrays, quantifiers.** Planned
  2026-12-05 as the four steps below.

### The coverage plan (2026-12-05)

**C6. One environment for every sort — prerequisite, no new coverage.**
**Done 2026-12-05 for the semantic core and the decoder; the goal-side
syntax is left for C8.**
- **Built.** [`Fragment.lean`](../Instances/HermeneiaCpc/Fragment.lean)
  now has sorts as data (`Srt`: `bool`, `int`, with SMT type and Lean
  carrier), native values `Scalar`, and one `Env` for constants and function
  symbols of every sort. One model (`nativeModel`), one evaluator (`nEval`,
  now including `Apply`) and one `transfer` replace the Boolean/integer pair
  and `Functions.lean`'s copies. `Reflect.lean`'s decoded terms use
  `var (s : Srt) i`. Standard axioms throughout, as before.
- **Checked.** Both instance projects build; all 30 tests pass on each
  tactic; `compare.py` (misc, coverage, chain, php) gives the same pass/fail
  as 2026-12-05 on both routes, with timings within noise once the
  imports-only baseline is accounted for.
- **Left.** The goal side (`IExpr`, `BForm`, `Val`) still reads only `Int`
  and `Prop`. Indexing it by sort is cheapest to design alongside the first
  sort that needs it, so it moves into C8.

The original plan for C6:
- **The problem.** The bridge assumes two sorts throughout: `NVal` is
  `Bool`/`Int`, `nEval` takes `ρb` and `ρz`, and `Reflect.lean`'s `IExpr` and
  `Val` assume the same pair. As written, every new theory would thread another
  environment through every theorem.
- **The change.** Index the native values and the environment by sort, once:
  the SMT term evaluator, the decoder, the reified syntax and its denotation.
  Then re-prove `nEval_sound`, `decode_sound` and `refute` for it.
- **Completion check.** The 38 valid goals and the 4 false ones behave as
  before on both tactics; axiom reports are unchanged; `compare.py` timings
  do not regress beyond noise.

**C7. The rest of the integer fragment. Done 2026-12-05.**
- **The goal side, indexed by sort** (left over from C6).
  [`Reflect.lean`](../Instances/HermeneiaCpc/Reflect.lean)'s syntax is now
  one family `Tm : GS → Type`, with goal sorts `prop` and `num n` (numeric
  sorts `NS`, so far only `int`), and function application over an argument
  list `Args` of any length and sorts. `BForm` is `Tm .prop`. `Val` holds
  atoms and functions by sort; `Tm.toRT_eval` and `refute` are re-proved
  (standard axioms). A new numeric sort (C8's `real`) is a new `NS`
  constructor, not a new syntax.
- **The reader** ([`Reify.lean`](../Instances/HermeneiaCpc/Reify.lean)) takes
  any head whose type is a non-dependent arrow over `Prop`, `Int` and `Nat`,
  ending in `Prop`, `Bool`, `Int` or `Nat`, at the largest arity that fits. A
  `Nat` argument is passed as its cast and read back by `Int.toNat`; a `Nat`
  result is cast, with `0 ≤` as a fact; a `Bool` result `b … = true` is a
  predicate. `abs`, divisibility and `Prop`-valued `if` are rewritten away by
  `simp` (`abs_eq_max_neg`, `Int.dvd_iff_emod_eq_zero`,
  `Nat.dvd_iff_mod_eq_zero`, `ite_prop_iff_or`).
- **Not covered: `Bool` arguments.** `f b` with `b : Bool` stays an atom
  (sound, no congruence): `Bool` facts are read as propositions, and
  `decide p` is not definitionally the original `Bool`.
- **Checked.** 13 new tests on each tactic (43 in all, both pass); 11 new
  goals in `compare.py --suites coverage`.

**C8. Real arithmetic — the first theory extension. Done 2026-12-05** (the
plan follows the record).
- **The fragment.** [`Fragment.lean`](../Instances/HermeneiaCpc/Fragment.lean)
  gains `Srt.real` (carrier `ℝ`) and `Scalar.real`. The evaluator's real arms
  are written with Logos's own `native_r…` operations, so they agree with its
  semantics by definition. `Rational` and `to_real` are covered
  ([`Coverage.lean`](../Instances/HermeneiaCpc/Coverage.lean): 21 of 149
  constructors). Function-table codes can no longer use `Encodable`, since a
  key may hold a real: `funCode` is a cardinality embedding (`#(String × List
  Scalar) ≤ 𝔠`) composed with an injection that misses `0`. Standard axioms.
- **The check.** `RT` gains `rat (q : ℚ)` and `toReal`; the goal side gains
  `NS.real` and `Tm.toReal`. The checked terms carry only integer and rational
  literals, so `native_decide` never computes with `ℝ`: the first risk is
  settled.
- **What the producers emit.** cvc5 writes real literals as rationals (`2/1`,
  `(- 3/2)`), and `+`/`*` on reals end in `0/1` and `1/1`, as the integer
  ones end in `0` and `1`; so the goal side writes the same. Telos gets fully
  typed nodes (an explicit `TO_REAL`), so its `castMixedArith` changes
  nothing.
- **The reader.** `+ - *`, negation, `= < ≤`, `Int → ℝ` casts (`to_real`),
  real `if`, `abs`/`max`/`min`, functions with real arguments or results.
  Numerals are never unfolded by the kernel: a numeral (`2`, `0.5`, `3 / 2`
  after the division rule) is an atom with a `norm_num` fact `c = ↑k` or
  `c * ↑d = ↑n`. `x / c` for a nonzero numeral `c` is an atom with
  `x / c * c = x`; division by anything else is a function symbol, so Lean's
  `x / 0 = 0` is never assumed. A cast `ℕ → ℝ` is an atom equal to the cast
  through `ℤ`.
- **Checked.** 12 new tests on each tactic (55 in all, both pass); a goal true
  over `ℤ` but false over `ℝ` is rejected; `compare.py` gains the `reals` and
  `rchain` suites ([`comparison.md`](comparison.md)).
- **Not covered:** `to_int`, `is_int` and floor (no reader for them), and
  nonlinear real goals beyond what the producers decide.

The original plan for C8. Chosen first because:
- the carrier is already proved both ways (`realSort`, `realCover`), since
  Logos's `Real` became Mathlib's `ℝ`;
- Telos solves linear arithmetic, so both tactics gain;
- it is lean-smt's home ground, which makes the comparison fair.

The laws, in order:
1. the `.Rational` literal, and real `+ - * < ≤`;
2. `to_real`, `to_int`, `is_int`;
3. `/`, under C4's rule. SMT-LIB leaves `x / 0` to the model, while Lean
   makes it `0`. So a nonzero constant divisor gets a direct law, and a
   variable divisor is an uninterpreted function.

The reader maps `Int → ℝ` casts to `to_real`.

Risks to settle early:
- the `native_decide` check must not compute with `ℝ`; it compares syntax,
  so it should not need to, but this must be confirmed;
- nonlinear goals depend on Telos's partial nonlinear support (cvc5 for
  `kairos`).

Benchmarks: real chains, linear real arithmetic problems, mixed `Int`/`ℝ`
goals.

**C9. Measure demand, then choose the next theory. Measured 2026-12-05**
([`probes/lean-smt-demand/`](../probes/lean-smt-demand/README.md)). On the 236
call sites of lean-smt's own test suite that it attempts, `telos` and `kairos`
each prove 116 and lean-smt 217; no site goes the other way. The 101 sites
only lean-smt proves: `ℚ` 27, quantifiers ~26, bit-vectors 19 (8 files), small
reader gaps ~14 (`p = q` on `Prop`, `Bool`-valued terms, constant divisors
such as `x / (2/3)`), lean-smt-specific features ~13, uninterpreted sorts 2
(more together with quantifiers). Proposed order, cheapest demand first:
**C10** the reader gaps and `ℚ` (about 41 sites, no new theory); **C11**
uninterpreted sorts; then quantifiers, which most of the remaining sites need;
bit-vectors last, since `bv_decide` already serves them in Lean.

**C10. `ℚ` and the reader gaps. Done 2026-12-05**, in the reader only
([`Reify.lean`](../Instances/HermeneiaCpc/Reify.lean)); no change to the
fragment or the check.
- **`ℚ` as `ℝ`.** `ℚ` comparisons are rewritten into `ℝ` comparisons
  (`Rat.cast_lt`, `Rat.cast_le`, `Rat.cast_inj`, reversed), and the casts
  moved onto the atoms by an explicit list of `Rat.cast_*` lemmas. Not
  `push_cast`: it turns `↑x = 2` back into `x = 2` over `ℚ`. So `ℚ` needs no
  sort of its own; a `ℚ` variable is the atom `↑x : ℝ`.
- **Closed numerals** such as `-1`, `2 / 3`, `-4 / 5` are numerals, so
  `x / (2 / 3)` is division by a constant.
- **`p = q` on `Prop`** is read as `p ↔ q` (`eq_iff_iff`).
- **Metadata.** `Rat.cast_ofNat` leaves its numeral under a `noindex` marker;
  every reading function now looks through metadata.
- **Checked.** 13 new tests on each tactic (68 in all, both pass); the integer
  and real suites unchanged; on lean-smt's suite 116 → 149 of 236 sites
  ([`probes/lean-smt-demand/`](../probes/lean-smt-demand/README.md)).
- **Not covered:** functions with `ℚ` arguments or results (the cast of an
  application is an atom), `Bool` arguments (C7).

**C11. Uninterpreted sorts. Done 2026-12-05.** The first change to the
trusted side since C8.
- **Fragment.** `Srt.usort i` is Logos's `USort i`, with carrier `ℝ`: the
  default model's domain of every uninterpreted sort is every real
  (`default_usort_dom`), so a value is `UValue i r` for any `r`, and the model
  stays well-formed with no new argument. `nEval` gains equality at these
  sorts.
- **Goal side.** `GS.usort j`, whose carrier is the goal's own type `U j`
  (`Val` now carries the types, a value of each, and their tables), and
  `Tm.ueq`. A Lean type may be larger than `ℝ`, so it is not embedded whole:
  the values that *goal terms* denote are countably many, since the terms are
  (`deriving Countable`), and on those `Val.enc` is injective and `Val.dec`
  inverts it. Only such values are ever compared or passed to a function, so
  `refute` needs nothing more. Standard axioms.
- **Producers.** Telos: sort `j` is `.sort j`. cvc5 declares the proof's
  sorts in its own order, and Logos numbers them in that order; the `kairos`
  tactic renumbers the goal's sorts to match before stating the check
  (`Goal.renameSorts`), so the trusted side maps sort `j` to `USort j`.
- **Reader.** Any type in `Type` that is not a type class and not one the
  reader interprets is a sort when it occurs in an equality or a function
  symbol's signature; an `if` at it is an atom with its two cases as facts.
  Type classes are excluded: otherwise the instance arguments of a cast become
  terms, and two spellings of one instance no longer match.
- **Checked.** 10 new tests on each tactic (77 in all, both pass), among them
  two sorts in one goal, congruence chains, `List Nat` as a sort; two false
  goals rejected. Our own suites unchanged. On lean-smt's suite 149 → 152
  ([`probes/lean-smt-demand/`](../probes/lean-smt-demand/README.md)); the
  user-sort goals there also quantify, which is the next step.

**C12. Quantifiers. Done 2026-12-05.** The producers' own quantifier
reasoning (Telos's E-matching and enumerative instantiation; cvc5's, checked
by Kairos's `instantiate` and `skolemize` rules) is used as it is: a goal's
universals reach them as binders, not as instances chosen in Lean. The second
change to the trusted side since C8.
- **Fragment.** `nEval` gains bound variables and `exists` (Logos writes `∀`
  as `¬∃¬`); `Env` carries the bound variables and the domains of the
  uninterpreted sorts, and `nativeModel` keeps them apart from the constants
  (Logos's `isVar` keys). A Logos quantifier ranges over the typed canonical
  values of its sort: `Srt.value_inv` shows those are exactly the scalars the
  domains admit, and `push_bind` that binding a variable is Logos's
  `native_model_push`. `nEval_sound` is unchanged in form.
- **Goal side.** `Tm.bvar` (de Bruijn) and `Tm.all`, denoted under an
  environment; `AllHold` is still the hypotheses by definition. Logos's
  domain of an uninterpreted sort must now be chosen, since a quantifier
  ranges over it: it is the values goal terms reach with bound variables
  valued in it (`Val.domN`, a countable union of countable sets), coded
  injectively by naturals from `0` (`usort_dom_wf`). Over such a domain a
  universal is preserved downwards, not upwards, so the check
  (`Tm.okF`) accepts a universal over an uninterpreted sort at positive
  polarity only; over `Bool`, `Int` and `ℝ` the domains are full and either
  polarity is exact. One more condition keeps the domain countable: no bound
  real flows into a function into an uninterpreted sort (`Tm.okQ`). The
  theorem is two-sided (`Tm.toRT_pol`): at positive polarity the formula
  implies its encoding, at negative its encoding implies it. Standard axioms.
- **Decoder.** `decode` reads `Var` by its de Bruijn index in the binders
  above it and `exists` as a binder, so names do not matter;
  `decode_sound` holds for any binding of the variables.
- **Reader.** `∀ x : T` with `T` one of `Prop`, `Int`, `ℝ` or a user sort is a
  binder; a quantified formula that the reader cannot read whole (a bound
  variable in a term that would otherwise be an atom, a `Nat` binder) is a
  Boolean atom as a whole, which is sound. Before reading: `¬∃` and `¬∀` are
  pushed inwards, existential hypotheses taken apart, and `∀ … ∃`
  Skolemized by `choose`, so only universals remain.
- **Producers.** Telos gets `FORALL` nodes over `boundVar`s, and enumerative
  instantiation as a last resort (`optsT`; Telos's soundness holds for any
  options). cvc5 gets `forall` and `--enum-inst`. Kairos parses, checks and
  translates the quantified proofs unchanged.
- **Checked.** 13 new tests on each tactic (90 in all, both pass), among
  them a negative-polarity universal over a user sort, which the check
  rejects.
- **Measured** on lean-smt's suite (same 236 sites,
  [`sites-2026-12-05-c12.json`](../probes/lean-smt-demand/sites-2026-12-05-c12.json)):
  `telos` **164**, `kairos` **165** (from 152 each), lean-smt 217. No site
  was lost. Gained: `Bool/Arity6.lean` 4, `Int/Dvd.lean` 3, `linarith.lean`
  2, and one each in `Bool/Exists'`, `Prop/Exists'`, `Int/ForallExists` and
  `Int/DvdTimeout` (the last for `kairos` only: under `telos` it runs out of
  heartbeats). Not yet: `∃ x : Nat` goals (a `Nat` binder makes the formula
  an atom), most of `Auto.lean`, `Int/Binders.lean` and `Examples/Demo.lean`.
  A heuristic branch that instantiated universals in Lean, with lean-smt's
  hints, proved 166 on each; it is superseded.

**C13. The reader gaps around quantifiers. Done 2026-12-06.** Reader only:
the trusted side is unchanged. Each change is a proved rewrite or a proved
fact.
- **Hints.** `telos [h, …]` and `kairos [h, …]` add the terms as hypotheses
  (`have := h`, or `have := @h` for a constant with implicit arguments), so
  lean-smt's hints are passed again by the transplant.
- **`let`.** Unfolded before reading (`zeta`), in the hypotheses and the
  target. The result is definitionally the same goal.
- **`Nat` binders.** `∀ n : ℕ, P n` is rewritten to `∀ z : ℤ, 0 ≤ z → P z.toNat`
  (`forall_nat_int`), and the casts are pushed inwards. A function argument
  `z.toNat` is read as the integer `z`, which is what an `ℕ` argument already
  denotes. `∃ n : ℕ` follows through negation normal form.
- **`Bool` as data.** `Bool` is no longer a special case. It is an
  uninterpreted sort with the facts `true ≠ false` and `t = true ∨ t = false`,
  for each closed term `t` (`∀ b` for terms under binders). `!`, `&&`, `||`,
  `xor`, `!=` and `==` are function symbols with their definitions as facts
  (`bool_not_spec`, …). `Bool` arguments, results and propositions agree as
  a result.
- **`ℚ` under functions.** `ℚ` is an uninterpreted sort where it is a
  function's argument or result, with the injectivity of the cast into `ℝ`
  as a fact (`rat_cast_inj`). Congruence through `↑(f x)` holds again.
- **Skolemization, for real.** C12's `choose` step never ran: its binder
  names were built with the wrong syntax, the failure was caught, and the
  step was skipped. It is fixed, and it now runs after a full negation normal
  form (`→` and `↔` unfolded, `¬` pushed to atoms), with `∃` moved outwards
  through `∨` (`or_exists_prenex`, which needs `Nonempty`) and `∧`. Every
  remaining universal is then at positive polarity, including ones that
  started under `↔`, `→` or `¬∧`.
- **The transplant.** On timeout it now stops the whole process group: an
  orphaned `lean` process had run on for 88 minutes. A test file's own
  `notation "ℕ" => Nat` is dropped, because it clashes with Mathlib's.
- **Checked.** 19 new tests on each tactic (109 in all, both pass). The
  negative-polarity rejection test now uses a sort without `Nonempty`,
  where Skolemization cannot move the `∃`.
- **Measured** on lean-smt's suite (same 236 sites,
  [`sites-2026-12-05-c13.json`](../probes/lean-smt-demand/sites-2026-12-05-c13.json)):
  `telos` **176**, `kairos` **177** (from 164/165), lean-smt 217. No site
  was lost. Gained: the three `Issues/Issue215*`, `Rat/linarith` 2, and one
  each in `Bool/Cong`, `Bool/PropExt`, `Int/Let`, `Int/Binders`,
  `Nat/Exists'`, `Nat/Exists''` and `Quant`. The tactics still differ only
  on `Int/DvdTimeout`. Left, outside bit-vectors (18):
  - `Auto.lean` 9, `Examples/Demo` 3, `EUF/Example` 2: user sorts in
    `Sort u`; `Auto.lean` also needs polymorphic hints.
  - `Int/Binders` 3, `Nat/Max` 2: `@[smt_normalize]` definitions, out of
    scope.
  - `Rat/linarith` 2: nonlinear arithmetic under a `ℚ` binder.
  - `EUF/Issue126` 1: cvc5 answers unknown, and Telos times out.

**C14. Uninterpreted sorts in any universe. Done 2026-12-06.** The third
change to the trusted side since C8, in `Reflect.lean` only. Producers,
decoder and Logos are unchanged.
- **Goal side.** `Val` is universe-polymorphic: the sorts' types are
  `U : Nat → Sort u`. Lean has no cumulativity, so the carriers are put in
  one universe, `Type u`: `Prop`, `ℤ` and `ℝ` under `ULift`, a sort's values
  under `Box` (one field). Every operation unwraps its arguments and wraps its
  result, and a binder ranges over the sort's own type. The lifts reduce
  away, so `AllHold V hyps` is still the hypotheses by definition. The domain
  construction, the coding into reals and `refute` are unchanged in
  structure. Standard axioms.
- **Reader.** A user sort is any type in a universe other than `Prop`, so
  `Sort u`, `Type u` and `Type` alike; sorts themselves (`Type`) are not.
  All of a goal's sorts must share one universe: two (`α : Type u_1`,
  `β : Type u_2`, or a `Sort u` sort next to `Bool`) are refused with a
  message. The producers' theorems are applied at the sorts' level.
- **Hints over types.** A hint that quantifies over types (`mul_assoc`) is
  instantiated at each of the goal's types, its instance arguments found by
  synthesis. Function symbols are now identified up to instance unfolding,
  so `*` written through `Group G` and through `Semigroup G` is one symbol.
- **cvc5's time limit.** `kairos` passes `--tlimit` (`kairos.timeout`,
  default 30 s). Quantified queries over an infinite term universe, such as
  `List α` with `cons` and `++`, can otherwise run forever. Telos has no
  limit: `tlimit` and `rlimit` are in its option table but not
  implemented. Inside `native_decide` such a run cannot be interrupted, so
  `telos` hangs on those goals. The fix belongs in Telos.
- **Checked.** 6 new tests on each tactic (115 in all, both pass).
- **Measured** on lean-smt's suite
  ([`sites-2026-12-06-c14.json`](../probes/lean-smt-demand/sites-2026-12-06-c14.json)):
  `kairos` **186**, `telos` **185** (from 177/176), lean-smt 217. No site
  was lost. Gained: `Examples/Demo` 3, `EUF/Example` 2 and `Auto.lean` 4
  (`List.head?`, the three `Group` theorems) on both. `Auto.lean`'s `++` goal
  no longer hangs `telos`: matching symbols up to instances reads `x ++ y` and
  `x.append y` as one symbol, so the hint is trivial and the query `sat`. The
  hang itself remains for goals like it
  (a request to Telos for a resource limit is drafted). Left, outside bit-vectors (18): `Auto.lean` 5 (four `Set`
  goals over two universes; `++`, which needs `List.append`'s definition),
  `Int/Binders` 3 and `Nat/Max` 2 (`@[smt_normalize]`), `Rat/linarith` 2,
  `EUF/Issue126` 1.

**C15. One Logos, and Telos's resource limit. Done 2026-12-06.**
- **Pin discipline.** Telos and Kairos are pinned only at revisions whose Logos
  pin is the same commit. Both now pin Logos `c88e4c2`: Telos `24ef7bf`
  (from `11f2d74`, Logos `926cb3a`) and Kairos `f129cb1` (from `e98c461`,
  Logos `0fddfb6`). Kairos's soundness package moved into `verification/`
  (`KairosVerification.Soundness`). Logos CI's published proof build for
  `c88e4c2` is fetched as before. Both projects build, both test suites
  pass, every theorem reports standard axioms only, and `Coverage.lean` is
  unchanged.
- **Telos's resource limit.** Telos now counts SAT iterations and theory
  rounds and answers `unknown` (`resource-out`) past a limit. The count is
  deterministic, so the tactic's run and the kernel's evaluation of `checkT`
  agree, and the limit is an argument of `checkT`. There are two options:
  `telos.rlimit` (every query, default none) and `telos.rlimitQuant` (queries
  with a quantifier, default 200). Quantifier-free queries always end, and the
  large families need many SAT iterations, so they get no default limit.
  Instantiation rounds grow dearer as terms accumulate: the commuting-functions
  query runs out in 4 s at 100, 17 s at 300, 189 s at 1000. Our tests need
  between 60 and 100. On failure the tactic reruns Telos outside the check
  and says why: out of resources, `sat`, or `unknown`.
- **Checked.** A `#guard_msgs` test pins the resource-out message (116 tests
  for `telos`).
- **Measured** on lean-smt's suite: `telos` 185, `kairos` 186, unchanged.
  `EUF/Issue126` and `Int/DvdTimeout` now fail under `telos` by running out
  of resources, in seconds, instead of by a 180 s timeout or Lean's heartbeat
  limit. A higher limit does not prove `Int/DvdTimeout`: at 1000 and 5000 the
  heartbeat limit stops it after about 95 s.

**C16. One instance project. Done 2026-12-06.**
- **The merge.** Once Telos and Kairos shared a Logos (C15), the separate
  Kairos project (`Instances/Kairos/`) had no reason left. `Instances/` now
  requires `KairosVerification` too, and `HermeneiaKairos/` sits beside
  `HermeneiaTelos/`. The bridge is compiled once.
- **One ordering constraint.** Telos's requirement must come after Kairos's in
  `lakefile.toml`. Lake resolves `Cpc` through the requirement listed last.
  Telos's manifest names `Cpc` as a clone of Logos, which resolves; Kairos's
  names it by a path inside Kairos's own checkout, which does not exist here.
- **Scripts.**
  - `check-kairos.sh` is now `check-cpc.sh --kairos`.
  - `pin-check.sh` reads one manifest.
  - `compare.py` writes each route's files to `Bench/<route>/`, and
    `run.py` writes Kairos's to `Bench/Kairos/`, since the two tactics now
    share a project.
  - `run.py`'s `kairos-full` route called `transfer` with its signature from
    before `Env` (C6), and failed. It is fixed.
- **Checked.** Every target builds. Both test suites pass, and every theorem
  reports standard axioms only. On lean-smt's suite `telos` proves 185 and
  `kairos` 186, unchanged. In `compare.py` (misc, coverage) the only `telos`
  and `kairos` failures are the four deliberate non-theorems. `run.py` passes
  at n = 2 and 4 on every route.

**C17. Bit-vectors. Done 2026-12-06.**
- **The fragment.** `Srt.bv w` (carrier `BitVec w`) and 23 more `SmtTerm`
  constructors (46 of 149 in all): literals, `bvnot`, `bvneg`, `bvand`,
  `bvor`, `bvxor`, `bvadd`, `bvsub`, `bvmul`, `bvudiv`, `bvurem`, `bvshl`,
  `bvlshr`, the unsigned comparisons, `bvuaddo`, `bvnego`, `concat`, `extract`,
  `zero_extend` and `sign_extend`. Each evaluator arm returns Logos's own
  integer expression, reduced mod `2^w` (`bvOf`), so one lemma proves them
  all sound.
- **The goal side.** The reader reads `BitVec w` at a numeral width, with Lean's
  operations: numerals (`k#w`, `(k : BitVec w)`, a cast `Nat` numeral), `+`,
  `-`, `*`, `%`, `&&&`, `|||`, `^^^`, `~~~`, unary `-`, `<<<` and `>>>` (by a
  bit-vector or a numeral amount), `++`, `extractLsb`, `setWidth`/`zeroExtend`,
  `=`, `<`, `≤`, `>`, `≥`; atoms, function symbols and binders of bit-vector
  sort. Lemmas in `Reflect.lean` prove that Logos's integer expression for each
  operator is the Lean operation. Lean's `x / 0 = 0` differs from SMT's
  all-ones, so `/` is left an atom. `concat` and `extract` carry their result
  width as a field with its equation: computed indices (`.bv (w + v)`) defeat
  the derived `Countable` instance.
- **The producers.** Telos and cvc5 both take the queries as they are.
- **Checked.** 18 new tests for `telos` and 19 for `kairos` (134 each, both
  pass); `refute`, `refuteT` and `refuteK` report standard axioms only. Telos
  answers `unknown` on the quantified test (`∀ x : BitVec 4, x &&& 1#4 = 0#4`),
  which `kairos` proves.
- **Measured** on lean-smt's suite
  ([`sites-2026-12-06-c17.json`](../probes/lean-smt-demand/sites-2026-12-06-c17.json)):
  `kairos` **209**, `telos` **208** (from 186/185), lean-smt 217. No site was
  lost. All 23 gains are in `BitVec/`: of its 37 recorded sites the tactics
  prove 29 and lean-smt 24, and 7 that the tactics prove lean-smt does not.
  Left in `BitVec/`: `signExtend` on the goal side, rotations, the overflow
  predicates (`uaddOverflow`, `negOverflow`) and lean-smt's own `smtUDiv`;
  lean-smt proves two of them (`negOverflow`, and `smtRedor`, which does not
  exist outside lean-smt). Left elsewhere, unchanged: `Auto.lean` 5,
  `Int/Binders` 3, `Nat/Max` 2, `Rat/linarith` 2, `EUF/Issue126` 1.

**C18. Unfolding definitions. Done 2026-12-06.**
- **The mechanism.** A simp set, `@[hermeneia_unfold]`
  ([`Unfold.lean`](../Instances/HermeneiaCpc/Unfold.lean)), is lean-smt's
  `@[smt_normalize]` under our name. A hint that names a definition rather than
  a theorem (`kairos [max']`) is unfolded the same way. Both rewrite by
  `simp only`, with proofs, before the goal is read. Without them the reader
  takes such a function as uninterpreted.
- **A `Nat`-valued `if`.** Moving a `Nat` comparison to `Int` left
  `↑(if c then a else b)`, which the reader took as an atom. `Nat.cast_ite`
  now pushes the cast into the branches, where the `Int` `if` reading applies.
- **The transplant** maps `@[smt_normalize]` to `@[hermeneia_unfold]` on the
  Hermeneia routes.
- **Checked.** 3 new tests on each tactic (137 each, both pass).
- **Measured**
  ([`sites-2026-12-06-c18.json`](../probes/lean-smt-demand/sites-2026-12-06-c18.json)):
  `kairos` **214**, `telos` **213** (from 209/208), lean-smt 217, none lost.
  Gained on both: `Int/Binders` 3, `Nat/Max` 2. Of the 10 sites lean-smt proves
  and `kairos` does not, `Auto.lean` has 5 (four `Set` goals over two universes,
  and `++`, which needs `List.append`'s definition), `BitVec/Rewrites` 2,
  `Rat/linarith` 2 (`∃ x : ℚ`, where cvc5 answers unknown) and `EUF/Issue126` 1.

**C19. Bit-vectors completed. Done 2026-12-06.**
- **New on the goal side.** `signExtend`, `uaddOverflow`, `negOverflow` (as
  `… = true`) and `smtUDiv`, SMT-LIB's division (by zero, all ones), map to
  `sign_extend`, `bvuaddo`, `bvnego` and `bvudiv`, which the fragment already
  evaluated (C17). Each needs a lemma that Logos's integer expression is the Lean
  operation; `uts_toInt` shows Logos's signed value is `toInt`. Lean's `/`
  differs from `bvudiv` at zero and stays an atom. `negOverflow` is read at
  positive widths only: at width 0 Logos and Lean disagree.
- **Rotations** are unfolded before reading (`rotateLeft x k` is
  `x <<< k % w ||| x >>> (w - k % w)`): shifts by numerals, no new constructor.
- **Universes, measured first.** The four `Auto.lean` `Set` goals were to be
  next: they mix sorts of two universes. Restated in one universe, cvc5 still
  answers `unknown` on all four (the hints combine `↔` with `∃`; lean-smt
  preprocesses them with `+mono`), so lifting sorts would gain nothing yet.
- **Checked.** 7 new tests on each tactic (144 each, both pass); `refute`
  reports standard axioms only.
- **Measured**
  ([`sites-2026-12-06-c19.json`](../probes/lean-smt-demand/sites-2026-12-06-c19.json)):
  `kairos` **221**, `telos` **220** (from 214/213), lean-smt 217, none lost: the
  tactics now prove more of lean-smt's suite than lean-smt. All 7 gains are in
  `BitVec/Rewrites`; `BitVec/` is 36 of 37, the last `smtRedor`, which exists
  only in lean-smt. Left that lean-smt proves: `Auto.lean` 5, `Rat/linarith` 2,
  `EUF/Issue126` 1, `smtRedor`. The tactics prove 13 sites lean-smt does not.

The plan, as written before measuring:
- **The measurement.** Run lean-smt's test suite through the coverage
  classifier, to count which `SmtTerm` constructors real goals use. This needs
  no Lean; `probes/cpc-coverage/run.sh` is most of the harness. It can run
  alongside C6.
- **The candidates.** The obstacles are already known; the measurement only
  orders them:

| theory | `telos` | `kairos` | main obstacle |
| --- | --- | --- | --- |
| datatypes | yes | yes | parametric datatypes: Logos refuses them |
| arrays | yes | yes | almost-constant maps: only such Lean functions realise |
| bit-vectors | yes | yes | done (C17, C19); signed comparisons, division and `bvashr` left |
| strings | partial | yes | out-of-range operations need explicit side conditions |
| quantifiers | yes | yes | done (C12); a universal over a user sort only at positive polarity |

**Every addition keeps the trusted core the same.** Each fact the reader adds
is a proof term the kernel checks. Each rewrite is `simp` with a proof. The one
fragment change, function symbols in `Fragment.lean`, is proved with standard
axioms.

## 5. Order of work

What is open, in order, is in [`todo.md`](todo.md).

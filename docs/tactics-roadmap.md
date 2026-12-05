# The `telos` and `kairos` tactics: choices made, and plans

2026-12-05. This follows [`comparison.md`](comparison.md), which measured the two
tactics against lean-smt. It records the design choices that page relies on,
and three lines of further work: **speed** (compiled code), **trust** (removing
`native_decide`) and **coverage** (more of Lean).

Under Hermeneia's [island rule](../README.md#an-island), every item addressed to
another project is a **proposal**: a person carries it, and Hermeneia changes
nothing outside `tools/hermeneia/`.

## 1. Choices made

| choice | why | what it costs |
| --- | --- | --- |
| **Proof by reflection** through one generic theorem (`Reflect.refute`), not per-goal proof terms | the trusted core is fixed and small: `refute` (standard axioms) plus each producer's own soundness theorem; a producer adds about 30 lines | every goal rests on one evaluated Boolean |
| **That Boolean is checked by `native_decide`** | the checker does not reduce in the kernel (`__eo_state_is_closed` is stuck), and kernel evaluation of a whole solver or checker run would be far too slow at scale | the compiler joins the trust base; lean-smt's proofs use standard axioms only |
| **Everything else in the kernel**: reading the goal, `AllHold` unfolding to the hypotheses, decoding | the untrusted parts (reifier, name tables, cvc5) cannot cause a wrong theorem, only a failed tactic | goal-sized terms reach `maxRecDepth` at about 256 hypotheses |
| **A syntactic match between the producer's term and the hypotheses**, in the producers' own nil-terminated encoding | `checkCore` stays a simple membership check, proved once | a producer that rewrote its input would fail the check rather than prove anything (none does today) |
| **Unread terms become atoms** | sound for any goal; many goals still follow (`x % 2 = 1 ∧ x % 2 = 0`) | incomplete: `f x ≠ f y` with `x = y` is not proved |
| **The same `native_decide` trade as Lean's `bv_decide`** | `bv_decide` checks its LRAT certificate through `Lean.ofReduceBool`, the same compiler trust | none beyond what Lean itself ships |

## 2. Speed: compiled producer code

**The finding.** `native_decide` runs the check in Lean's **interpreter**,
because none of Telos, Kairos or Logos precompiles its modules. A compiled
`telos` binary (a local build from 2026-12-02, not the pinned commit) was 20–65×
faster on the diamonds goals (`comparison.md` §6).

**What it would buy, and what it would not.** The gain falls on solve-heavy
goals, the ones where the tactics are about 0.3–3× lean-smt's speed today. It
would not help small goals, which are dominated by imports and fixed cost, and
would help chains only partly: about half of `telos`'s time at chain256 is not
producer code.

**The "10–20× over lean-smt" figure is a projection, not a measurement.** It
rests on one producer, one family and an unpinned binary. Compiled Kairos has
not been timed at all.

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

- **S1. Measure Kairos compiled (Hermeneia only).** Time the local `kairos`
  binary on the cvc5 proofs `compare.py` already writes. This gives a
  compiled-checking estimate for the `kairos` route.
- **S2. Try `precompileModules` in Hermeneia's own instance projects.**
  - **The question:** whether Lake then also compiles the imported Telos,
    Kairos and Logos modules.
  - **If it does:** it measures the real gain at the pinned commits, with all
    output inside Hermeneia's `.lake/`.
  - **The risk:** build time and size, since Logos's generated code and Mathlib
    come in through the imports.
  - Time-boxed.
- **S3. Proposal to Telos, Kairos and Logos:** ship compiled modules
  (`precompileModules`, or a published shared library per commit). Make it
  only with S1/S2's numbers in hand. Nothing changes in what is trusted.
- **S4. Hermeneia's own fixed costs.**
  - Raise `maxRecDepth` locally inside the tactics, so chain256/512 pass at
    default settings.
  - Profile the reader and the kernel's `AllHold` check, which matter more once
    the producer is compiled.

## 3. Trust: removing `native_decide`

**Where it is used.** Exactly once per goal, on "the producer refutes, and its
term decodes to conjuncts of the hypotheses". Nothing else needs it.

**Options, from cheapest trust to cheapest speed:**

| | route | trust | expected speed | status |
| --- | --- | --- | --- | --- |
| T1 | **Kernel-reducible checker**: unstick `__eo_state_is_closed`, kernel-friendly data and recursion, then `decide +kernel` | standard axioms | slow: the kernel rewrites terms rather than running code; likely small proofs only | Logos's design. Proposal only |
| T2 | **Step-by-step replay against Logos's per-rule soundness theorems**: the tactic emits a proof term chaining the theorems Logos already proves for each rule, and the kernel checks only each step's small side conditions | standard axioms; soundness still comes from Logos, not re-proved | between the current routes and lean-smt; unknown | **unexplored**; Hermeneia can try it alone |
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
- **K2. Smallest replay.** The 1-step `p ∧ ¬p` proof
  (`Kairos/HermeneiaKairos/p-not-p.cpc`), as a hand-built term with
  `#print axioms` showing standard axioms only.
- **K3. A real proof.** The 21-step `between.cpc` (arithmetic rules), timed
  against `kairos` and lean-smt on the same goal.
- **K4. Decide.**
  - If K3 holds: a `kairos (kernel := true)` mode, and later the same for
    Telos's proofs.
  - If side conditions are stuck as in T1: record why, and send T1 to Logos
    with that evidence.

**Positioning meanwhile.** `native_decide` is the fast mode, and is in the same
trust class as `bv_decide`. A proof that must be kernel-only uses lean-smt
today, and T2 if it works.

## 4. Coverage: more of Lean

Supported now (`comparison.md` §2): quantifier-free Booleans and `Int` with
`+ - *` and order, roughly QF_LIA/QF_NIA, which is 18 of Logos's 149 SMT term
constructors. **Missing in the reader, by estimated value:**

- **C1. `Nat`.** Most Lean goals use it; today `x < y` on `Nat` is an opaque
  atom. Read `Nat` terms by casting to `Int` (`↑x`) and add `0 ≤ ↑x` for each
  atom. The fragment needs no change.
- **C2. Uninterpreted functions.** Both producers support them; `nEval`, the
  reader and the decoder do not. This needs a model for function symbols in
  `nativeModel`, which is a fragment change with its own soundness proof.
- **C3. `Bool`-valued terms and `if-then-else`.** The fragment already has
  `ite` and `xor`; only the reader lacks them.
- **C4. Integer `div`/`mod`.** Excluded on purpose (value at zero is the
  model's choice); keep it excluded unless a goal guards the divisor.
- **C5. Reals, bit-vectors, strings, arrays, quantifiers.** Each is a fragment
  extension. Order by demand; no plan yet.

## 5. Order of work

1. **S1, S4:** cheap, Hermeneia only, and they sharpen every number in
   `comparison.md`.
2. **K1, K2:** settle whether T2 is feasible before investing in it.
3. **C1, C3:** reader-only changes with large coverage gains.
4. **S2:** time-boxed.
5. **S3**, and T1 if K4 points there: proposals, carried by a person, with
   measurements attached.
6. **K3/K4, C2:** if the above go well.

# Three ways to trust an SMT solver in Lean

2026-12-06; speeds updated 2026-12-10. A research analysis of `telos`, `kairos`
and lean-smt. The goal is to explain, from how each system is designed, why each one succeeds, fails and
scales as it does. The measurements are in [`results.md`](results.md) and
[`comparison.md`](comparison.md). They are cited here as evidence, not repeated.

## 1. The thesis

The three systems are best read as three answers to one question: **where
does the evidence that a goal is unsatisfiable get checked, and in which
logic?**

| | who searches | what the evidence is | who checks it | in which logic |
| --- | --- | --- | --- | --- |
| **lean-smt** | cvc5 (untrusted) | cvc5's proof, translated rule by rule into a Lean term | Lean's kernel | Lean's own |
| **`kairos`** | cvc5 (untrusted) | cvc5's CPC proof, as text | Kairos, a checker proved sound, run by `native_decide` | Logos's SMT-LIB semantics, then carried into Lean by a proved bridge |
| **`telos`** | Telos's search (untrusted) | Telos's internal certificates, never shown to Lean | Telos's own verified certificate checks, run by `native_decide` | Logos's semantics, then the same bridge |

Three things follow from the table.

- **`telos` and `kairos` are closer than they look.** Telos is not a solver
  that is correct by construction throughout. Its search is untrusted, and an
  `unsat` stands only when an internal certificate passes a checker proved
  sound (Telos's README: "A bug in the search can make telos answer
  `unknown`, never wrongly"). Both Hermeneia routes therefore follow one
  pattern: an untrusted search, then a verified check, run by reflection. They
  differ in two respects only:
  - whose search it is: cvc5's, or Telos's port of it;
  - whether the certificate crosses a process boundary as text.
- **The real dividing line is reflection against reconstruction.** lean-smt
  is LCF-style reconstruction, as in Böhme and Weber's reconstruction of Z3
  proofs in Isabelle. The Hermeneia routes are reflective checking, as in
  SMTCoq and Lean's own `bv_decide`. In Barendregt and Barendsen's terms they
  are *autarkic*: the computation happens inside the proof. lean-smt is
  *skeptical*: the computation happens outside and is replayed. With
  `native_decide` on the reflective side, the trade is the familiar one: the
  compiler joins the trust base, and per-step proof terms disappear.
- **The two Hermeneia routes meet the goal in a different place from
  lean-smt.** lean-smt maps each cvc5 inference into Lean's logic, so it needs
  a Lean argument for **each rule**. Hermeneia maps the *meaning* of terms
  into Lean's logic once, so it needs an argument for **each symbol and
  sort**, and rules cost nothing. Almost every difference below comes from
  this.

## 2. Coverage: per rule against per symbol

### lean-smt: a cvc5 proof is only as good as its least-supported step

lean-smt reconstructs a proof by matching each cvc5 step against a table of
reconstructors (`Smt/Reconstruct.lean`, `reconstructProof`). A step with no
reconstructor becomes `addTrust`: an open metavariable, which reaches the user
as "unsolved goals". This makes lean-smt's coverage a **product** of three
factors:

> goals it reads × rules cvc5 chooses to use × rules with a reconstructor

The last factor is set by cvc5's behaviour, not by how hard the goal is.
Tracing lean-smt on the bit-vector goals shows this directly (2026-12-06,
`trace.smt.reconstruct.proof`):

| goal | cvc5's steps without a reconstructor |
| --- | --- |
| `x + y = y + x` on `BitVec 8` | `BV_POLY_NORM` (1 step) |
| `x * 3 = x + x + x` on `BitVec 8` | `BV_POLY_NORM` (2 steps) |

`BV_POLY_NORM` is a single rewrite, cvc5's normalisation of bit-vector
polynomials. lean-smt fails every bit-vector identity in the benchmark,
**at every width from 8 to 64**, always with the same "unsolved goals"
signature: commutativity, multiplication by a constant, distributivity and an
absorption identity. Only the first two were traced, so it is a hypothesis
that one rule accounts for all of them. The same goals take both Hermeneia
tactics under 0.5 s, except 1.3 s for `telos` on the 64-bit absorption
identity. The goals are not hard. They are routed through a step lean-smt
lacks.

This has two consequences beyond the benchmark.

- **Treadmill.** cvc5 adds rewrite rules regularly (CPC has 591), and every
  rule cvc5 starts using can turn a passing goal into a failing one. lean-smt
  must follow cvc5 rule by rule: 95 files under `Smt/Reconstruct/` today.
- **Pinning.** The coverage of a lean-smt release is tied to the exact cvc5
  it bundles. This is why it links a fixed cvc5 through FFI, and why the
  difference between cvc5 1.3.2 and 1.4.3.dev is a caveat on every comparison
  here.

### Hermeneia: rules are free, and symbols and sorts are the cost

Kairos is proved sound against Logos for **all** of CPC's rules, so
`kairos` inherits rule coverage whole. The bridge into Lean names 45
declarations of the semantics, 5 of the calculus and **no proof rules**
([`generality.md`](generality.md)). A new cvc5 rewrite costs Hermeneia nothing,
as long as Logos certifies it. That is Logos's job, and it is done once for
every client.

Coverage does not disappear; it moves ([`lean-smt.md`](lean-smt.md) §5.6). It
is bounded by:

1. **the reifier.** Which Lean terms are read as SMT terms, and which become
   opaque atoms.
2. **the bridge.** Which of Logos's 149 `SmtTerm` constructors have an
   evaluation law, and which sorts have a carrier (46 constructors today).
3. **the producer's completeness.** cvc5's for `kairos`. For `telos`, which
   parts of cvc5 Telos has ported; every `unknown` carries a reason code.

The first of these explains a pattern in [`results.md`](results.md): **most of
Hermeneia's wins over lean-smt on small goals are preprocessing, not solving.**
`%` and `/` by constants, `max`/`min`/`abs`, `∣`, `ℕ → ℝ` casts and decimals
are each rewritten by a proved step before any solver runs. cvc5 can decide
every one of these goals. lean-smt fails them in its translation or its
reconstruction, never in the solver. A reasonable expectation, not yet tested,
is that lean-smt could close most of this gap with preprocessing too. Its
per-rule treadmill would remain.

### Where the bounds are different in kind

| failure | lean-smt | Hermeneia |
| --- | --- | --- |
| the solver's proof uses an unsupported step | fails (`addTrust`) | cannot happen while Logos covers CPC |
| the goal uses a symbol outside the fragment | depends on lean-smt's translation | the symbol becomes an atom; sound, and complete whenever the goal follows without its meaning |
| the solver answers `unknown` or times out | fails | fails |
| reconstruction builds a wrong term | **the kernel rejects it** (seen: `nl_sq_pos` and `nl_mono`, "(kernel) application type mismatch") | no reconstruction exists |
| a wrong certificate | the kernel rejects it | the verified checker rejects it |

The fourth row matters for the trust argument (§4). lean-smt's reconstruction
is untrusted code that does fail, for example on `x > 1 ⊢ x * x > x`. The
failure is safe, because the kernel catches it.

## 3. Cost: proof size against search effort

Each design makes a different quantity the dominant cost.

| | dominant cost | grows with |
| --- | --- | --- |
| lean-smt | building and kernel-checking a Lean term per step | proof size, times the cost of each step's term |
| `kairos` | running Kairos on cvc5's proof | proof size, at a smaller constant |
| `telos` | Telos's search | search effort; no proof is kept |

This one table accounts for the scaling results below. On large, easy
goals a fourth cost mattered too, until 2026-12-11: Hermeneia's own (the last
paragraph of this section).

- **Linear chains.** Proofs are linear in n and search is trivial. The
  solver and the checker stay under a second, and since 2026-12-11 the whole
  tactic grows about linearly (0.9 → 1.9 s for `telos` from 256 to 512).
  lean-smt grows superlinearly from much earlier (0.85 → 11.2 →
  37.7 → 157 s as n doubles from 32 to 512), because each step's term carries
  the growing arithmetic context. That is a property of
  reconstruction, not of cvc5.
- **Diamonds (case splits).** Here proofs are exponential: 344k steps at
  n=12, and 549 MB of text at n=16. `kairos` pays proof size, at a constant
  far below lean-smt's (6.8 s against 189 s at n=12). `telos` pays search
  effort and keeps no proof, and is faster still (3.7 s). Until 2026-12-06 it
  lost to both here (348 s). That was mostly the interpreter, not a weaker
  search: an older compiled Telos already took 6.1 s
  ([`comparison.md`](comparison.md) §6).
- **Pigeonhole.** The proofs are large relative to the search. `telos`, which
  keeps no proof, wins (0.6 s at n=7, against 2.3 s for `kairos` and 15 s for
  lean-smt). So the rule is: when the proof is much larger than the search that found it, the
  route that keeps no proof wins.
- **Hard for any integration.** `x * x ≠ 2` at 32 bits times out on all
  three, because it is bit-level search that no integration can make
  cheaper. `2xy ≤ x² + y²` over `ℝ` fails on all three: cvc5 times out
  (30 s) and so does Telos. Both are limits of the solvers, not of how they are
  integrated, and no choice in this analysis changes them.

One cost was an artifact rather than a design choice: **until 2026-12-10, Telos
and Kairos ran in Lean's interpreter**. As native code (and in newer versions)
they are 5–93× faster on diamonds and pigeonhole at the largest sizes
([`results.md`](results.md)). lean-smt has less of this reserve. It could be
precompiled too, but in its default mode the kernel's share would stay, because
kernel checking has no compiled mode. *Measured 2026-12-11: precompiled,
lean-smt is 1.0–1.6× faster, in either mode
([`results.md`](results.md#precompiled-lean-smt)).*

**With native producers, Hermeneia's own code became the limit.** On the
512-hypothesis chain it was over 90% of 10 s. That was not inherent: it came from
three quadratic steps, removed on 2026-12-11, and the same goal now takes under
2 s ([`results.md`](results.md#hermeneias-own-overhead-2026-12-11)).

## 4. Trust: what each one asks you to believe

| | trusted beyond Lean's kernel | trusted, but only for completeness |
| --- | --- | --- |
| lean-smt | nothing (default); with opt-in `+native`, the compiler for its normalisation and evaluation steps, one axiom per step | cvc5, lean-smt's translation and reconstruction |
| `kairos` | the Lean compiler and runtime (`native_decide`) | cvc5, the proof text, Logos's parser, the reifier, the name tables |
| `telos` | the Lean compiler and runtime (`native_decide`) | Telos's search, the reifier |

Three points are easy to get wrong.

- **Logos's semantics is not trusted.** The bridge from Logos's semantics to
  Lean's propositions is a theorem with standard axioms. If Logos gave some
  SMT-LIB symbol the wrong meaning, the bridge would fail to prove for it.
  It could not produce a false Lean theorem. A shared semantics is
  infrastructure here, not an assumption.
- **The untrusted translations meet at a checked seam.** The reifier, cvc5,
  the parser and the name tables are all untrusted. `checkCore` compares the
  terms the producer refuted with the reified hypotheses, and `refute` is
  stated about those compared terms. So a translation error makes the tactic
  fail; it cannot prove a wrong theorem ([`replay.md`](replay.md) §0). This
  is the piece a reflective design most often gets wrong, and here it is
  closed.
- **The compiler is the only difference, and it is a large one.** It is the
  `bv_decide` trust class. Since December, Logos, Kairos and Telos all
  certify standard axioms only, so Hermeneia's one `native_decide` is now the
  only link in the chain that needs the compiler. lean-smt has the same
  option, `+native`: compiled code instead of kernel computation for
  polynomial normalisation, `evaluate` and `absorb`. In default mode those
  steps are reflective kernel computations, the same technique as Hermeneia's
  kernel route (§5) but applied to a few rules, not the whole check. With
  `+native` lean-smt is in the same trust class, step by step instead of once,
  and up to 2× faster on arithmetic ([`results.md`](results.md)).

## 5. What the design space suggests

Seen as two axes, *what is checked* (rules or semantics) and *how it is
checked* (the kernel or the compiler), the three systems occupy three of the
four corners:

| | checked by the kernel | checked by the compiler |
| --- | --- | --- |
| **per rule, in Lean's logic** | lean-smt | (nobody: no reason to) |
| **per symbol, through a verified semantics** | **empty: T2 / T1** | `telos`, `kairos` |

The empty corner is the research opportunity: **a kernel-checked proof whose
soundness comes from Logos's per-rule theorems rather than from Lean
reconstruction lemmas.** [`tactics-roadmap.md`](tactics-roadmap.md) §3 calls
this T2. If it worked, it would combine lean-smt's trust base with
Hermeneia's rule-free coverage. It would give up some speed, since the kernel
checks every step's side conditions. Three open questions decide it:

1. **Do Logos's per-rule theorems compose as terms?** Or only inside
   `correct___eo_is_refutation`'s induction? (K1)
2. **Do the side conditions reduce in the kernel?** The checker's whole run
   does not (`__eo_is_closed_rec` is compiled by well-founded recursion). Only
   9 of 4784 generated functions are compiled that way, so the per-step
   computations probably reduce, but this is unmeasured. (K2)
3. **What does kernel time per step cost on the families above?** If it
   tracks lean-smt's per-step cost, T2 gains coverage and loses nothing. If
   it is lower, because the per-rule lemmas are generic rather than built per
   goal, it gains both. (K3)

**First measurements (2026-12-06,
[`probes/kernel-replay/`](../probes/kernel-replay/README.md)).** The corner
is reachable.
- **Propositional, arithmetic and case-split proofs** of up to 411 steps
  check in Lean's kernel through Logos's unmodified soundness theorem, with
  standard axioms only.
- **Nothing is written per rule**, which answers K1.
- **The kernel cannot evaluate 33 of Logos's generated functions** (defined
  by well-founded recursion), reached by 22 rules. Hermeneia can supply
  kernel-reducible copies proved equal to them. It did so for the two rules
  these proofs need (`arith_poly_norm` and `process_scope`), which answers
  K2. A generator change in Logos would remove the need.
- **What remains is cost.** About 25 ms per step, 25–45× lean-smt. Sharing
  the proof term removed a large wall-clock overhead but not this: it is the
  kernel's evaluation of the checker itself.

Two other combinations follow directly from §§2–3. Neither needs new theory.

- **A portfolio.** `telos` wins when proofs are large relative to the search
  (pigeonhole and, since 2026-12-10, diamonds). `kairos` wins where cvc5 solves
  what Telos does not, or solves it much faster. Both close the same goals with
  the same theorem, so trying one and falling back to the other is sound for
  free.
- **A gap-filler for lean-smt** ([`lean-smt.md`](lean-smt.md) L4). When
  lean-smt reaches `addTrust`, as for `BV_POLY_NORM`, the step's statement is
  an ordinary SMT lemma. Ask cvc5 for a proof of that lemma and close it with
  `kairos`. lean-smt keeps its kernel-only path on every step it supports, and
  its open goals become proved goals at the price of `native_decide` on just
  those steps. If one rule accounts for all of lean-smt's bit-vector failures,
  as the traces suggest, this would recover all of them.

## 6. `telos` or `kairos`: which to build on

§1 shows the two routes share everything but the producer: the reader, the
checked seam, the theorem and the trust base. So the choice is not about
trust, and it is reversible, because a portfolio costs no proof (§5). It is
about **where the proof obligations for each inference live, and who pays to
keep them.**

### Where the soundness argument lives

- **Kairos: one proof, generated.** Kairos is generated from CPC's Eunoia
  source and proved to compute what Logos computes, so it inherits Logos's
  soundness for all 591 rules. When CPC changes, the checker and its
  equivalence proof are regenerated (174k of Kairos's 231k lines are
  generated proof; 24 functions are hand-written).
- **Telos: proofs per technique.** Telos certifies an `unsat` with several
  methods (its `verification/README.md`, "How answers are certified"):
  - CPC steps run through Logos's checker;
  - its own proved checkers: reverse unit propagation, Farkas combinations,
    equality proofs;
  - *static* and *semantic* fast paths in the rewriter and preprocessor, each
    with its own theorem. They exist because generic checking "re-does, in
    Logos's tree-recursive programs, work telos has already done".

  Telos is fast because it replaces generic checking with specialised,
  separately proved checks. Each one is an engineering gain and a proof to
  write and maintain. A lemma kind without a proof makes Telos answer
  `unknown`: some strings lemmas, so far. This is lean-smt's per-rule cost
  (§2), moved inside the producer. It is milder, because a gap costs
  completeness, never soundness, but it has the same shape: **work
  proportional to the solver's techniques, not to the logic.**

### Completeness grows differently

`kairos` is as complete as cvc5. `telos` is as complete as the part of cvc5
it has ported and certified. Coverage is level today (220 against 221 on
lean-smt's suite; the one difference, `Int/DvdTimeout`, is a resource limit)
because Hermeneia's fragment bounds both before either producer does. Search
speed no longer shows a gap on diamonds 12 (`telos` 3.7 s, `kairos` 6.8 s). It
did on `x * x ≠ 2` on 16 bits (3.4 s and 0.6 s, interpreted, not rerun). As
the reader grows to strings, arrays and datatypes, which cvc5 already has, coverage will
depend on the port.

### What favours `telos`

- **Typical goals.** No subprocess and no proof text. `telos` was fastest on
  67 of the 97 files of lean-smt's suite (253 s in all, against 309 s for
  `kairos` and 319 s for lean-smt).
- **Reproducibility.** Its proofs depend only on packages pinned by Lake.
  `kairos` uses whatever `cvc5` is on `PATH`, so a cvc5 update can change
  which goals pass. [`cvc5.toml`](../cvc5.toml) now names the cvc5 to use
  and the tactic warns on another, but the binary is still the user's.
  Pinning cvc5 in-process through lean-cvc5 would remove
  this ([`architecture.md`](architecture.md)).

### What favours `kairos`

- **Maintenance as cvc5 evolves.** Regeneration against CPC, instead of
  porting cvc5's search and proving each new fast path.
- **The kernel corner of §5.** T2 needs an explicit CPC proof, and `kairos`
  has one for every goal. Telos can print complete CPC proofs, but its fast
  paths are not CPC steps, so printing them means expanding them, which is
  the work they exist to avoid.
- **Generality.** A verified CPC checker serves any CPC producer and any Lean
  development. A verified solver serves the goals it solves, though Telos's
  value as a verified solver reaches beyond Hermeneia.

### Recommendation

What favours `telos` is about today's deployment. What favours `kairos` is
about how costs grow. The first can be recovered by pinning cvc5 in-process
and by keeping Telos in a portfolio. The second cannot be removed short of
finishing the port of cvc5. So:

1. Treat **CPC plus a verified checker** as the architecture. New theories go
   into the reader and the bridge, and are checked by Kairos.
2. Pin cvc5 in-process for `kairos`.
3. Keep `telos` as the fast first route of a portfolio, with `kairos` as the
   fallback.

Four questions could change this:

- **Q1.** Is Telos's search gap a missing technique, or the interpreter?
  *Answered for diamonds, 2026-12-10: mostly the interpreter* (§3). Open for
  bit-level search.
- **Q2.** What does Telos's printed CPC cost to check in Kairos? If it is
  cheap, both producers can sit behind one checker, and the kernel argument
  becomes producer-neutral.
- **Q3.** How fast does the port follow cvc5? Commit counts (Telos 262 in the
  last month, Kairos 49) measure activity, not cost. A better measure is how
  fast the `not-ported` and `missing-proof` reasons disappear on a fixed
  corpus.
- **Q4.** Does the first theory outside today's fragment confirm the
  completeness prediction above? Strings or arrays would be the test.

The producer-separating goals behind these figures are in
`bench/producers-2026-12-06.txt` and `bench/producers-hard-2026-12-06.txt`.
They are single runs, and the second was cut short after six goals.

## 7. Limits of this analysis

- **The causes in §2 are traced, but on few goals.** The `addTrust` rule was
  read off traces for two goals. The other bit-vector failures have the same
  "unsolved goals" signature, but they were not traced. An attempt to trace
  distributivity and absorption was cut short when the machine's temporary
  space ran out. The kernel type mismatch on `nl_sq_pos` was observed, not diagnosed
  to a reconstructor.
- **The cost predictions in §3 explain four families.** Each family was
  chosen by hand. A model that predicts results ought to be tested on a
  family chosen before the result is known.
- **Different cvc5s.** lean-smt uses 1.3.2 and `kairos` uses 1.4.3.dev, so
  some per-rule failures may change with the version. That is §2's point, but
  it also means a matched-version run is needed before reporting anything
  upstream.
- **Theories outside the fragment.** Strings, arrays and datatypes are left
  out. That is where lean-smt and cvc5 are strongest, and where Hermeneia's
  bridge would carry the cost: a new sort can reopen existing coverage proofs.

## References

- S. Böhme, T. Weber. *Fast LCF-style proof reconstruction for Z3.* ITP 2010.
- M. Armand, G. Faure, B. Grégoire, C. Keller, L. Théry, B. Werner. *A modular
  integration of SAT/SMT solvers to Coq through proof witnesses.* CPP 2011.
  (SMTCoq.)
- H. Barendregt, E. Barendsen. *Autarkic computations in formal proofs.*
  J. Automated Reasoning 28, 2002.
- R. McConnell, K. Mehlhorn, S. Näher, P. Schweitzer. *Certifying algorithms.*
  Computer Science Review 5(2), 2011. (Telos's internal certificates are this
  pattern.)

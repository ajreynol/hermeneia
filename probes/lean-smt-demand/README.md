# Probe: what do lean-smt's own test goals need?

C9 of [`docs/tactics-roadmap.md`](../../docs/tactics-roadmap.md): measure
demand before choosing the next theory. Two measurements, on lean-smt's test
suite at the commit pinned in [`bench/lean-smt`](../../bench/lean-smt)
(2026-12-05).

1. **[`run.py`](run.py): the queries.** Every test file is run with
   `set_option trace.smt true`, so each `smt` call logs the SMT-LIB query
   lean-smt sends to cvc5. Each query is classified by the features it uses
   (sorts, operators, quantifiers, function symbols), against what the
   Hermeneia tactics handle today. This is syntactic, on lean-smt's
   translation: it says what lean-smt's users ask of a solver.
2. **[`transplant.py`](transplant.py): the goals themselves.** Every `smt`
   call in the tests (outside `Unit/`, `Playground/`, `Reconstruction/`,
   `Solver/`, `Concretize/`) is replaced by `telos` or `kairos`, or left as it
   is for lean-smt, and each call site gets a verdict. A copy with every call
   replaced by `fail` checks that each site is actually elaborated; sites that
   are not are excluded, as are `smt_show` sites, which lean-smt only prints.
   lean-smt's hints are passed to the Hermeneia tactics, which take them as
   hypotheses (since C13; before, they were dropped).

```bash
probes/lean-smt-demand/run.py bench/lean-smt <out-dir>
probes/lean-smt-demand/transplant.py <telos|kairos|smt|smt-native> bench/lean-smt/.lake/packages/Smt/Test <out.json>
```

Results: [`queries-2026-12-05.json`](queries-2026-12-05.json) (features per
query) and [`sites-2026-12-05.json`](sites-2026-12-05.json) (verdict per call
site and route).

## 1. The queries

457 queries; 254 outside `Unit/`, lean-smt's translation unit tests, which
exercise one feature each on purpose and so say little about demand. Of the
254, **162 use only features the Hermeneia tactics handle**. The rest need
exactly:

| missing | queries | files |
| --- | ---: | ---: |
| bit-vectors | 42 | 8, all in `BitVec/` (20 queries in one) |
| quantifiers and uninterpreted sorts | 21 | 10 |
| quantifiers | 20 | 25 (with the above) |
| strings | 5 | 5 |
| uninterpreted sorts | 3 | 2 |
| `mod` by a variable | 1 | 1 |

## 2. The goals

236 call sites that lean-smt's suite attempts and that elaborate on all three
routes:

| | `telos` | `kairos` | lean-smt |
| --- | ---: | ---: | ---: |
| proved | 116 | 116 | 217 |

Every site either Hermeneia tactic proves, lean-smt proves too: this is
lean-smt's own suite, written for its translation. The two Hermeneia tactics
prove exactly the same sites. The 101 sites only lean-smt proves, by the
declaration they are in:

| cause | sites | kind of work |
| --- | ---: | --- |
| `ℚ` (lean-smt reads `Rat` as `Real`) | 27 | reader + one numeric sort; the `Real` machinery of C8 carries it |
| quantified hypotheses, `∃` goals | ~26 | a theory: quantifiers |
| bit-vectors | 19 | a theory; Lean's `bv_decide` is an alternative |
| small reader gaps: `p = q` on `Prop`; `Bool`-valued terms and `Bool` arguments; constant divisors written `x / (-1)` or `x / (2/3)` | ~14 | reader |
| lean-smt features: `@[smt_normalize]` definitions, `+mono` set lemmas | ~13 | out of scope |
| uninterpreted sorts alone | 2 | a sort kind; with quantifiers, most of `Auto.lean` and `Examples/Demo.lean` |

**After C10** (`ℚ`, closed numeral divisors, `p = q` on `Prop`; same sites,
[`sites-2026-12-05-c10.json`](sites-2026-12-05-c10.json)): `telos` and
`kairos` each prove **149** (from 116), lean-smt 217. No site was lost, and
the two tactics still agree on every site. Gained: `Rat/` 0 → 23 of 27,
`linarith.lean` 39 → 44 of 46, `Prop/` 18 → 22 of 25, `Int/` 28 → 29 of 40.
What remains there: `∃` goals, functions over `ℚ` (a cast `↑(f x)` is an
atom, so congruence is lost), `%` by a variable.

**After C11** (uninterpreted sorts;
[`sites-2026-12-05-c11.json`](sites-2026-12-05-c11.json)): **152** each
(from 149), none lost, the two tactics still in agreement. Gained:
`Bool/Symm.lean` and `Bool/Trans.lean` (equality of `Bool` terms, read at an
uninterpreted sort) and one site of `BitVec/ShiftAmount.lean` (a `BitVec`
equality needing only congruence). The goals with user-declared sorts in
`Auto.lean` and `Examples/Demo.lean` also quantify over them, so they wait
for quantifiers.

**After C12** (quantifiers, through the producers' own instantiation;
[`sites-2026-12-05-c12.json`](sites-2026-12-05-c12.json)): `telos` **164**,
`kairos` **165** (from 152), none lost. Gained: `Bool/Arity6.lean` 4,
`Int/Dvd.lean` 3, `linarith.lean` 2, one each in `Bool/Exists'`,
`Prop/Exists'`, `Int/ForallExists` and `Int/DvdTimeout`. The tactics disagree
on one site, `Int/DvdTimeout`: `telos` runs out of heartbeats there.

**After C13** (hints, `let`, `Nat` binders, `Bool` as a sort with its
operators defined by facts, `ℚ` under functions, and Skolemization that
actually runs; [`sites-2026-12-05-c13.json`](sites-2026-12-05-c13.json)):
`telos` **176**, `kairos` **177** (from 164/165), none lost, the tactics
still differing on `Int/DvdTimeout` only. Gained: the three
`Issues/Issue215*`, `Rat/linarith` 2, and one each in `Bool/Cong`,
`Bool/PropExt`, `Int/Let`, `Int/Binders`, `Nat/Exists'`, `Nat/Exists''` and
`Quant`. Of the 40 sites lean-smt proves and `kairos` does not, 18 are bit-vectors; 14 have user
sorts in `Sort u` (`Auto.lean`, `Examples/Demo`, `EUF/Example`); 5 need
`@[smt_normalize]`; 2 are nonlinear under a `ℚ` binder; 1 is
`EUF/Issue126`, where cvc5 answers unknown and Telos times out. The
`Issue215*` files define `notation "ℕ" => Nat`, which clashes with Mathlib's.
The transplant drops it, so these numbers were remeasured for `Issues/` and
`Bool/`, with the new `file-regex` argument.

**After C14** (sorts in any universe, hints over types instantiated at the
goal's types, cvc5's time limit;
[`sites-2026-12-06-c14.json`](sites-2026-12-06-c14.json)): `kairos` **186**,
`telos` **185**, none lost. Gained on both: `Examples/Demo` 3, `EUF/Example` 2,
`Auto.lean` 4.

**After C17** (bit-vectors;
[`sites-2026-12-06-c17.json`](sites-2026-12-06-c17.json)): `kairos` **209**,
`telos` **208**, none lost. All 23 gains are in `BitVec/` (37 recorded sites:
the tactics prove 29, lean-smt 24; 7 only the tactics). Of the 15 sites lean-smt
proves and `kairos` does not, 2 are bit-vectors: `negOverflow`, and
`smtRedor`, lean-smt's own definition.

**After C18** (definitions unfolded, by `@[hermeneia_unfold]`, to which the
transplant maps `@[smt_normalize]`, or by a hint;
[`sites-2026-12-06-c18.json`](sites-2026-12-06-c18.json)): `kairos` **214**,
`telos` **213**, none lost. Gained: `Int/Binders` 3, `Nat/Max` 2. lean-smt
proves 10 sites `kairos` does not: `Auto.lean` 5, `BitVec/Rewrites` 2,
`Rat/linarith` 2, `EUF/Issue126` 1.

**After C19** (`signExtend`, rotations, `uaddOverflow`, `negOverflow`,
`smtUDiv`; [`sites-2026-12-06-c19.json`](sites-2026-12-06-c19.json)):
`kairos` **221**, `telos` **220**, none lost, against lean-smt's 217. All 7
gains are in `BitVec/Rewrites` (`BitVec/` 36 of 37; the last is `smtRedor`).
lean-smt proves 9 sites `kairos` does not (`Auto.lean` 5, `Rat/linarith` 2,
`EUF/Issue126` 1, `smtRedor`); `kairos` proves 13 lean-smt does not.

**Rerun 2026-12-10** (Telos `48a7189`, Kairos `8c030e9`, Logos `7d6ace3`, the
pinned cvc5 `e34f48e`; [`sites-2026-12-10.json`](sites-2026-12-10.json)):
`kairos` **221**, `telos` **220**, the same verdict at every site. lean-smt's
verdicts were not rerun.

**lean-smt rerun 2026-12-11, in both its modes**
([`sites-2026-12-11.json`](sites-2026-12-11.json)). The new `smt-native` route
makes every call `smt +native`. The default mode proves **217**, the same
sites as on 2026-12-06. `+native` also proves **217**, the same sites as the
default mode. Each file was allowed 600 s, and none ran out. `telos` and
`kairos` are carried over from 2026-12-10. `kairos` proves 13 sites lean-smt
does not, and lean-smt 9 that `kairos` does not, in either mode.

The transplant now runs files in parallel (`--jobs`, default 2), with a
180 s timeout per file run (`--timeout`), and caches each file's reachability
probe. A full run of both tactics went from 70–90 minutes to 9.5 minutes.

The syntactic count of section 1 overstated coverage in one place before
C10: lean-smt translates `ℚ` to `Real`, so the `Rat/` queries looked covered
while the reader read `ℝ` only.

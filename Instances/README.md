# Instances

An **instance** discharges the contracts of
[`Hermeneia/Contract.lean`](../Hermeneia/Contract.lean) for one particular
configuration, against the *actual* generated declarations rather than a copy of
them. [`docs/contract.md`](../docs/contract.md#1-what-is-being-related) says why
that distinction is the whole point: there is no project-wide flag saying that
Logos matches Lean, only a family of contracts and a proof per configuration.

## What is here

Two Lake projects, because the two producers of
[`docs/replay.md`](../docs/replay.md) pin different Logos commits and one Lake
project resolves one Logos. They compile **the same bridge source**,
`HermeneiaCpc/Bridge.lean`.

| project | pins | targets |
| --- | --- | --- |
| `Instances/` (this directory) | Logos `926cb3a`, Telos `11f2d74` | `HermeneiaCpc` (default), `HermeneiaCpcFull`, `HermeneiaTelos` |
| [`Instances/Kairos/`](Kairos) | Logos `0fddfb6`, Kairos `e98c461` | `HermeneiaKairos` |

| file | target | what it is |
| --- | --- | --- |
| [`HermeneiaCpc/Bridge.lean`](HermeneiaCpc/Bridge.lean) | `HermeneiaCpc` | the reusable layers: the refutation seam (for an assumption list, and for one term), model realisation, sorts (`Bool`, `Int`, `ℝ`, each both directions), symbol laws. Names no proof rule, no calculus operator and no producer. |
| [`HermeneiaCpc/Example.lean`](HermeneiaCpc/Example.lean) | `HermeneiaCpc` | a hand-written CPC refutation carried to a Lean proposition, *conditional on* Logos's conclusion |
| [`HermeneiaCpc/Refutation.lean`](HermeneiaCpc/Refutation.lean) | `HermeneiaCpcFull` | discharges that condition with the real `correct___eo_is_refutation` |
| [`HermeneiaTelos/Example.lean`](HermeneiaTelos/Example.lean) | `HermeneiaTelos` | **Path T**: Telos's solver run inside Lean on `p`, `¬p` built as nodes; its `unsat` carried into Lean, with Telos's trusted translation checked |
| [`Kairos/HermeneiaKairos/Example.lean`](Kairos/HermeneiaKairos/Example.lean) | `HermeneiaKairos` | **Path K**: a cvc5 proof of the same query, checked by Kairos inside Lean, carried into Lean by the same bridge |

## Why these are outside the package

Hermeneia's default build has no external Lake dependencies, and Hermeneia is
[an island](../README.md#an-island): it writes only inside `tools/hermeneia/`
and appears on no other project's build path. The instances require Logos,
Mathlib, Telos and Kairos by git commit, so they are separate Lake projects;
everything they fetch and build is under their own `.lake/`. `lake build` in
the package still builds only the contract library and its synthetic checks.

Nothing here is imported by the package, and deleting this directory changes
nothing else.

## Running it

```bash
Instances/check-cpc.sh            # bridge + conditional example: minutes the first time
Instances/check-cpc.sh --full     # also the real discharge
Instances/check-cpc.sh --telos    # also the Telos path
Instances/check-kairos.sh         # the Kairos path (its own project)
```

**The Logos proofs are fetched, not built.** `--full`, `--telos` and the Kairos
path import Logos's rule proofs, which take hours to build. Logos's CI publishes
a build of them per commit; [`fetch-logos-build.sh`](fetch-logos-build.sh)
(adapted from Telos's) downloads the one for the pinned commit, about 2 GB, and
Lake accepts it when toolchain, Mathlib and sources match. **This trusts the
Logos CI run that built it**: Lean does not recheck an imported module's proofs.
Building them locally instead removes that trust.

Every theorem prints an axiom report. The revisions last checked are recorded in
[`docs/ledger.md`](../docs/ledger.md#evidence-baseline); a passing run against
other revisions is not a certification of them.

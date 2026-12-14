# Documentation

The index of Hermeneia's documents. The front page is
[`../README.md`](../README.md).

## Results and how to read them

| document | what it is for |
| --- | --- |
| [`results.md`](results.md) | **Current results:** coverage on lean-smt's suite by area, our suite, speed at scale against lean-smt in its default and `+native` modes and precompiled (2026-12-11) |
| [`trust-and-limits.md`](trust-and-limits.md) | **What the tactics trust and where they stop:** the `native_decide` tradeoff and the ways out, what is proved and what is not, and the issues for anyone adopting them |
| [`comparison.md`](comparison.md) | **The three-way comparison as first measured (2026-12-05):** coverage, scaling, memory, trust, and the method |
| [`analysis.md`](analysis.md) | **Why the three routes behave as they do:** reflection against reconstruction, coverage per rule against per symbol, what each design makes expensive, the empty kernel-checked corner, and which tactic to build on |

## Design

| document | what it is for |
| --- | --- |
| [`architecture.md`](architecture.md) | **How the two tactics are built:** the shared bridge, producers as Lean libraries, cvc5 as a subprocess, CPC as text, and the differences from lean-smt |
| [`tactics-roadmap.md`](tactics-roadmap.md) | Design choices, and the plans and record for speed (S), trust (T, K) and coverage (C) |
| [`replay.md`](replay.md) | The two replay paths and the R0–R5 build log |
| [`generality.md`](generality.md) | The dependency boundary, and what growth costs to maintain |
| [`contract.md`](contract.md), [`plan.md`](plan.md) | The contract design and the H0–H5 plan |
| [`lean-smt.md`](lean-smt.md) | What serving lean-smt would take (plan L0–L5) |

## Records

| document | what it is for |
| --- | --- |
| [`ledger.md`](ledger.md) | Per-sort and per-symbol status, semantic mismatches, pinned revisions, measurements |
| [`background.md`](background.md) | The charter (question, goals, out of scope) and the status inventory as of graduation (2026-12-05) |
| [`todo.md`](todo.md) | Internal: what is open, in order |

## Elsewhere in the repository

| document | what it is for |
| --- | --- |
| [`../Instances/README.md`](../Instances/README.md) | What an instance is, how the instances are built, and why they sit outside the package build |
| [`../bench/README.md`](../bench/README.md) | Producer-only timings (see `comparison.md` for the full comparison) |
| [`../probes/lean-smt-demand/README.md`](../probes/lean-smt-demand/README.md) | lean-smt's own test goals: what they need, and what each tactic proves |
| [`../probes/kernel-replay/README.md`](../probes/kernel-replay/README.md) | Kernel-only checking of cvc5 proofs with Logos's checker and theorem |
| [`../probes/cpc-coverage/README.md`](../probes/cpc-coverage/README.md) | Whether Logos checks the CPC proofs cvc5 emits under lean-smt's own options (cvc5 → CPC → `logos` on small queries) |

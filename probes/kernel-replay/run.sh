#!/usr/bin/env bash
# Kernel-only checking of CPC proofs with Logos's checker (K2/K3 of
# docs/tactics-roadmap.md). Copies the sources to Instances/Bench/kr (ignored
# by git), asks cvc5 for proofs of the .smt2 files, generates one Lean file per
# proof, and checks each with `lake lean`, printing the kernel times.
#
#   probes/kernel-replay/run.sh            (needs cvc5 on PATH)
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
inst="$here/../../Instances"
out="$inst/Bench/kr"
mkdir -p "$out"
cp "$here"/Reducible.lean "$here"/Gen.lean "$here"/WF.lean "$out/"
files=""
for f in "$here"/*.cpc; do files="$files $f"; done
for f in "$here"/*.smt2; do
  p="$out/$(basename "${f%.smt2}").cpc"
  cvc5 --dag-thresh=0 --simplification=none --proof-elim-subtypes --proof-granularity=dsl-rewrite \
    --no-proof-chain-m-res --dump-proofs --proof-format=cpc "$f" | sed '1,2d;$d' > "$p"
  files="$files $p"
done
cd "$inst"
K2_FILES="$files" lake lean Bench/kr/Gen.lean 2>&1 | grep '^wrote' || true
for k in Bench/kr/K_*.lean; do
  echo "== $k"
  lake lean "$k" 2>&1 | grep -E "^\[Elab.command\].*theorem k_|k_unsat' depends|error" | cut -c1-120 || true
done

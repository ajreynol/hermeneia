#!/usr/bin/env bash
# Kernel-only checking of CPC proofs with Logos's checker (K2, K3 and K5 of
# docs/tactics-roadmap.md). Asks cvc5 for proofs of the .smt2 files, regenerates
# Dispatch.lean from Logos's source, writes Instances/Bench/kr/All.lean (ignored
# by git: Reducible.lean, Dispatch.lean, Check.lean and one
# `kernel_refute` per proof), and checks it with `lake lean`, printing each
# proof's times and axioms.
#
#   probes/kernel-replay/run.sh            (needs cvc5 on PATH)
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
inst="$here/../../Instances"
out="$inst/Bench/kr"
mkdir -p "$out"
files=""
for f in "$here"/*.cpc; do files="$files $f"; done
for f in "$here"/*.smt2; do
  p="$out/$(basename "${f%.smt2}").cpc"
  cvc5 --dag-thresh=0 --simplification=none --proof-elim-subtypes --proof-granularity=dsl-rewrite \
    --no-proof-chain-m-res --dump-proofs --proof-format=cpc "$f" | sed '1,2d;$d' > "$p"
  files="$files $p"
done
"$here"/gen_dispatch.py "$inst"/.lake/packages/LogosVerification/Cpc/Logos.lean > "$here"/Dispatch.lean
{
  cat "$here"/Reducible.lean "$here"/Dispatch.lean "$here"/Check.lean
  for f in $files; do
    n="$(basename "${f%.cpc}" | tr - _)"
    echo "kernel_refute $n \"$f\""
    echo "#print axioms $n.unsat"
  done
} > "$out/All.lean"
cd "$inst"
/usr/bin/time -f "wall-clock %e s, peak memory %M KB" lake lean Bench/kr/All.lean 2>&1 |
  grep -E "build\+add|\.unsat' depends|error|wall-clock" | sed 's/^info: [^ ]* //' || true

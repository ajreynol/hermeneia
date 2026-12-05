#!/usr/bin/env bash
# Check the instances against the Logos (and Telos) commits pinned in
# Instances/lakefile.toml.
#
#   usage: check-cpc.sh [--full] [--telos]
#
# Default: the bridge and the conditional example (HermeneiaCpc). These need
# only the SMT-LIB semantics and its type-preservation layer: a few minutes the
# first time, then seconds.
#
# --full:  also Refutation.lean (HermeneiaCpcFull), which discharges the
#          soundness hypothesis with the real `correct___eo_is_refutation`.
#          That imports all of Logos's rule proofs, so this first fetches the
#          build Logos's CI published for the pinned commit (fetch-logos-build.sh,
#          about 2 GB) rather than building them (hours).
# --telos: also the Telos path (HermeneiaTelos): Telos's solver run inside
#          Lean, and its `unsat` carried into Lean. Implies --full's fetch, and
#          builds Telos and its proofs.
#
# Everything is written under Instances/.lake/; no neighbouring checkout is
# read or written.

set -euo pipefail

full=0; telos=0
for a in "$@"; do
  case "$a" in
    --full) full=1 ;;
    --telos) full=1; telos=1 ;;
    *) echo "usage: $(basename "$0") [--full] [--telos]" >&2; exit 2 ;;
  esac
done

cd "$(dirname "${BASH_SOURCE[0]}")"

lake exe cache get
if [ "$full" -eq 1 ]; then
  ./fetch-logos-build.sh
fi

targets=(HermeneiaCpc)
[ "$full" -eq 1 ] && targets+=(HermeneiaCpcFull)
[ "$telos" -eq 1 ] && targets+=(HermeneiaTelos)

echo "== lake build ${targets[*]}"
lake build "${targets[@]}"

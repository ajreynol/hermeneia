#!/usr/bin/env bash
# A dated record of what builds and what is proved at the current commit,
# while no CI builds the instance projects (memory no longer prevents it: see
# README.md, "There is no CI build yet"). Builds both instance projects and
# their test suites, prints the axioms of the reflection theorems, reruns
# bench/compare.py, and writes bench/pin-<date>-<commit>.txt (and the
# comparison's JSON beside it).
#
#   scripts/pin-check.sh [--repeat N]        (default 1)
#
# Run from a clean checkout of the commit to record: the record names the
# commit, and says so if the tree had uncommitted changes.
set -euo pipefail
cd "$(dirname "$0")/.."
repeat=1
log="${TMPDIR:-/tmp}/pin-check-build.log"
if [ "${1:-}" = "--repeat" ]; then repeat="$2"; fi

commit=$(git rev-parse --short=12 HEAD)
dirty=$(git status --porcelain --untracked-files=no | wc -l)
date=$(date +%F)
out="bench/pin-$date-$commit.txt"
json="bench/pin-$date-$commit.json"

{
  echo "# Pin check, $date"
  echo
  echo "commit: $commit$([ "$dirty" -gt 0 ] && echo " (with $dirty uncommitted changes)")"
  echo "toolchain: $(cat Instances/lean-toolchain)"
  echo "cvc5: $(cvc5 --version | head -n 1)"
  python3 scripts/check-cvc5-pin.py || echo "cvc5 pin check: FAILED"
  for m in Instances/lake-manifest.json bench/lean-smt/lake-manifest.json; do
    python3 - "$m" <<'EOF'
import json, sys
d = json.load(open(sys.argv[1]))
pins = [f"{p['name']} {p['rev'][:12]}" for p in d["packages"]
        if p.get("rev") and p["name"] in
        ("TelosVerification", "LogosVerification", "KairosVerification", "Smt", "mathlib")]
print(f"{sys.argv[1]}: " + ", ".join(pins))
EOF
  done
  echo
  echo "## Builds and test suites"
  echo
  for t in "Instances HermeneiaTelos.ProverTest" "Instances HermeneiaKairos.ProverTest"; do
    set -- $t
    start=$(date +%s)
    if (cd "$1" && lake build "$2" > "$log" 2>&1); then
      res="ok"
    else
      res="FAILED"
    fi
    n=$(grep -c "^example\|^theorem" "$1/${2//.//}.lean" || true)
    echo "$2: $res ($n declarations, $(( $(date +%s) - start ))s)"
    grep -E "depends on axioms" "$log" | grep -E "refute[TK]?'|refute'" \
      | sed 's/^info: /  /' || true
    [ "$res" = ok ] || tail -n 20 "$log"
  done
  echo
  echo "## bench/compare.py"
  echo
  python3 bench/compare.py --repeat "$repeat" --out "$json"
} 2>&1 | tee "$out"
echo "wrote $out and $json"

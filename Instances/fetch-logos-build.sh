#!/usr/bin/env bash
#
# Fetch Logos's prebuilt proof build for the Logos commit this instance pins,
# so that `lake build HermeneiaCpcFull` (Refutation.lean, which imports
# `Cpc.Proofs.Checker`) builds only Hermeneia's own files instead of hours of
# Logos's proofs. Adapted from Telos's scripts/fetch-logos-build.sh.
#
# Logos's CI publishes, for each commit of its main whose proof it built, the
# pre-release build-<commit> of github.com/cvc5/logos. Here the checker package
# and the verification package are one clone (LogosVerification, subDir
# verification, whose `Cpc` is `path = ".."`):
#
#   .lake/build               -> .lake/packages/Cpc/.lake/build if Lake resolved
#                                `Cpc` as its own package (it does once Telos is
#                                required), else .lake/packages/LogosVerification/.lake/build
#   verification/.lake/build  -> .lake/packages/LogosVerification/verification/.lake/build
#
# Lake takes it as up to date only if the toolchain, platform, Mathlib and
# Logos's sources match those it was built with; otherwise it rebuilds what
# differs. Lean does not recheck an imported module's proofs, so using this
# build trusts the Logos CI run that made it.
#
#   ./fetch-logos-build.sh          fetch and unpack it
#   ./fetch-logos-build.sh --check  only say whether it is published
#   ./fetch-logos-build.sh --dir Kairos   for the Kairos-pinned project
#
# Run `lake update` (or `lake exe cache get`) here first.

set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="cvc5/logos"

check_only=false
while [ $# -gt 0 ]; do
  case "$1" in
    --check) check_only=true ;;
    --dir) shift; here="$(cd "$1" && pwd)" ;;
    *) echo "Usage: $0 [--check] [--dir PROJECT]" >&2; exit 1 ;;
  esac
  shift
done
pkg="${here}/.lake/packages/LogosVerification"

rev="$(python3 -c 'import json,sys
for p in json.load(open(sys.argv[1]))["packages"]:
    if p["name"] == "LogosVerification": print(p["rev"])' "${here}/lake-manifest.json")"
[ -n "${rev}" ] || { echo "error: no LogosVerification in lake-manifest.json" >&2; exit 1; }
tag="build-${rev}"
url="https://github.com/${repo}/releases/download/${tag}"

dl="${here}/.lake/logos-build"
rm -rf "${dl}"; mkdir -p "${dl}"
trap 'rm -rf "${dl}"' EXIT

if ! curl -fsL -o "${dl}/SHA256SUMS" "${url}/SHA256SUMS"; then
  echo "No Logos proof build is published for ${rev} (no release ${tag} of ${repo})." >&2
  exit 2
fi
mapfile -t parts < <(awk '{print $2}' "${dl}/SHA256SUMS" | sed 's/^\*//' | sort)
[ "${#parts[@]}" -gt 0 ] || { echo "error: ${tag}'s SHA256SUMS lists no files" >&2; exit 1; }
os="$(uname -s | tr '[:upper:]' '[:lower:]')"; arch="$(uname -m)"
case "${parts[0]}" in
  *-"${os}-${arch}".tar.zst.*) ;;
  *) echo "error: ${tag} is for another platform (${parts[0]}), not ${os} ${arch}" >&2; exit 1 ;;
esac
if ${check_only}; then echo "${tag} is published: ${parts[*]}"; exit 0; fi

[ -d "${pkg}" ] || { echo "error: ${pkg} is missing: run lake update first" >&2; exit 1; }
have="$(git -C "${pkg}" rev-parse HEAD)"
[ "${have}" = "${rev}" ] || { echo "error: ${pkg} is at ${have}, not the pinned ${rev}" >&2; exit 1; }

echo "Downloading ${tag} (${#parts[@]} part(s), about 2 GB)"
for p in "${parts[@]}"; do curl -fsSL --retry 3 -o "${dl}/${p}" "${url}/${p}"; done
(cd "${dl}" && sha256sum --quiet -c SHA256SUMS)

echo "Unpacking"
mkdir -p "${dl}/x"
for p in "${parts[@]}"; do cat "${dl}/${p}"; rm -f "${dl}/${p}"; done | zstd -dc | tar -xf - -C "${dl}/x"
[ -d "${dl}/x/.lake/build" ] && [ -d "${dl}/x/verification/.lake/build" ] || {
  echo "error: ${tag} does not hold .lake/build and verification/.lake/build" >&2; exit 1; }

place() { rm -rf "$2"; mkdir -p "$(dirname "$2")"; mv "$1" "$2"; }
# The checker package `Cpc` is its own package when another requirement (Telos)
# names it by git; otherwise it is LogosVerification's `path = ".."`.
cpc="${here}/.lake/packages/Cpc"
[ -d "${cpc}" ] || cpc="${pkg}"
place "${dl}/x/.lake/build" "${cpc}/.lake/build"
place "${dl}/x/verification/.lake/build" "${pkg}/verification/.lake/build"
echo "Logos's proof build for ${rev} is in place."

#!/usr/bin/env bash
# Check the Kairos path (docs/replay.md §3, R3): Instances/Kairos/, pinned to
# Kairos and to the Logos commit Kairos pins. Fetches Logos's published proof
# build for that commit (about 2 GB), then builds Kairos, its generated
# verification, its soundness composition, the shared bridge, and the example.
# Everything is written under Instances/Kairos/.lake/.

set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "${here}/Kairos"
lake exe cache get
"${here}/fetch-logos-build.sh" --dir "${here}/Kairos"
lake build HermeneiaKairos

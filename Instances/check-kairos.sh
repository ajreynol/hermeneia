#!/usr/bin/env bash
# Check the Kairos path (docs/replay.md §3, R3): the same as
# `check-cpc.sh --kairos`. Fetches Logos's published proof build for the pinned
# commit (about 2 GB), then builds Kairos, its generated verification, its
# soundness composition, the bridge, and the example. Everything is written
# under Instances/.lake/.

set -euo pipefail
exec "$(dirname "${BASH_SOURCE[0]}")/check-cpc.sh" --kairos

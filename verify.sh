#!/usr/bin/env bash
# From the project root, after fetching the pinned mathlib cache.
set -euo pipefail
export LEAN_ABORT_ON_PANIC=1
lean --version
lake build
lake env lean -t0 Audit.lean
lake env bash replay.sh

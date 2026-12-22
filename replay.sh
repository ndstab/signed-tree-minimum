#!/usr/bin/env bash
# Run with lake env bash replay.sh after lake build.
set -euo pipefail
export LEAN_ABORT_ON_PANIC=1
modules=$(lean --run Replay.lean --list)
[[ -n "$modules" ]]
while IFS= read -r mod; do
    lean --run Replay.lean "$mod"
done <<< "$modules"
lean --run Replay.lean --axioms
echo 'Kernel replay completed.'

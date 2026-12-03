#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

if [[ -n ${GRID_LEAN_BIN:-} ]]; then
  export PATH="$GRID_LEAN_BIN:$PATH"
fi
[[ $(lean --version) == 'Lean (version 4.34.1,'* ]]
packages=${GRID_PACKAGES:-.lake/packages}
[[ $(git -C "$packages/mathlib" rev-parse HEAD) == d13f23b723b8a846827a245b89c10fc7d3f11612 ]]
mkdir -p .build

export LEAN_PATH="$PWD/.build"
for lib in "$packages"/*/.lake/build/lib/lean; do
  if [[ -d "$lib" ]]; then
    LEAN_PATH="$LEAN_PATH:$(realpath "$lib")"
  fi
done

python3 -IB build-proof.py
lean --root=lean -DwarningAsError=true lean/Axioms.lean
lean --root=lean -DwarningAsError=true lean/PartialAudit.lean

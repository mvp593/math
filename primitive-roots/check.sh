#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
packages=${LEAN_PACKAGES:-/work/problems/catalan/candidate-269.78163755-434/.lake/packages}
bin=${LEAN_BIN:-/work/.math-state/lean-cache/elan/toolchains/leanprover--lean4---v4.34.1/bin}
test "$(git -C "$packages/mathlib" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
"$bin/lean" --version | grep -F 'version 4.34.1,'
export LEAN_PATH=.
for pkg in "$packages"/*; do
    if [[ -d "$pkg/.lake/build/lib/lean" ]]; then
        LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
    fi
done
exec "$bin/lean" -DwarningAsError=true PrimitiveRootPrimes.lean

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

if [[ -n ${SIDORENKO_TOOLCHAIN:-} ]]; then
  export PATH="$SIDORENKO_TOOLCHAIN/bin:$PATH"
fi
[[ $(lean --version) == 'Lean (version 4.37.0-rc1,'* ]]
packages=${SIDORENKO_PACKAGES:-.lake/packages}
[[ $(git -C "$packages/mathlib" rev-parse HEAD) == 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 ]]

mkdir -p .build/Sidorenko
export LEAN_PATH="$PWD/.build"
for dep in "$packages"/*/.lake/build/lib/lean; do
  if [[ -d "$dep" ]]; then
    LEAN_PATH="$LEAN_PATH:$(realpath "$dep")"
  fi
done
for module in Graph Rank Certificate Reverse GenericBasis Sequence Counters ResidualBridge; do
  lean -o ".build/Sidorenko/$module.olean" "Sidorenko/$module.lean"
done
lean Audit.lean

#!/usr/bin/env bash
# Emit an .olean from an already checked prefix and a short source tail.
# LEAN_PATH must match the snapshot creation environment.
set -euo pipefail
[[ $# = 5 ]] || { echo 'usage: emit-snapshot.sh LEAN OUTPUT SOURCE_ROOT MODULE.lean SNAPSHOT' >&2; exit 2; }
lean=$(realpath "$1")
output=$(realpath "$2")
src=$(realpath "$3/$4")
module=$4
snapshot=$(realpath "$5")
[[ "$module" != /* && "$module" != *..* && "$module" == *.lean && -s "$snapshot" ]]
out=$output/${module%.lean}.olean
lock=$output.locks/${module%.lean}.olean.lock
mkdir -p "${lock%/*}" "${out%/*}"
exec 9>"$lock"
flock -x 9
if [[ -f "$out" ]]; then echo "Reusing $out"; exit 0; fi
tmp=$(mktemp -d "${out%/*}/stage.XXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
cd "${snapshot%/*}"
mkdir -p "$(dirname "$module")"
if [[ ! "$src" -ef "$module" ]]; then cp -- "$src" "$module"; fi
ulimit -s 262144
timeout 59s "$lean" -j 2 -s 262144 -Dlinter.all=false --incr-load="${snapshot##*/}" \
  -Dinternal.cmdlineSnapshots=false -o "$tmp/${out##*/}" "$module"
for file in "$tmp"/*; do
  [[ "$file" == "$tmp/${out##*/}" ]] || mv -- "$file" "${out%/*}/"
done
mv -- "$tmp/${out##*/}" "$out"
echo "Built $out"

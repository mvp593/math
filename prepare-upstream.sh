#!/usr/bin/env bash
# Fetch the pinned elliptic-curve dependencies without redistributing their sources.
set -euo pipefail
cd "$(dirname "$0")"
pin=ebc772961adcfd9f0df0dbc5af719f7d3fa4860a
repo=https://github.com/elliotglazer/diophantine-z-q.git
mkdir -p .lake
scratch=$(mktemp -d .lake/glazer.XXXXXXXX)
trap 'rm -rf "$scratch"' EXIT
if [[ -e upstream-src ]]; then
  echo 'upstream-src already exists; use a fresh package checkout to regenerate it.' >&2
  exit 1
fi
git init -q "$scratch/repo"
git -C "$scratch/repo" fetch --quiet --depth 1 "$repo" "$pin"
git -C "$scratch/repo" checkout --quiet --detach FETCH_HEAD
[[ $(git -C "$scratch/repo" rev-parse HEAD) == "$pin" ]]
for patch in glazer-v437.patch glazer-local-v437.patch; do
  git -C "$scratch/repo" apply "$(pwd)/$patch"
done
while IFS= read -r path; do
  dest="$scratch/output/${path#lean/}"
  mkdir -p "$(dirname "$dest")"
  cp "$scratch/repo/$path" "$dest"
done < upstream-files.txt
mv "$scratch/output" upstream-src

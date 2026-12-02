#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=.
python3 generate.py
lean -o Replay.olean Replay.lean
lean -o Table.olean Table.lean
lean -o Blank.olean Blank.lean
lean -o BlankFrame.olean BlankFrame.lean
printf '%s\n' Range*.lean | xargs -n1 -P "${JOBS:-4}" bash -ec 'lean -o "${1%.lean}.olean" "$1"' _

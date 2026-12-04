#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_BIN:?Set LEAN_BIN to the Lean 4.34.1 bin directory}"
: "${LEAN_PACKAGES:?Set LEAN_PACKAGES to the package directory containing the pinned Mathlib checkout}"
: "${BUILD_DIR:?Set BUILD_DIR to a dedicated directory for compiled review artifacts}"
if [[ ! -d sieve-sources/Artin ]]; then
    echo "Run python3 prepare-sieve-sources.py with the pinned archive before building." >&2
    exit 1
fi
python3 - <<'PY'
import csv
import hashlib
from pathlib import Path
import re
import sys

roots = [Path('xu-port'), Path('.'), Path('review-sources'), Path('sieve-sources')]
with Path('sources/review-inventory.tsv').open() as inventory:
    for row in csv.DictReader(inventory, delimiter='\t'):
        atoms = [quoted or plain for quoted, plain in
                 re.findall(r'«([^»]*)»|([^.»«]+)', row['module'])]
        path = Path(*atoms[:-1], atoms[-1] + '.lean')
        source = next((root / path for root in roots if (root / path).is_file()), None)
        if source is None or hashlib.sha256(source.read_bytes()).hexdigest() != row['sha256']:
            sys.exit(f"Missing or changed source: {row['module']}")
PY
python3 xu-port/build-closure.py --lean "$LEAN_BIN/lean" --packages "$LEAN_PACKAGES" \
  --root xu-port --root . --root review-sources --root sieve-sources \
  --output "$BUILD_DIR" --jobs "${JOBS:-4}" --lean-threads "${LEAN_THREADS:-4}" \
  --timeout "${LEAN_TIMEOUT:-1800}" --keep-going "$@" VerifyTarget

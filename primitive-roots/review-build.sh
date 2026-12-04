#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_BIN:?Set LEAN_BIN to the Lean 4.34.1 bin directory}"
: "${LEAN_PACKAGES:?Set LEAN_PACKAGES to the package directory containing the pinned Mathlib checkout}"
: "${BUILD_DIR:?Set BUILD_DIR to a dedicated directory for compiled review artifacts}"
archive=${BHARGAVA_ARCHIVE:-sources/artin_positive_proportion_lean_checked_core.zip}
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
printf '%s  %s\n' 64989cdf9e312e937d43ba8bf983481cafb0780e8022cd32ff024226cf545187 "$archive" | sha256sum -c
unzip -q "$archive" -d "$scratch"
patch -d "$scratch/artin_lean" -p1 <xu-port/bhargava-review-4341.patch
python3 - "$scratch/artin_lean" <<'PY'
import csv
import hashlib
from pathlib import Path
import re
import sys

roots = [Path('xu-port'), Path('.'), Path('review-sources'), Path(sys.argv[1])]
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
  --root xu-port --root . --root review-sources --root "$scratch/artin_lean" \
  --output "$BUILD_DIR" --jobs "${JOBS:-4}" --lean-threads "${LEAN_THREADS:-4}" \
  --timeout "${LEAN_TIMEOUT:-1800}" --keep-going "$@" VerifyTarget

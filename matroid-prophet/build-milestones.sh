#!/usr/bin/env bash
# Safe audit only. The historical version compiled many .olean files and upstream
# modules in parallel; it is intentionally disabled to avoid resource spikes/writes.
set -euo pipefail
cd "$(dirname "$0")"
python3 reference/matroid-prophet-tight-corner-352d725190832358c125dca80350d7baa899317d/check_C.py
python3 reference/matroid-prophet-tight-corner-352d725190832358c125dca80350d7baa899317d/check_C.py --selftest
python3 audit-target.py
python3 audit-parameters.py
printf '%s\n' 'Safe audit complete. No Lean compilation or .olean writes were performed.'

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
python3 check_literal_tables.py
lean -o Startup191.olean Startup191.lean
lean -o Protocol191.olean Protocol191.lean
lean -o RegisterTrace191.olean RegisterTrace191.lean
lean -o Decoder191SourceData.olean Decoder191SourceData.lean
lean -o Decoder191.olean Decoder191.lean

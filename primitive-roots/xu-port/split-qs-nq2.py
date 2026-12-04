#!/usr/bin/env python3
"""Isolate the class-group integralization lemma from the narrow sieve."""
import argparse
import hashlib
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('xu', type=Path)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path)
a = p.parse_args()
path = Path('ArtinPrimitiveRoots/A2/Proofs/A2-QS-NARROW/NQ.lean')
source = (a.xu / path).read_bytes()
if hashlib.sha256(source).hexdigest() != 'c06df991fba2c63a862133d3edd41fa7f5ad3dcf8e61245f45af963cb53b3ede':
    p.error(f'unexpected original {path}')
if a.compiled is not None and (a.compiled / path.with_suffix('.olean')).is_file():
    raise SystemExit(0)
lines = source.decode().splitlines(keepends=True)
part = path.with_stem('Integralize')
out = a.overlay / part
out.parent.mkdir(parents=True, exist_ok=True)
if a.compiled is None or not (a.compiled / part.with_suffix('.olean')).is_file():
    out.write_text(lines[1] + lines[2] + '\n' + ''.join(lines[17:30] + lines[651:862]) + lines[-1])
(a.overlay / path).write_text('import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-NARROW».Integralize\n'
                             + ''.join(lines[:651] + lines[862:]))

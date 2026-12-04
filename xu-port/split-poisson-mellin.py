#!/usr/bin/env python3
"""Check the Gaussian shear majorant independently of Mellin integrability."""
import argparse
import hashlib
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path)
a = p.parse_args()
root = Path('ArtinPrimitiveRoots/A2/Poisson')
path = root / 'MissingPart040.lean'
helper = root / 'MissingMellinMajorant.lean'
if a.compiled is not None and (a.compiled / path.with_suffix('.olean')).is_file():
    raise SystemExit(0)
imp = 'import ArtinPrimitiveRoots.A2.Poisson.MissingMellinMajorant\n'
source = (a.overlay / path).read_bytes()
if source.startswith(imp.encode()):
    raise SystemExit(0)
if hashlib.sha256(source).hexdigest() != 'ca3c6d20c3b6b72ee1fab35b93cff96bb0d8f86e0c4141169b0b75953846d29d':
    p.error('generate the Poisson sections before splitting Mellin integrability')
lines = source.decode().splitlines(keepends=True)
if a.compiled is None or not (a.compiled / helper.with_suffix('.olean')).is_file():
    (a.overlay / helper).write_text(''.join(lines[:113] + lines[304:]))
(a.overlay / path).write_text(imp + ''.join(lines[1:29] + lines[113:]))

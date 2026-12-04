#!/usr/bin/env python3
"""Give the reflection proof access to local unit lemmas without Theta.Res."""
import argparse
import hashlib
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('xu', type=Path)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path)
a = p.parse_args()
path = Path('ArtinPrimitiveRoots/Proofs/th_factor_b/Analytic.lean')
source = (a.xu / path).read_bytes()
if hashlib.sha256(source).hexdigest() != 'd548a1655884d7f275447f375ceb2e572012b5fbb9269747286667cb2deb99c3':
    p.error(f'unexpected original {path}')
if a.compiled is not None and (a.compiled / path.with_suffix('.olean')).is_file():
    raise SystemExit(0)
lines = source.decode().splitlines(keepends=True)
local = path.with_stem('UnitPart')
out = a.overlay / local
out.parent.mkdir(parents=True, exist_ok=True)
if a.compiled is None or not (a.compiled / local.with_suffix('.olean')).is_file():
    out.write_text('import ArtinPrimitiveRoots.Theta.Shared\n' + ''.join(lines[1:54])
                   + 'end ArtinPrimitiveRoots.A1.Theta\n')
(a.overlay / path).write_text(lines[0] + 'import ArtinPrimitiveRoots.Proofs.th_factor_b.UnitPart\n'
                             + ''.join(lines[1:17] + lines[54:]))

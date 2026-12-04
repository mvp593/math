#!/usr/bin/env python3
"""Isolate finite cutoff, complex estimates, and archimedean factor checks."""
import argparse
import hashlib
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path)
a = p.parse_args()
base = Path('ArtinPrimitiveRoots/A2/Reflection')
mod = 'ArtinPrimitiveRoots.A2.Reflection.'
path = base / 'MissingPart008.lean'


def cached(path):
    return a.compiled is not None and (a.compiled / path.with_suffix('.olean')).is_file()


if cached(path):
    raise SystemExit(0)
source = (a.overlay / path).read_text()
if source.startswith(f'import {mod}MissingSheetFinite\n'):
    raise SystemExit(0)
if hashlib.sha256(source.encode()).hexdigest() != 'e01b8f6ad8805b1103e76d806dbcdf82b4c95451facb6aaf5582c486c698ac88':
    p.error(f'unexpected original {path}')
lines = source.splitlines(keepends=True)
all_imports = []
for suffix, lo, hi, deps in (
    ('Finite', 21, 84, []),
    ('Complex', 84, 191, []),
    ('Arch', 191, 251, ['Complex']),
):
    part = base / f'MissingSheet{suffix}.lean'
    all_imports.append(f'import {mod}{part.stem}\n')
    if not cached(part):
        imports = [f'import {mod}MissingSheet{d}\n' for d in deps] or lines[:1]
        (a.overlay / part).write_text(''.join(imports + lines[1:21] + lines[lo:hi] + lines[251:]))
(a.overlay / path).write_text(''.join(all_imports))

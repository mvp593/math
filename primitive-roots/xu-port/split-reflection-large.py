#!/usr/bin/env python3
"""Isolate long declaration checks in the reflection development."""
import argparse
import hashlib
from pathlib import Path

# SHA, first body line, ending scope line, and (start, stop, dependencies).
PROFILES = {
    19: ('00014e6160e76a20f21e8e325a987038506c64aa2fb483d15d63009c09747d01', 22, 220,
         [(22, 63, ()), (63, 158, ()), (158, 220, (22,))]),
}
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('overlay', type=Path)
p.add_argument('parts', type=int, nargs='+', choices=PROFILES)
p.add_argument('--compiled', type=Path)
a = p.parse_args()
base = Path('ArtinPrimitiveRoots/A2/Reflection')
mod = 'ArtinPrimitiveRoots.A2.Reflection.'


def cached(path):
    return a.compiled is not None and (a.compiled / path.with_suffix('.olean')).is_file()


for number in a.parts:
    stem = f'MissingPart{number:03}'
    path = base / (stem + '.lean')
    if cached(path):
        continue
    source = (a.overlay / path).read_text()
    if source.startswith(f'import {mod}{stem}At'):
        continue
    digest, start, end, groups = PROFILES[number]
    if hashlib.sha256(source.encode()).hexdigest() != digest:
        p.error(f'unexpected original {path}')
    lines = source.splitlines(keepends=True)
    imports = []
    for lo, hi, deps in groups:
        part = base / f'{stem}At{lo:04}.lean'
        imports.append(f'import {mod}{part.stem}\n')
        if not cached(part):
            extra = [f'import {mod}{stem}At{dep:04}\n' for dep in deps]
            (a.overlay / part).write_text(''.join(lines[:1] + extra + lines[1:start - 1]
                                                 + lines[lo - 1:hi - 1] + lines[end - 1:]))
    (a.overlay / path).write_text(''.join(imports))

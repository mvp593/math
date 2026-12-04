#!/usr/bin/env python3
"""Expose the independent Reflection proof branches without changing proofs."""
import argparse
import re
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path)
a = p.parse_args()
root = Path('ArtinPrimitiveRoots/A2/Reflection')
mod = 'ArtinPrimitiveRoots.A2.Reflection.'

# The forward-factor estimates (068–078) are not inputs to the dyadic
# reflection moment (097). The latter uses the original and retained
# majorants, their pairing estimates, and the finite row decomposition.
# Retain the full Missing re-export for other clients of the archive.
parents = {
    47: (33,),
    48: (39, 47),
    51: (46, 50),
    52: (31,),
    53: (40,),
    54: (51, 53),
    55: (52, 54),
    68: (31,),
    69: (42,),
    71: (33,),
    72: (37, 69, 71),
    73: (70, 72),
    74: (68, 73),
    79: (46, 50),
    80: (66, 79),
    82: (35,),
    83: (31,),
    84: (32,),
    85: (79, 82, 83),
    86: (67, 80),
    87: (85, 86),
    88: (86,),
    89: (87, 88),
    91: (31,),
    92: (35,),
    93: (31,),
    95: (66, 94),
    96: (81, 90, 91, 95),
}


arithmetic = {
    48: ('MissingArithmetic040At0157',),
    53: ('MissingArithmetic043At0024', 'MissingArithmetic043At0136'),
    74: ('MissingArithmetic043At0092',),
}


def import_part(n):
    return f'import {mod}MissingPart{n:03d}\n'


for n, deps in parents.items():
    path = root / f'MissingPart{n:03d}.lean'
    if a.compiled is not None and (a.compiled / path.with_suffix('.olean')).is_file():
        continue
    dest = a.overlay / path
    text = dest.read_text()
    if n in (79, 85) and any(f'import {mod}{stem}\n' in text
                             for stem in ('MissingOriginalMajorant', 'MissingActiveSlice')):
        continue
    replacement = ''.join(import_part(d) for d in deps)
    if replacement not in text:
        old = import_part(n - 1)
        if text.count(old) != 1:
            p.error(f'unexpected import in {path}')
        text = text.replace(old, replacement, 1)
    for helper in arithmetic.get(n, ()):
        line = f'import {mod}{helper}\n'
        if line not in text:
            text = line + text
    dest.write_text(text)

wrapper = root / 'Missing.lean'
if a.compiled is None or not (a.compiled / wrapper.with_suffix('.olean')).is_file():
    dest = a.overlay / wrapper
    text = dest.read_text()
    imports = ''.join(import_part(n - 1) for n in parents if n - 1 not in parents[n])
    for line in imports.splitlines(keepends=True):
        if not re.search(r'^' + re.escape(line), text, re.M):
            text += line
    dest.write_text(text)

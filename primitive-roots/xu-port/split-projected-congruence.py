#!/usr/bin/env python3
"""Extract the finite-place lift from the pinned projected congruence proof."""
import argparse
import hashlib
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('xu', type=Path)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path)
a = p.parse_args()
path = Path('ArtinPrimitiveRoots/Theta/Proofs/TH-GOOD-SUBGROUP/ProjectedCongruence.lean')
source = (a.xu / path).read_bytes()
if hashlib.sha256(source).hexdigest() != '32a7295fa2c7e5e53ba0e84183342dd7a3507082e9bfc9c029712f1ea60d1a9a':
    p.error(f'unexpected original {path}')
lines = source.decode().splitlines(keepends=True)


def fragment(start, stop):
    return ''.join(lines[start - 1:stop - 1])


def emit(rel, text):
    if a.compiled is None or not (a.compiled / rel.with_suffix('.olean')).is_file():
        out = a.overlay / rel
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text)


local = path.with_stem('ProjectedCongruenceLocal')
header = fragment(1, 15)
claim = fragment(42, 48).replace('  have hsmall', 'theorem projected_congruence_local (P : CoverPackage D S H A)')
proof = ''.join(line[2:] if line.startswith('  ') else line for line in lines[47:113])
emit(local, header + 'set_option maxHeartbeats 400000 in\n' + claim + '  classical\n' + proof
     + '\nend ArtinPrimitiveRoots.A1.Theta\n')
mod = '.'.join(local.with_suffix('').parts[:-2]) + '.«TH-GOOD-SUBGROUP».ProjectedCongruenceLocal'
emit(path, f'import {mod}\n' + fragment(2, 42) + fragment(114, 229).replace(':= hsmall v', ':= projected_congruence_local P v'))

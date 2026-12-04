#!/usr/bin/env python3
"""Separate quadratic-symbol definitions from the narrow large-sieve proof."""
import argparse
import hashlib
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('xu', type=Path)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path)
a = p.parse_args()
path = Path('ArtinPrimitiveRoots/A2/QuadraticSieve.lean')
source = (a.xu / path).read_bytes()
if hashlib.sha256(source).hexdigest() != 'ea6e75439333d059f25f1ba53376d8f664be45796a22696f4eeb99f582479b58':
    p.error(f'unexpected original {path}')
if a.compiled is not None and (a.compiled / path.with_suffix('.olean')).is_file():
    raise SystemExit(0)
lines = source.decode().splitlines(keepends=True)
basic = path.with_stem('QuadraticSieveBasics')
out = a.overlay / basic
out.parent.mkdir(parents=True, exist_ok=True)
if a.compiled is None or not (a.compiled / basic.with_suffix('.olean')).is_file():
    out.write_text(lines[0] + '\n' + ''.join(lines[37:41] + lines[42:74]) + lines[-1])
narrow = path.with_stem('QuadraticSieveNarrow')
if a.compiled is None or not (a.compiled / narrow.with_suffix('.olean')).is_file():
    (a.overlay / narrow).write_text('import ArtinPrimitiveRoots.A2.QuadraticSieveBasics\n'
                                   + ''.join(lines[1:49] + lines[74:93]) + lines[-1])
(a.overlay / path).write_text('import ArtinPrimitiveRoots.A2.QuadraticSieveNarrow\n'
                             + ''.join(lines[37:49] + lines[93:]))
# Also migrate a previously split Nodes file, if not checked yet.
nodes = path.parent / 'Reflection/NodesNarrowSieve.lean'
if (a.overlay / nodes).is_file() and (a.compiled is None or
        not (a.compiled / nodes.with_suffix('.olean')).is_file()):
    out = a.overlay / nodes
    out.write_text(out.read_text().replace('import ArtinPrimitiveRoots.A2.QuadraticSieve\n',
                                           'import ArtinPrimitiveRoots.A2.QuadraticSieveNarrow\n'))

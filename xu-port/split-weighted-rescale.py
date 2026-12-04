#!/usr/bin/env python3
"""Split the pinned Xu weighted Poisson calculation into bounded Lean builds."""
import argparse
import hashlib
from pathlib import Path
import re

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('xu', type=Path)
p.add_argument('overlay', type=Path)
a = p.parse_args()
path = Path('ArtinPrimitiveRoots/Proofs/hkfe_poisson_p/WeightedRescale.lean')
src = (a.xu / path).read_bytes()
if hashlib.sha256(src).hexdigest() != '28206ea8920fb1b8995ad240dad4bbfc5ebe75f1c26cd79c12521cd21e4771f6':
    p.error('unexpected WeightedRescale source')
text = src.decode()
lines = text.splitlines(keepends=True)
# One-based starts of complete commands; keep command-local heartbeat options.
starts = [18, 235, 416, 581, 749, 927, 1100, 1245, 1437, 1685,
          1854, 2009, 2205, 2323, 2673, 2730, len(lines) + 1]
assert all(lines[i - 2].strip() == '' for i in starts[1:-1])
private = re.compile(r'^private ((?:noncomputable )?(?:def|theorem) )(\w+)', re.M)
names = set(private.findall(text))
tokens = re.compile(r"(?<![\w.'])(?:" + '|'.join(sorted(name for _, name in names)) + r")(?![\w'])")
dst = a.overlay / path
dst.parent.mkdir(parents=True, exist_ok=True)
previous = None
for i, (lo, hi) in enumerate(zip(starts, starts[1:]), 1):
    last = hi == starts[-1]
    part = 'WeightedRescale' if last else f'WeightedRescalePart{i:02d}'
    header = ''.join(lines[0 if previous is None else 4:17])
    if previous is not None:
        header = f'import ArtinPrimitiveRoots.Proofs.hkfe_poisson_p.{previous}\n\n' + header
    body = private.sub(r'\1\2', ''.join(lines[lo - 1:hi - 1]))
    body = tokens.sub(lambda m: 'weightedRescaleAux_' + m[0], body)
    tail = '' if last else '\nend ArtinPrimitiveRoots.Hecke\n\nend\n'
    dst.with_stem(part).write_text(header + body + tail)
    previous = part

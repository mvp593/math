#!/usr/bin/env python3
"""Expose the pinned Rellich H¹ estimate's coordinate lemmas as reusable artifacts."""
import argparse
import hashlib
from pathlib import Path
import re

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('xu', type=Path)
p.add_argument('overlay', type=Path)
a = p.parse_args()
rel = Path('ArtinPrimitiveRoots/Spec/Proofs/SPEC_RELLICH/localized_chart_H1_bound.lean')
source = (a.xu / rel).read_bytes()
if hashlib.sha256(source).hexdigest() != 'dd74c01fd3fb39c43f6a7a00a0608444a6164253c26708370e1449c863380036':
    p.error('unexpected Rellich bound source')
lines = source.decode().splitlines(keepends=True)
dst = a.overlay / rel
dst.parent.mkdir(parents=True, exist_ok=True)
private = re.compile(r'^private ((?:noncomputable )?(?:def|theorem) )(\w+)', re.M)
names = {m[2] for m in private.finditer(source.decode())}
tokens = re.compile(r"(?<![\w.'])((?:" + '|'.join(map(re.escape, sorted(names))) + r"))(?![\w'])")
cuts = [12, 144, 235, 296, 434, 478, 589, 669, len(lines)]
mod = 'ArtinPrimitiveRoots.Spec.Proofs.SPEC_RELLICH.'
for i, (lo, hi) in enumerate(zip(cuts, cuts[1:]), 1):
    head = ''.join(lines[:12]) if i == 1 else f'import {mod}H1BoundPart{i-1}\n\n' + ''.join(lines[4:12])
    body = private.sub(r'\1\2', ''.join(lines[lo:hi]))
    body = tokens.sub(lambda m: 'rellichH1Aux_' + m[1], body)
    if hi == len(lines):
        dst.write_text(head + body)
    else:
        dst.with_stem(f'H1BoundPart{i}').write_text(head + body + '\nend ArtinPrimitiveRoots.A1.Spec\n')

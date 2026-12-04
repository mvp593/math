#!/usr/bin/env python3
"""Split the pinned Spec.Energy file at checked command boundaries."""
import argparse
import hashlib
from pathlib import Path
import re

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('xu', type=Path)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path)
a = p.parse_args()
base = Path('ArtinPrimitiveRoots/Spec/Energy.lean')
src = (a.xu / base).read_bytes()
if hashlib.sha256(src).hexdigest() != 'c6f7df95a64cb89d30cece249be297d409a0b0571f8d03265aaa1658c337fb30':
    p.error('unexpected Spec.Energy source')
lines = src.decode().splitlines(keepends=True)
cuts = [24, 144, 275, 333, 585, 775, 904, 1034, 1168, 1294, 1410,
        1573, 1692, 1895, 2023, 2143, 2166, 2291, 2417, 2554, 2724,
        2860, 2989, 3166, 3210, 3474, 3497, 3763, 3906, 4101, len(lines)]
private = re.compile(r'^private ((?:noncomputable )?(?:def|theorem|lemma|instance|abbrev|structure) )(\w+)', re.M)
names = {m[2] for m in private.finditer(src.decode())}
tokens = re.compile(r"(?<![\w.'])((?:" + '|'.join(map(re.escape, sorted(names))) + r"))(?![\w'])")
mod = 'ArtinPrimitiveRoots.Spec.'
dst = a.overlay / base
dst.parent.mkdir(parents=True, exist_ok=True)
previous = None
cut_info = {}
for n, (lo, hi) in enumerate(zip(cuts, cuts[1:]), 1):
    part = 'Energy' if hi == cuts[-1] else f'EnergyPart{n:02d}'
    header = ''.join(lines[:24]) if previous is None else f'import {mod}{previous}\n\n' + ''.join(lines[10:24])
    body = private.sub(r'\1\2', ''.join(lines[lo:hi]))
    body = tokens.sub(lambda m: 'energyAux_' + m[1], body)
    if part == 'EnergyPart02':
        for suffix, marker in [('Action', 'theorem energyAux_t1_l2Lift_properties'),
                               ('Lift', 'open scoped Pointwise in')]:
            prefix, body = body.split(marker, 1)
            intermediate = part + suffix
            dst.with_stem(intermediate).write_text(header + prefix + '\nend ArtinPrimitiveRoots.A1.Spec\n')
            header = f'import {mod}{intermediate}\n\n' + ''.join(lines[10:24])
            body = marker + body
    for m in re.finditer(r'^theorem (T[1-7]_\w+) ', body, re.M):
        cut_info[m[1]] = part
    end = '' if part == 'Energy' else '\nend ArtinPrimitiveRoots.A1.Spec\n'
    dst.with_stem(part).write_text(header + body + end)
    previous = part

# E3 uses T1 and T2, not the later stages.
e3 = Path('ArtinPrimitiveRoots/Spec/Proofs/SPEC_SMOOTH_SEED/E3.lean')
if a.compiled is None or not (a.compiled / e3.with_suffix('.olean')).is_file():
    overlay = a.overlay / e3
    text = (overlay if overlay.is_file() else a.xu / e3).read_text()
    if not text.startswith(f'import {mod}Proofs.SPEC_SMOOTH_SEED.E3Part'):
        if set(re.findall(r'\bT[1-7]_\w+\b', text)) != {'T1_l2', 'T2_tests'}:
            p.error('unexpected Energy uses in smoothing E3')
        overlay.parent.mkdir(parents=True, exist_ok=True)
        overlay.write_text(text.replace(f'import {mod}Energy\n', f'import {mod}{cut_info["T2_tests"]}\n', 1))

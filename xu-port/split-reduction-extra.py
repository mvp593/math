#!/usr/bin/env python3
"""Split the pinned Xu Spec.ReductionExtra into bounded source modules.

Use the overlay as a source root before Xu's root. Proof terms and public
statements are unchanged; local helper names get a unique prefix so subsequent
modules can refer to them. No artifacts are built or modified by this script.
"""
import argparse
from pathlib import Path
import re

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('xu', type=Path)
p.add_argument('overlay', type=Path)
a = p.parse_args()
base = Path('ArtinPrimitiveRoots/Spec/ReductionExtra.lean')
lines = (a.xu / base).read_text().splitlines(keepends=True)
if len(lines) != 2441 or lines[-1].strip() != 'end ArtinPrimitiveRoots.A1.Spec':
    p.error('expected the pinned 2441-line Xu source')
if not lines[15].startswith('set_option') or not lines[24].startswith('variable {F'):
    p.error('unexpected command header')
private = re.compile(r'^private ((?:def|theorem|lemma|instance|abbrev|structure) )([\w\']+)', re.M)
text = ''.join(lines[27:-1])
names = {m[2] for m in private.finditer(text)}
if not names or len(names) != len(list(private.finditer(text))):
    p.error('private declarations must have distinct identifiers')
tokens = re.compile(r"(?<![\w.'])((?:" + '|'.join(map(re.escape, sorted(names))) + r"))(?![\w'])")

def expose(text):
    unprivate = private.sub(r'\1\2', text)
    return tokens.sub(lambda m: 'reductionExtraAux_' + m[1], unprivate)

parts = [27, 317, 627, 909, 1174, 1448, 1750, 2098, 2315, len(lines) - 1]
dst = a.overlay / base
dst.parent.mkdir(parents=True, exist_ok=True)
prev = None
for i, (lo, hi) in enumerate(zip(parts, parts[1:]), 1):
    stem = f'ReductionExtraPart{i}'
    header = (''.join(lines[:27]) if prev is None else
              f'import ArtinPrimitiveRoots.Spec.{prev}\n\n' + ''.join(lines[15:26]))
    dst.with_stem(stem).write_text(header + expose(''.join(lines[lo:hi])) + '\nend ArtinPrimitiveRoots.A1.Spec\n')
    prev = stem
dst.write_text(f'import ArtinPrimitiveRoots.Spec.{prev}\n')

#!/usr/bin/env python3
"""Split the pinned Xu TorusInd source for bounded per-module checking."""
import argparse
import hashlib
from pathlib import Path
import re

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('xu', type=Path)
p.add_argument('overlay', type=Path)
a = p.parse_args()
base = Path('ArtinPrimitiveRoots/Theta/TorusInd.lean')
text = (a.xu / base).read_bytes()
if hashlib.sha256(text).hexdigest() != '7d4e82091ddb76518c607f1b3047e9e020938e9b235f4a448adf5cc7d7714518':
    p.error('unexpected Xu TorusInd source')
lines = text.decode().replace('import ArtinPrimitiveRoots.Theta.Cover\n',
                             'import ArtinPrimitiveRoots.Theta.CoverLocalPart\n').splitlines(keepends=True)
private = re.compile(r'^private ((?:noncomputable )?(?:def|theorem|lemma|instance|abbrev|structure) )([\w\']+)', re.M)
names = {m[2] for m in private.finditer(''.join(lines))}
tokens = re.compile(r"(?<![\w.'])((?:" + '|'.join(map(re.escape, sorted(names))) + r"))(?![\w'])")
# Cut only before a private declaration whose preceding line is blank, so
# attributes, doc comments and command-local set_option modifiers stay put.
cuts = [0, 72, 132, 175]
for i, line in enumerate(lines[176:5859], 176):
    if i - cuts[-1] >= 230 and private.match(line) and not lines[i-1].strip():
        cuts.append(i)
cuts.extend([5860, len(lines)])
dst = a.overlay / base
dst.parent.mkdir(parents=True, exist_ok=True)
for i, (lo, hi) in enumerate(zip(cuts, cuts[1:]), 1):
    header = ('' if lo == 0 else f'import ArtinPrimitiveRoots.Theta.TorusIndPart{i-1}\n\n' +
              ''.join(lines[6:24 if lo < 5860 else 18]) + '\n')
    out = dst if hi == len(lines) else dst.with_stem(f'TorusIndPart{i}')
    body = private.sub(r'\1\2', ''.join(lines[lo:hi]))
    body = tokens.sub(lambda m: 'torusIndAux_' + m[1], body)
    end = ('' if hi == len(lines) else
           ('\nend Torus\n' if hi < 5860 else '') + '\nend ArtinPrimitiveRoots.A1.Theta\n')
    out.write_text(header + body + end)

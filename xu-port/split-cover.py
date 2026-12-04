#!/usr/bin/env python3
"""Separate the local and adelic portions of the pinned Xu Theta/Cover.

Use the generated overlay before the Xu source root. Consumers of the local
cover or restricted-product interface need not wait for the global producer.
The already checked local-prefix snapshot can emit CoverLocalPart unchanged.
"""
import argparse
import hashlib
import re
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('xu', type=Path)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path, help='do not rewrite imports of modules already compiled here')
a = p.parse_args()
base = Path('ArtinPrimitiveRoots/Theta/Cover.lean')
text = (a.xu / base).read_bytes()
if hashlib.sha256(text).hexdigest() != '329d7e73f32b14541af46e9a5ecbb9b8cfdd6a07b1d7a682fd24ded32cf84471':
    p.error('expected the pinned Xu Theta/Cover.lean')
lines = text.decode().splitlines(keepends=True)
dst = a.overlay / base
dst.parent.mkdir(parents=True, exist_ok=True)
dst.with_stem('CoverLocalPart').write_text(''.join(lines[:4514]) + '\nend ArtinPrimitiveRoots.A1.Theta\n')
local = 'ArtinPrimitiveRoots.Theta.CoverLocalPart'
topology = 'ArtinPrimitiveRoots.Theta.CoverTopology'
cover = 'ArtinPrimitiveRoots.Theta.Cover'
head = ''.join(lines[28:41])
params = ''.join(lines[4512:4514])
body = ''.join(lines[4514:])
first, rest = body.split('/-- The effective exterior coefficient', 1)
dst.with_stem('CoverTopology').write_text(
    f'import {local}\n\n' + head + '\n' + params + first + '\nend ArtinPrimitiveRoots.A1.Theta\n')
# The emitted local artifact can retain old private identifiers from its snapshot.
# Use fresh identifiers for these two inter-module copies.
helper = ''.join(lines[161:169]).replace(
    'private theorem muThree_one :', 'private theorem muThree_one (D : FieldData F) :').replace(
    'private theorem muThree_mul (ζ', 'private theorem muThree_mul (D : FieldData F) (ζ')
rest = '/-- The effective exterior coefficient' + rest
rest = re.sub(r'(?<![\w.])muThree_(one|mul)\b', r'muThree_cover_\1', helper + '\n' + params + '\n' + rest)
# The producer uses only the local package and a chain of private construction
# steps. Publish bounded source modules, keeping the public theorem verbatim.
adelic = (head + '\n' + rest).splitlines(keepends=True)
marker = ['/-- Rational section tuples lie', '/-- Single local insertions',
          '/-- Valuation balls of positive radius', '/-- The S-generators as native',
          '/-- Quotient torus and exact lift', '/-- Exterior generator tuples',
          '/-- Finite exterior factorizations', '/-- **P-COVER main theorem.**']
cuts = [14, *(next(i for i, line in enumerate(adelic) if line.startswith(m)) for m in marker),
        len(adelic) - 1]
private = re.compile(r'^private ((?:def|theorem|lemma|instance|abbrev|structure) )([\w\']+)', re.M)
names = {m[2] for m in private.finditer(rest)}
tokens = re.compile(r"(?<![\w.'])((?:" + '|'.join(map(re.escape, sorted(names))) + r"))(?![\w'])")
prev = topology
for i, (lo, hi) in enumerate(zip(cuts, cuts[1:]), 1):
    stem = f'CoverAdelicPart{i}' if hi != cuts[-1] else 'Cover'
    code = ''.join(adelic[lo:hi])
    code = tokens.sub(lambda m: 'adelicCoverAux_' + m[1], private.sub(r'\1\2', code))
    header = f'import {prev}\n\n' + head + '\n' + ('' if i == 1 else params + '\n')
    end = '\nend ArtinPrimitiveRoots.A1.Theta\n'
    if i == 7:
        # Check the restricted-product projection outside the dependent context
        # of all five exterior packages.
        structure, product = code.split('theorem adelicCoverAux_exists_coverExteriorBase', 1)
        pre, proj = product.split('  have hproj : ', 1)
        proj, post = proj.split('  obtain ⟨p, pF, pC⟩ := hproj\n', 1)
        sig, proof = proj.split(' := by\n', 1)
        sig = sig.replace('adelicCoverAux_CoverRP C', 'adelicCoverAux_CoverRP B.family')
        proof = '\n'.join(line[2:] if line.startswith('  ') else line for line in proof.split('\n'))
        aux = 'adelicCoverAux_exteriorProjection'
        dst.with_stem('CoverExteriorProjection').write_text(header + structure + f'''/-- Projection to the finite places outside S. -/
theorem {aux} (B : adelicCoverAux_CoverQuotientBase D S H) :
    ''' + sig + ' := by\n  classical\n  let C := B.family\n' + proof + end)
        header = header.replace(f'import {prev}', 'import ArtinPrimitiveRoots.Theta.CoverExteriorProjection', 1)
        code = ('theorem adelicCoverAux_exists_coverExteriorBase' + pre +
                f'  obtain ⟨p, pF, pC⟩ := {aux} B\n' + post)
    dst.with_stem(stem).write_text(header + code + end)
    prev = f'ArtinPrimitiveRoots.Theta.{stem}'

# Most consumers need only the local package. When a consumer mentions one
# of the relocated topology declarations, give it that dependency directly.
cover_import = re.compile(r'^import ' + re.escape(cover) + r'[ \t]*$', re.M)
topology_ref = re.compile(r'\b(?:LocalComponent|localComponentTopology|referenceSubset|CanonicalRP|'
                          r'HasRestrictedProductTopology|coverPackage_components_equiv)\b')
for path in (a.xu / 'ArtinPrimitiveRoots').rglob('*.lean'):
    rel = path.relative_to(a.xu)
    if rel == base or (a.compiled and (a.compiled / rel.with_suffix('.olean')).is_file()):
        continue
    overlay_path = a.overlay / rel
    txt = (overlay_path if overlay_path.is_file() else path).read_text()
    needed = (cover if re.search(r'\bexists_coverPackage\b', txt) else
              topology if topology_ref.search(txt) else None)
    if cover_import.search(txt):
        modified = cover_import.sub(f'import {needed or local}', txt)
    elif needed and not re.search(r'^import ' + re.escape(needed) + r'[ \t]*$', txt, re.M):
        modified, n = re.subn(r'(?m)^(import .+)$', rf'\1\nimport {needed}', txt, count=1)
        if n != 1:
            p.error(f'no import header in {rel}')
    else:
        continue
    if txt != modified:
        overlay_path.parent.mkdir(parents=True, exist_ok=True)
        overlay_path.write_text(modified)

#!/usr/bin/env python3
"""Use the checked generalized count for the exact archived splitting theorem."""
import argparse
import hashlib
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('xu', type=Path)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path)
a = p.parse_args()
path = Path('ArtinPrimitiveRoots/Splitting.lean')
if a.compiled is not None and (a.compiled / path.with_suffix('.olean')).is_file():
    raise SystemExit(0)
original = (a.xu / path).read_bytes()
if hashlib.sha256(original).hexdigest() != 'f7dd6c4f10595cc62fddc6b4fddd8dcd0f8c6c4c96ae00d032285b0440b2cef3':
    p.error('unexpected Splitting.lean; apply splitting-le-x.patch first')
lines = original.decode().splitlines(keepends=True)
body = '''  rw [show (1 / 1000000 : ℝ) = HeckeBoundary.δ₀ by norm_num [HeckeBoundary.δ₀]]
  exact prop_splitting_le_x_of_field_bounds a ha HeckeBoundary.δ₀
    (by norm_num [HeckeBoundary.δ₀]) (by norm_num [HeckeBoundary.δ₀])
    (Splitting.spl_field_bounds_of_hecke_zero_free HeckeBoundary.hecke_zero_free a ha)
'''
imports = ('import ArtinPrimitiveRoots.Splitting.FieldBoundsOfHecke\n'
           'import ArtinPrimitiveRoots.Splitting.ElementaryCountFromFieldBounds\n'
           'import ArtinPrimitiveRoots.Hecke.Boundary\n')
out = a.overlay / path
out.parent.mkdir(parents=True, exist_ok=True)
out.write_text(lines[0] + imports + ''.join(lines[2:27]) + body + ''.join(lines[100:]))

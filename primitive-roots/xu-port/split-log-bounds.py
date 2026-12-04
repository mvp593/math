#!/usr/bin/env python3
"""Isolate the radial derivative identity and real bound in Xu's LogBounds."""
import argparse
import hashlib
from pathlib import Path
import textwrap

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('xu', type=Path)
p.add_argument('overlay', type=Path)
a = p.parse_args()
path = Path('ArtinPrimitiveRoots/Theta/Proofs/TH-C-SHEET/LogBounds.lean')
src = (a.xu / path).read_bytes()
if hashlib.sha256(src).hexdigest() != '369811d70b4ed83e6e2bef74a104db1053cf32f913db16f928400621d09a3302':
    p.error('unexpected LogBounds source')
lines = src.decode().splitlines(keepends=True)

def section(first, last):
    return ''.join(lines[first - 1:last])

header = section(1, 10)
ending = '\n' + lines[-1]
curve = textwrap.dedent(section(25, 59)).replace('have hcurve (y', 'theorem th_c_sheet_radial_curve (m : ℤ) (c : ℂ) (y', 1)
curve = curve.replace('κ', '(4 * Real.pi)').replace('dsimp only [(4 * Real.pi), b]', 'dsimp only [b]')
norm = textwrap.dedent(section(60, 72)).replace('have hnorm (y', 'theorem th_c_sheet_radial_norm (m : ℤ) (c : ℂ) (j : ℕ) (y', 1)
norm = norm.replace('mul_pos hκ', 'mul_pos (by positivity)').replace('κ', '(4 * Real.pi)')
norm = norm.replace('hcurve y hy', 'th_c_sheet_radial_curve m c y hy')
exp = textwrap.dedent(section(76, 105)).replace('have hexp (r', 'theorem th_c_sheet_exp_bound (A : ℝ) (n : ℕ) (hn : 2 * A + 2 < n) (r', 1)
exp = exp.replace(' ≤ D := by', ' ≤ (n.factorial : ℝ) / Real.pi ^ n := by', 1)
dst = a.overlay / path
dst.parent.mkdir(parents=True, exist_ok=True)
dst.with_stem('LogBoundsRadial').write_text(header + curve + '\n' + norm + ending)
dst.with_stem('LogBoundsExp').write_text(header + exp + ending)
imports = ''.join(f'import ArtinPrimitiveRoots.Theta.Proofs.«TH-C-SHEET».LogBounds{s}\n' for s in ('Radial', 'Exp'))
tail = section(106, len(lines)).replace('hnorm y hy', 'th_c_sheet_radial_norm m c j y hy')
tail = tail.replace('hexp r hr1\'', 'th_c_sheet_exp_bound A n hn r hr1\'')
dst.write_text(imports + section(3, 24) + section(73, 75) + tail)

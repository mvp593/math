#!/usr/bin/env python3
"""Separate Xu's algebraic, smooth, and field-to-counting arguments.

Run after splitting-le-x.patch on the pinned Xu source. This produces an
import-first overlay. The factored adapters can be checked without first
importing the fixed-width Hecke zero-free theorem.
"""
import argparse
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('xu', type=Path)
p.add_argument('overlay', type=Path)
a = p.parse_args()
base = Path('ArtinPrimitiveRoots/Splitting')
src = a.xu / base
dst = a.overlay / base
dst.mkdir(parents=True, exist_ok=True)


def replace(text, old, new):
    if text.count(old) != 1:
        p.error(f'expected one match for {old!r}')
    return text.replace(old, new)


for file, imp in [('Algebraic', 'Hecke.Boundary'), ('Analytic', 'Splitting.FieldBounds')]:
    original = (src / f'{file}.lean').read_text()
    needed = ('import ArtinPrimitiveRoots.Splitting.Proofs.S7_EULER.dedekindZetaSharp_analyticAt\n'
              if file == 'Analytic' else '')
    (dst / f'{file}.lean').write_text(replace(original, f'import ArtinPrimitiveRoots.{imp}\n', needed))

width = 'ArtinPrimitiveRoots.HeckeBoundary.δ₀'
field = (src / 'FieldBounds.lean').read_text().split('theorem spl_field_bounds (a : ℤ) (ha : 1 < |a|) :\n', 1)[1]
field = field.split(' := by\n', 1)[0].replace(width, 'δ')
original = (src / 'Counting.lean').read_text()
if '(q : ℝ) ≤ x →' not in original:
    p.error('apply splitting-le-x.patch before generating this overlay')
start = 'theorem sp_count_from_theta (a : ℤ) (ha : 1 < |a|) :\n'
statement = original.split(start, 1)[1].split(' := by\n', 1)[0]
core = replace(original, 'import ArtinPrimitiveRoots.Splitting.Analytic\n',
               'import ArtinPrimitiveRoots.Splitting.Analytic\nimport ArtinPrimitiveRoots.Splitting.Algebraic\n')
core = replace(core, '/-- **`sp:count-from-theta`**',
               '/-- Full field-theoretic input to Xu\'s counting argument. -/\n'
               f'def FieldBoundsForCounting (a : ℤ) (δ : ℝ) : Prop :=\n{field}\n\n'
               '/-- **`sp:count-from-theta`**')
core = replace(core, start,
               'theorem sp_count_from_field_bounds (a : ℤ) (δ : ℝ) (hδ : 0 < δ)\n'
               '    (hδ\' : δ < 1 / 2) (hfield : FieldBoundsForCounting a δ) :\n')
core = replace(core, f'  have hδ : 0 < {width} := by\n    norm_num [{width}]\n'
                     f'  have hδ\' : {width} < 1 / 2 := by\n    norm_num [{width}]\n', '')
core = replace(core, ' := spl_field_bounds a ha\n', ' := hfield\n').replace(width, 'δ')
(dst / 'CountFromFieldBounds.lean').write_text(core + '\n#print axioms ArtinPrimitiveRoots.Splitting.sp_count_from_field_bounds\n')
(dst / 'Counting.lean').write_text(
    'import ArtinPrimitiveRoots.Splitting.CountFromFieldBounds\n'
    'import ArtinPrimitiveRoots.Splitting.FieldBounds\n\n'
    'namespace ArtinPrimitiveRoots.Splitting\n\n'
    f'{start}{statement} := by\n'
    f'  exact sp_count_from_field_bounds a {width}\n'
    f'    (by norm_num [{width}]) (by norm_num [{width}])\n'
    '    (spl_field_bounds a ha)\n\n'
    'end ArtinPrimitiveRoots.Splitting\n')

# Isolate the algebraic field bounds from the analytic zero-free input.
field_source = (src / 'FieldBounds.lean').read_text()
field_head = field_source.split('/-- **`spl:field-bounds`**', 1)[0]
field_head = replace(field_head, 'import ArtinPrimitiveRoots.Splitting.ZeroFree',
                     'import ArtinPrimitiveRoots.Splitting.CountFromFieldBounds')
field_body = field_source.split('  obtain ⟨C, hC, hdiscAll⟩', 1)[1].split('  letI : NeZero (12 * q)', 1)[0]
(dst / 'FieldBoundsFromZeroFree.lean').write_text(
    field_head +
    '/-- Assemble the field bounds from the uniform Kummer zero-free region. -/\n'
    'theorem field_bounds_of_kummer_zero_free (a : ℤ) (ha : 1 < |a|) (δ : ℝ)\n'
    '    (hzero : ∀ (q : ℕ) [NeZero q], q.Prime → 5 ≤ q →\n'
    '      ∀ s : ℂ, 1 - δ < s.re → s ≠ 1 →\n'
    '        meromorphicOrderAt (dedekindZetaSharp (kummerField a q)) s ≤ 0) :\n'
    '    FieldBoundsForCounting a δ := by\n'
    '  obtain ⟨C, hC, hdiscAll⟩' + field_body +
    '  exact hzero q hq (hqₐ.trans hqa)\n\n'
    'end ArtinPrimitiveRoots.Splitting\n\nend\n')

# Check the complete algebraic-prime to congruence-prime count transfer independently.
prime = (a.xu / base.with_suffix('.lean')).read_text()
prime = prime.split('/-- The original narrower interface,', 1)[0]
prime = replace(prime, 'import ArtinPrimitiveRoots.Splitting.Counting',
                'import ArtinPrimitiveRoots.Splitting.CountFromFieldBounds')
prime = replace(prime, 'theorem prop_splitting_le_x (a : ℤ) (ha : 1 < |a|) :',
                'theorem prop_splitting_le_x_of_field_bounds (a : ℤ) (ha : 1 < |a|)\n'
                '    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_small : δ < 1 / 2)\n'
                '    (hfield : Splitting.FieldBoundsForCounting a δ) :')
prime = replace(prime, 'ArtinPrimitiveRoots.Splitting.sp_count_from_theta a ha',
                'ArtinPrimitiveRoots.Splitting.sp_count_from_field_bounds a δ hδ_pos hδ_small hfield')
prime = prime.split('  have hδ : (1 - ', 1)[0]
prime = prime.replace(' with `|a| > 1` and put\n`δ₀ = 10⁻⁶`. ', ' with `|a| > 1`. ')
prime = prime.replace('x^{1-δ₀}', 'x^{1-δ}').replace('(1 / 1000000 : ℝ)', 'δ').replace(width, 'δ')
(dst / 'ElementaryCountFromFieldBounds.lean').write_text(
    prime + '  simpa [P] using hP\n\nend ArtinPrimitiveRoots\n')

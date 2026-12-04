#!/usr/bin/env python3
"""Split the archived local Euler table proof by the two local exponents."""
import argparse
import hashlib
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path)
a = p.parse_args()
base = Path('ArtinPrimitiveRoots/A2/Poisson')
mod = 'ArtinPrimitiveRoots.A2.Poisson.'
path = base / 'MissingPart025.lean'


def cached(file):
    return a.compiled is not None and (a.compiled / file.with_suffix('.olean')).is_file()


if cached(path):
    raise SystemExit(0)
out = a.overlay / path
source = out.read_text()
if source.startswith(f'import {mod}MissingLocalC'):
    raise SystemExit(0)
if hashlib.sha256(source.encode()).hexdigest() != '2fd0f7fca8b1001a2c91e87db7100de1ef1a766f550adb7cea5465081c87fa7d':
    p.error(f'unexpected original {path}')
lines = source.splitlines(keepends=True)


def span(first, last, indent=0):
    block = lines[first - 1:last - 1]
    assert all(not line.strip() or line.startswith(' ' * indent) for line in block)
    return ''.join(line[indent:] if line.strip() else line for line in block)


imports = []


def case(stem, signature, proof):
    name = f'MissingLocalC{stem}'
    imports.append(f'import {mod}{name}\n')
    file = base / f'{name}.lean'
    if not cached(file):
        (a.overlay / file).write_text(span(1, 28) + f'theorem poissonLocalC{stem} {signature} := by\n'
                                      + proof + '\n' + span(2068, 2071))


case('Zero', ': ∀ v (hv : v ∉ S.Sf) (J : ℕ),\n'
     + span(29, 30) + span(30, 31).rstrip().removesuffix(' ∧'),
     span(39, 137) + '  refine ⟨hcase00, ?_⟩\n  intro k hk\n' + span(141, 311, 4))

positive = '(v : FinPlace F) (hv : v ∉ S.Sf) (J t : ℕ) (ht : 0 < t) :\n'
context = span(40, 68) + span(86, 137) + span(312, 355, 4)
case('PositiveZero', positive + span(32, 34, 2).rstrip().removesuffix(' ∧'),
     context + span(355, 862, 4) + '  exact h0\n')
case('PositiveOne', positive + span(34, 36, 2).rstrip().removesuffix(' ∧'),
     context + span(862, 1500, 4) + '  exact hC1\n')
case('PositiveHigh', positive + '  ∀ k : ℕ, 2 ≤ k → localC R v hv t k J = 0',
     context + '  intro k hk\n' + span(1502, 1975, 6))

out.write_text(''.join(imports) + span(2, 39) + '''  intro v hv J
  obtain ⟨h00, h0k⟩ := poissonLocalCZero R v hv J
  refine ⟨h00, h0k, ?_⟩
  intro t ht
  have h0 := poissonLocalCPositiveZero R v hv J t ht
  have hC1 := poissonLocalCPositiveOne R v hv J t ht
  refine ⟨h0, hC1, poissonLocalCPositiveHigh R v hv J t ht, ?_, ?_⟩
''' + span(1975, 2068, 4) + span(2068, 2071))

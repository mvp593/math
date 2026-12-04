#!/usr/bin/env python3
"""Split the three proofs of rf_forward_frequencies after the reflection profile."""
import argparse
import hashlib
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path)
a = p.parse_args()
base = Path('ArtinPrimitiveRoots/A2/Reflection')
mod = 'ArtinPrimitiveRoots.A2.Reflection.'
path = base / 'MissingPart007.lean'

def cached(path):
    return a.compiled is not None and (a.compiled / path.with_suffix('.olean')).is_file()

if cached(path):
    raise SystemExit(0)
source = (a.overlay / path).read_text()
if source.startswith(f'import {mod}MissingFrequenciesSupport\n'):
    raise SystemExit(0)
if hashlib.sha256(source.encode()).hexdigest() != 'c2b4ff04cdc229695a991210e523ed2ae26d2cbf0daedb8072c4ef18b270b0f8':
    p.error(f'unexpected original {path}')
lines = source.splitlines(keepends=True)
header = ''.join(lines[1:21])
end = ''.join(lines[690:])

def emit(part, text):
    path = base / (part + '.lean')
    if not cached(path):
        (a.overlay / path).write_text(text)

support = 'MissingFrequenciesSupport'
imports = f'import {mod}{support}\n'
emit(support, ''.join(lines[:75]) + end)
proofs = []
for part, suffix, ty_lo, ty_hi, ending, lo, hi in (
    ('Allowed', 'allowed', 79, 82, ' ∧\n', 90, 463),
    ('Digits', 'digits', 82, 88, ' ∧\n', 463, 579),
    ('Cocycle', 'cocycle', 88, 89, ' := by\n', 579, 690),
):
    part = 'MissingFrequencies' + part
    name = 'reflectionAux_rf_forward_frequencies_' + suffix
    statement = ''.join(lines[ty_lo:ty_hi]).removesuffix(ending)
    body = '  ' + lines[lo].removeprefix('  · ') + ''.join(line[2:] if line.startswith('  ') else line
                                                           for line in lines[lo + 1:hi])
    emit(part, f'import {mod}{support}\n' + header + f'theorem {name} :\n' + statement + ' := by\n' + body + end)
    imports += f'import {mod}{part}\n'
    proofs.append(f'{name} R')
emit(path.stem, imports + header + ''.join(lines[76:89]) + '  exact ⟨' + ', '.join(proofs) + '⟩\n' + end)

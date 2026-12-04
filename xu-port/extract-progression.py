#!/usr/bin/env python3
"""Emit the standalone finite residue-class part of Xu's pinned Reduction.lean."""
import hashlib
import io
from pathlib import Path
import tarfile

archive = Path(__file__).resolve().parent.parent / 'sources/xu-lean.tar.gz'
blob = archive.read_bytes()
assert hashlib.sha256(blob).hexdigest() == 'af755d4ddcebe2bd70df85ff802ef62f1f0c106147f0a3e281d6b3345f1a3861'
with tarfile.open(fileobj=io.BytesIO(blob)) as tar:
    member = next(m for m in tar.getmembers() if m.name.endswith('/ArtinPrimitiveRoots/Reduction.lean'))
    source = tar.extractfile(member).read().decode()


def part(first, after):
    start = source.index(first)
    return source[start:source.index(after, start)]


print('''/-
Adapted from Yao Xu's ArtinPrimitiveRoots/Reduction.lean, Apache-2.0.
Extracted finite arithmetic only; record bounds on the CRT representative.
See LICENSE-XU in the problem directory.
-/
import Mathlib

namespace ArtinPrimitiveRoots
''')
print(part('private def progressionFactors', 'private theorem orderIndex_odd'))
print(part('private structure QuadraticProgression', 'private def targetIntervalPrimes').replace(
    'private structure', 'structure').replace('  u : ℤ\n', '  u : ℤ\n  u_pos : 0 < u\n  u_lt_M : u < M\n'))
print(part('private noncomputable def low_progression', '/-- **Theorem `thm:main`.**').replace(
    '⟨_, hu8, hul⟩', '⟨hult, hu8, hul⟩').replace('⟨-, hu8, hul⟩', '⟨hult, hu8, hul⟩').replace(
    '    u := (u : ℤ)\n', '    u := (u : ℤ)\n    u_pos := by exact_mod_cast (show 0 < u by omega)\n    u_lt_M := by exact_mod_cast hult\n').replace(
    'private noncomputable def quadratic_progression', 'noncomputable def quadratic_progression').replace(
    'private structure QuadraticProgression', 'structure QuadraticProgression'))
print('end ArtinPrimitiveRoots')

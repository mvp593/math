#!/usr/bin/env python3
"""Reuse the checked Poisson prime tables in the Euler local-sector bounds."""
import argparse
import hashlib
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('archive', type=Path)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path)
a = p.parse_args()
path = Path('ArtinPrimitiveRoots/A2/Proofs/A2_EULER/Parts/e_f/LocalSectors.lean')
if a.compiled is not None and (a.compiled / path.with_suffix('.olean')).is_file():
    raise SystemExit(0)
original = (a.archive / path).read_bytes()
if hashlib.sha256(original).hexdigest() != 'c5e95e2a9ec7604440cfeb53ab5e1cba8e4809e94a51566e1e09386f1604b21b':
    p.error('unexpected archived local-sector source')
lines = original.decode().splitlines(keepends=True)


def alias(start, end, theorem):
    statement, _ = ''.join(lines[start - 1:end]).split(' := by', 1)
    return f'{statement} :=\n  ArtinPrimitiveRoots.A2.{theorem}\n\n'


imports = ('import ArtinPrimitiveRoots.A2.Reflection.MissingPrimeNorm\n'
           + ''.join(f'import ArtinPrimitiveRoots.A2.Poisson.MissingPart{n:03}\n' for n in (11, 25)))
body = (''.join(lines[:18])
        + alias(19, 20, 'poissonAux_po_chi_norm_one D P x hx')
        + alias(73, 77, 'poissonAux_euler_count_spanSingleton_eq_neg_log_valuation v z hz')
        + alias(127, 131, 'po_C_local_T_values R')
        + alias(1672, 1682, 'po_C_local_values R')
        + ''.join(lines[3711:]))
dest = a.overlay / path
dest.parent.mkdir(parents=True, exist_ok=True)
dest.write_text(imports + body)

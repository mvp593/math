#!/usr/bin/env python3
"""Let early Theta consumers use the checked Spec API without waiting for C3."""
import argparse
import hashlib
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('xu', type=Path)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path, required=True)
a = p.parse_args()
root = Path('ArtinPrimitiveRoots')


def cached(rel):
    return (a.compiled / (root / rel).with_suffix('.olean')).is_file()


def pinned(rel, digest):
    src = (a.xu / root / rel).read_bytes()
    if hashlib.sha256(src).hexdigest() != digest:
        p.error(f'unexpected source {rel}')
    return src.decode().splitlines(keepends=True)


def write(rel, src):
    if not cached(rel):
        dst = a.overlay / root / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_text(src)


# If the full API is already checked, reuse it without repartitioning.
if cached('Spec/API.lean') or cached('Spec/Main.lean'):
    raise SystemExit(0)
api = pinned('Spec/API.lean', 'e1641b880ab97dbdc14a649f0a9ea824fb2cd205431b5268d4b93246bb3f18ad')
main = pinned('Spec/Main.lean', 'da97b11995f7596f81f0e1b50e4b63059bb2d5cb727af1c2370208f1531c5d04')
api_core = 'import ArtinPrimitiveRoots.Spec.APICore\n'
main_core = 'import ArtinPrimitiveRoots.Spec.MainCore\n'
stage2 = (a.xu / root / 'Spec/Stage2.lean').read_text()
assert stage2.count('import ArtinPrimitiveRoots.Spec.API\n') == 1
assert main[0] == 'import ArtinPrimitiveRoots.Spec.Stage2\n'
write('Spec/APICore.lean', ''.join(api[:3] + api[4:36] + api[50:]))
write('Spec/API.lean', api_core + ''.join(api[3:18] + api[36:]))
write('Spec/MainCore.lean', stage2.replace('import ArtinPrimitiveRoots.Spec.API\n', api_core)
      + ''.join(main[1:99] + main[111:]))
write('Spec/Main.lean', main[0] + main_core + ''.join(main[2:18] + main[35:38] + main[99:]))

for rel in ('Eis.lean', 'Reduction.lean', 'Proofs/TH-CUSP/IntegralDescent.lean',
            'Proofs/TH-CUSP/Plan.lean', 'Proofs/TH_CLASSICAL/Helpers.lean',
            'Proofs/TH_DECOMPOSE/ArchHeight.lean', 'Proofs/TH_DECOMPOSE/Plan.lean'):
    rel = Path('Theta') / rel
    dst = a.overlay / root / rel
    if cached(rel):
        continue
    src = (dst if dst.is_file() else a.xu / root / rel).read_text()
    write(rel, src.replace('import ArtinPrimitiveRoots.Spec.Main\n', main_core, 1))

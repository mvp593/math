#!/usr/bin/env python3
"""Check ray-class deletion before the A2 analytic endpoint is available."""
import argparse
import hashlib
import re
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('archive', type=Path)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path)
a = p.parse_args()
root = Path('ArtinPrimitiveRoots/A2')
principals = root / 'Proofs/A2_ZF_TOP'


def checked(path):
    return a.compiled is not None and (a.compiled / path.with_suffix('.olean')).is_file()


def load(path, digest):
    original = (a.archive / path).read_bytes()
    if hashlib.sha256(original).hexdigest() != digest:
        p.error(f'unexpected archived {path}')
    return original.decode().splitlines(keepends=True)


def publish(path, text):
    if not checked(path):
        out = a.overlay / path
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text)


coh = root / 'Coherence.lean'
end = principals / 'EndpointAssembly.lean'
if (checked(coh) and not (a.overlay / root / 'CoherenceInputs.lean').is_file()) or checked(end):
    raise SystemExit(0)

c = load(coh, 'beab9cc23a80a2f22029c2e64f8506c9d9b68dcb5cfd84caebe4ab24a8167261')
publish(root / 'CoherenceInputs.lean',
        'import ArtinPrimitiveRoots.A2.FSide\n'
        'import ArtinPrimitiveRoots.A2.Interface\n' + c[3]
        + '\nset_option genSizeOf false\nset_option genInjectivity false\n'
        + ''.join(c[4:14] + c[50:64] + c[375:385])
        + '\nend ArtinPrimitiveRoots.A2\n')
if not checked(coh):
    mellin = root / 'CoherenceMellin.lean'
    mellin_imp = 'import ArtinPrimitiveRoots.A2.CoherenceMellin\n'
    publish(mellin, 'import ArtinPrimitiveRoots.A2.CoherenceInputs\n' + c[0]
            + ''.join(c[4:14] + c[147:375] + c[385:]))
    publish(coh, mellin_imp + ''.join(c[:50] + c[64:147])
            + '\nend ArtinPrimitiveRoots.A2\n')
e = load(end, '8db40a434e9cf0a881f90b3d9ee2755a749d2c0af79bd96b60111f992069753f')
header = ''.join(e[8:20])
close = '\nend ArtinPrimitiveRoots.Proofs.a2_zf_top\n'
prefix = 'import ArtinPrimitiveRoots.A2.Proofs.A2_ZF_TOP.'
imports = ''.join(e[1:8])
parts = [
    ('EndpointAssemblyData', 21, 64, 'import ArtinPrimitiveRoots.A2.CoherenceInputs\n'
     'import ArtinPrimitiveRoots.A2.Poisson.MissingEulerCorrection\n'
     'import ArtinPrimitiveRoots.A2.Poisson.MissingIntegralDefinitions\n'),
    ('EndpointRayLocal', 226, 519, prefix + 'EndpointAssemblyData\n'),
    ('EndpointRaySeries', 519, 737, prefix + 'EndpointRayLocal\n'),
    ('EndpointRayDeletion', 737, 1037, prefix + 'EndpointRaySeries\n'
     'import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart051\n'),
]
for stem, start, stop, deps in parts:
    body = re.sub(r'^private ', '', ''.join(e[start - 1:stop - 1]), flags=re.M)
    if stem == 'EndpointAssemblyData':
        body = 'set_option genSizeOf false in\nset_option genInjectivity false in\n' + body
    publish(principals / (stem + '.lean'), deps + imports + header + body + close)
publish(end, prefix + 'EndpointRayDeletion\n'
        'import ArtinPrimitiveRoots.A2.Reflection.MissingSetup\n'
        'import ArtinPrimitiveRoots.A2.Poisson.MissingPart004\n'
        + ''.join(e[:20] + e[67:225] + e[1036:]))

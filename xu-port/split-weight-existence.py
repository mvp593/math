#!/usr/bin/env python3
"""Split the archived weight existence development at theorem boundaries."""
import argparse
import hashlib
import re
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('xu', type=Path)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path)
a = p.parse_args()
path = Path('ArtinPrimitiveRoots/A2/Proofs/A2_WEIGHTS/Exist.lean')
mod = 'ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.'


def cached(path):
    return a.compiled is not None and (a.compiled / path.with_suffix('.olean')).is_file()


if cached(path):
    raise SystemExit(0)
src = (a.xu / path).read_bytes()
if hashlib.sha256(src).hexdigest() != '630259c35c491fef827a0138f9354f92e7f1eef1d4161c93238aeb713a2c31c3':
    p.error(f'unexpected original {path}')
lines = src.decode().splitlines(keepends=True)
imports = ''.join(lines[:5])
reflection = Path('ArtinPrimitiveRoots/A2/Reflection/MissingPart001.lean')
if (a.overlay / reflection).is_file() or cached(reflection):
    imports = imports.replace('import ArtinPrimitiveRoots.A2.Reflection.Missing\n',
                              'import ArtinPrimitiveRoots.A2.Reflection.MissingPart001\n', 1)
# All parts have the finite-completion instances and the two original local
# instances. Other cross-module dependencies are listed explicitly below.
header = ''.join(lines[5:30])
end = '\n' + lines[-1]
parts = [
    (31, 43, []), (43, 195, []), (195, 338, []), (338, 470, [43, 195]),
    (470, 620, [338]), (620, 740, [470]), (740, 884, [620]),
    (884, 978, []), (978, 1091, []), (1091, 1191, [978]),
    (1191, 1263, []), (1263, 1316, []), (1316, 1354, []), (1354, 1403, []),
    (1403, 1578, [740, 1191, 1263, 1316, 1354]),
    (1578, 1761, [740, 884, 1091, 1191]), (1761, 1822, [1578]),
    (1822, 1970, [1761]), (1970, 2176, [1191]),
    (2176, 2342, [1970]), (2342, 2436, [1191]),
]


# If a previous build already published the larger module, keep using it.
if cached(path.with_stem('ExistAt1191')) and not (a.overlay / path.with_stem('ExistAt1263')).is_file():
    parts = [(lo, 1354 if lo == 1191 else hi, [d for d in deps if d not in (1263, 1316)])
             for lo, hi, deps in parts if lo not in (1263, 1316)]


def stem(lo):
    return f'ExistAt{lo:04}'


def imp(lo):
    return f'import {mod}{stem(lo)}\n'


(a.overlay / path).parent.mkdir(parents=True, exist_ok=True)
for lo, hi, deps in parts:
    part = path.with_stem(stem(lo))
    if not cached(part):
        head = imports if lo == 31 else imp(31) + ''.join(map(imp, deps))
        body = re.sub(r'^(?:(@\[[^\n]*\]) )?private ',
                      lambda m: m[1] + ' ' if m[1] else '', ''.join(lines[lo - 1:hi - 1]), flags=re.M)
        if lo == 338:
            # integral_prod_mul is unconditional given SFinite measures.
            # Drop the unused local integrability proofs in the original.
            remove = ((358, 365), (368, 369), (370, 385), (386, 388))
            body = ''.join(line for i, line in enumerate(body.splitlines(keepends=True), lo)
                           if not any(first <= i < last for first, last in remove))
        (a.overlay / part).write_text(head + header + body + end)
(a.overlay / path).write_text(''.join(imp(lo) for lo, _, _ in parts))

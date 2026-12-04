#!/usr/bin/env python3
"""Check the original zeta majorant separately from the discarded-slice bound."""
import argparse
import hashlib
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path)
a = p.parse_args()
root = Path('ArtinPrimitiveRoots/A2/Reflection')
path = root / 'MissingPart079.lean'
helper = root / 'MissingOriginalMajorant.lean'
def checked(module):
    return a.compiled is not None and (a.compiled / module.with_suffix('.olean')).is_file()


imp = 'import ArtinPrimitiveRoots.A2.Reflection.MissingOriginalMajorant\n'
slice_imp = 'import ArtinPrimitiveRoots.A2.Reflection.MissingActiveSlice\n'
slice_path = root / 'MissingActiveSlice.lean'
if checked(path) and not (a.overlay / helper).is_file():
    raise SystemExit(0)
if not checked(path):
    source = (a.overlay / path).read_bytes()
    if not source.startswith((imp.encode(), slice_imp.encode())):
        if hashlib.sha256(source).hexdigest() != 'a6e0ede433a716a21a6fa944a81ec6c84665ac917ac54a9cbd4e4b8a99bc58a9':
            p.error('run split-reflection-assembly.py before splitting the majorant')
        lines = source.decode().splitlines(keepends=True)
        if not checked(helper):
            (a.overlay / helper).write_text(''.join(lines[:144] + lines[489:]))
        (a.overlay / path).write_text(imp + ''.join(lines[2:21] + lines[144:]))
    if not checked(helper) and not (a.overlay / slice_path).exists():
        majorant = (a.overlay / helper).read_bytes()
        if hashlib.sha256(majorant).hexdigest() != '0fa632fcd5495741d2a89f9481d8c6865d01b88524809057875003583701bec7':
            p.error('unexpected majorant declarations')
        lines = majorant.decode().splitlines(keepends=True)
        (a.overlay / slice_path).write_text(''.join(lines[:21] + lines[127:]))
        (a.overlay / helper).write_text(slice_imp + ''.join(lines[2:127] + lines[144:]))
    if (a.overlay / slice_path).exists():
        out = a.overlay / path
        out.write_text(out.read_text().replace(imp, slice_imp, 1))
        wrapper = root / 'Missing.lean'
        if not checked(wrapper):
            out = a.overlay / wrapper
            text = out.read_text()
            if imp not in text:
                out.write_text(text + imp)

# The retained-column estimate uses qI positivity, not either majorant.
retained = root / 'MissingPart085.lean'
if not checked(retained):
    target = a.overlay / retained
    text = target.read_text()
    desired = slice_imp if (a.overlay / slice_path).exists() else imp
    if desired not in text:
        old = 'import ArtinPrimitiveRoots.A2.Reflection.MissingPart079\n'
        if text.count(old) != 1 and text.count(imp) == 1:
            old = imp
        if text.count(old) != 1 or 'reflectionAux_rf_tail_bound_abs' in text:
            p.error('unexpected retained-column imports')
        target.write_text(text.replace(old, desired, 1))

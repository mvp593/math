#!/usr/bin/env python3
"""Offline Lean compilation with the verifier's pins. No network or Lake updates."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
LEAN = Path(os.environ.get('VDW_LEAN', '/opt/elan/toolchains/leanprover--lean4---v4.34.1/bin/lean'))
PKGS = Path(os.environ.get('VDW_PACKAGES', str(ROOT.parent / 'unit-distance-grid/.build/local-packages'))).resolve()
PIN = 'd13f23b723b8a846827a245b89c10fc7d3f11612'
if not re.search(r'\bversion 4\.34\.1\b', subprocess.check_output([LEAN, '--version'], text=True)):
    sys.exit('Wrong Lean version')
manifest = json.loads((ROOT / 'sources/verifier/profiles/lake-manifest.json').read_text())
for pkg in manifest['packages']:
    name, rev = pkg['name'], pkg['rev']
    if subprocess.check_output(['git', '-C', PKGS / name, 'rev-parse', 'HEAD'], text=True).strip() != rev:
        sys.exit(f'Wrong revision for {name}; expected {rev}')
if not (PKGS / 'mathlib/.lake/build/lib/lean/Mathlib.olean').is_file():
    sys.exit('Expected the pinned prebuilt Mathlib package directory')

BUILD = ROOT / '.build'
trusted = ROOT / 'sources/verifier/challenges/van-der-waerden/Challenge.lean'
# Preserve the raw frozen file. Keep its model in an isolated namespace for an
# in-kernel definitional equality check without importing its placeholder proof.
frozen = trusted.read_text()
if hashlib.sha256(trusted.read_bytes()).hexdigest() != '1caa563bbf7a5602adb8cdbbc06aaf1e3d4d5fe27ed4bebf2bf44cf2937a6593':
    sys.exit('Frozen challenge hash mismatch')
geometry, bound = frozen.split('/-- An absolute quantitative lower bound', 1)
stmt = bound.split('theorem uniform_lower_bound :\n', 1)[1].split(' := by\n', 1)[0]
assert stmt.count('(1 / 100000 : ℝ)') == 1
frozen_module = BUILD / 'FrozenModel.lean'
BUILD.mkdir(exist_ok=True)
frozen_text = (geometry.replace('namespace OAI\n', 'namespace Frozen\n', 1) +
    'def uniformTarget (c : ℝ) : Prop :=\n' + stmt.replace('(1 / 100000 : ℝ)', 'c') +
    '\n\nend QuantitativeVanDerWaerden\nend Frozen\n')
if not frozen_module.is_file() or frozen_module.read_text() != frozen_text:
    frozen_module.write_text(frozen_text)

env = dict(os.environ)
env['LEAN_PATH'] = ':'.join(map(str, [BUILD] + [
    PKGS / p['name'] / '.lake/build/lib/lean' for p in manifest['packages']]))
roots = [ROOT, ROOT / 'sources/openai-profile/lean', BUILD]
seen = {}

def build(mod):
    if mod in seen:
        return seen[mod]
    name = '/'.join(mod.split('.'))
    source = next((p / (name + '.lean') for p in roots if (p / (name + '.lean')).is_file()), None)
    if source is None:
        if mod.startswith(('OAI.', 'Record.', 'FrozenModel')):
            sys.exit(f'Missing local source: {mod}')
        return ''
    src = source.read_bytes()
    key = hashlib.sha256(src + PIN.encode() + b'v4.34.1/autoImplicit=false')
    for imp in re.findall(r'^(?:public )?import\s+([\w.]+)', src.decode(), re.M):
        key.update(build(imp).encode())
    digest = key.hexdigest()
    olean = BUILD / (name + '.olean')
    stamp = olean.with_suffix('.sha256')
    if mod == 'Record.Audit' or not olean.is_file() or not stamp.is_file() or stamp.read_text() != digest:
        olean.parent.mkdir(parents=True, exist_ok=True)
        print(f'Checking {mod}', flush=True)
        cmd = [LEAN, f'--root={next(p for p in roots if p / (name + ".lean") == source)}',
               '-DautoImplicit=false', '-DwarningAsError=true', '-o', olean, source]
        if mod == 'Record.Audit':
            checked = subprocess.run(cmd, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(checked.stdout, end='')
            checked.check_returncode()
            if "uniform_lower_bound_one_ninth' depends on axioms:" not in checked.stdout:
                sys.exit('Missing axiom audit for the final theorem')
            for ax in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', checked.stdout):
                if set(map(str.strip, ax.split(','))) - {'propext', 'Quot.sound', 'Classical.choice'}:
                    sys.exit(f'Unexpected assumptions: {ax}')
        else:
            subprocess.run(cmd, env=env, check=True)
        stamp.write_text(digest)
    seen[mod] = digest
    return digest

for module in sys.argv[1:] or ['Record.Audit']:
    build(module)

#!/usr/bin/env python3
"""Rebuild the upstream modules used by the bridge, without Lake's build graph.

External dependencies must already be installed and built in upstream/.lake.
Every transitive module under upstream/src is rebuilt in a separate output tree;
no cached upstream .olean is used. Independent modules run concurrently.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import os
import re
import subprocess
import sys

bundle = Path(__file__).resolve().parent
upstream = bundle / 'upstream'
src = upstream / 'src'
out = bundle / '.source-rebuild'
lib = out / 'lib'
logs = out / 'logs'
lib.mkdir(parents=True, exist_ok=True)
logs.mkdir(parents=True, exist_ok=True)
modules = {'.'.join(p.relative_to(src).with_suffix('').parts): p for p in src.rglob('*.lean')}
pattern = re.compile(r'^\s*(?:public\s+|private\s+)?import\s+([\w.]+)', re.MULTILINE)
def imports(p):
    return pattern.findall(p.read_text())
roots = {name for p in (bundle / 'project/upstream-bridge').glob('*.lean')
         for name in imports(p) if name in modules}
deps = {}
def visit(name, active):
    if name in active:
        raise RuntimeError(f'import cycle involving {name}')
    if name in deps:
        return
    active.add(name)
    children = {n for n in imports(modules[name]) if n in modules}
    for child in children:
        visit(child, active)
    active.remove(name)
    deps[name] = children
for name in roots:
    visit(name, set())

env = os.environ.copy()
paths = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'],
                                cwd=upstream, env=env, text=True).strip().split(':')
# A local upstream build must never be silently substituted for the new one.
old_upstream = (upstream / '.lake/build/lib/lean').resolve()
paths = [p for p in paths if p and Path(p).resolve() != old_upstream]
env['LEAN_PATH'] = os.pathsep.join([str(lib), *paths])

def build(name):
    target = lib.joinpath(*name.split('.')).with_suffix('.olean')
    target.parent.mkdir(parents=True, exist_ok=True)
    log = logs.joinpath(*name.split('.')).with_suffix('.log')
    log.parent.mkdir(parents=True, exist_ok=True)
    options = ['-DmaxHeartbeats=4000000']
    if name.startswith(('Development.', 'Formalism.')):
        options += ['-DautoImplicit=false', '-DrelaxedAutoImplicit=false']
    cmd = ['lean', '-s', '262144', *options, '-o', str(target),
           str(modules[name].relative_to(src))]
    with log.open('w') as stream:
        result = subprocess.run(cmd, cwd=src, env=env, stdout=stream,
                                stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f'{name} failed with exit {result.returncode}; see {log}')
    print(f'Built {name}', flush=True)

remaining = dict(deps)
done = set()
active = {}
print(f'Building {len(deps)} source modules from scratch.', flush=True)
with ThreadPoolExecutor(max_workers=min(8, os.cpu_count() or 1)) as pool:
    while remaining or active:
        ready = sorted(name for name, need in remaining.items() if need <= done)
        for name in ready:
            del remaining[name]
            active[pool.submit(build, name)] = name
        if not active:
            raise RuntimeError(f'No ready module among {len(remaining)} remaining')
        finished, _ = wait(active, return_when=FIRST_COMPLETED)
        for future in finished:
            name = active.pop(future)
            future.result()
            done.add(name)
print('All upstream source modules rebuilt successfully.', flush=True)

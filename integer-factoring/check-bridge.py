#!/usr/bin/env python3
"""Check the bridge against the bundled project and freshly rebuilt upstream."""
from pathlib import Path
import os
import subprocess
import sys

bundle = Path(__file__).resolve().parent
project, upstream, grh = (bundle / x for x in ('project', 'upstream', 'grh'))
source_lib = bundle / '.source-rebuild/lib'
if not (source_lib / 'Cogentic/MissRank.olean').is_file():
    sys.exit('First run python3 rebuild-upstream.py successfully.')
if not (project / '.lake/build/lib/lean/IntegerFactoring.olean').is_file():
    sys.exit('First build the IntegerFactoring library in project/.')
out = bundle / '.bridge-build'
out.mkdir(exist_ok=True)
env = os.environ.copy()
paths = [str(out), str(source_lib)]
old_upstream = (upstream / '.lake/build/lib/lean').resolve()
for checkout in (project, upstream, grh):
    found = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'],
                                    cwd=checkout, env=env, text=True).strip().split(':')
    paths.extend(p for p in found if p and Path(p).resolve() != old_upstream)
env['LEAN_PATH'] = os.pathsep.join(dict.fromkeys(paths))
for name in ('ConstructionBridge', 'MarkingBridge', 'MarkingConstructionBridge',
             'FiniteMatrixBridge', 'RankTransfer', 'UpstreamAffineUnits',
             'UpstreamRootBridge', 'UpstreamUnitMinor', 'UpstreamCoverage',
             'UpstreamDriver', 'UpstreamDriverWithGRH'):
    print(f'Checking {name}', flush=True)
    subprocess.run(['lean', '-o', str(out / f'{name}.olean'), f'{name}.lean'],
                   cwd=project / 'upstream-bridge', env=env, check=True)
subprocess.run(['lean', '-o', str(out / 'Submission.olean'), 'Submission.lean'],
               cwd=bundle, env=env, check=True)
if '--fresh' in sys.argv[1:]:
    print('Replaying all transitive declarations from scratch', flush=True)
    subprocess.run(['lean', 'fresh-replay.lean'], cwd=bundle, env=env, check=True)
print('Bridge check passed.', flush=True)

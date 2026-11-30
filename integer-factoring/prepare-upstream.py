"""Reconstruct the exact upstream Lean sources used by this proof."""

from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile
from urllib.parse import quote
from urllib.request import urlopen

upstream = Path(__file__).resolve().parent / 'upstream'
sources = [line.split('\t') for line in (upstream / 'sources.tsv').read_text().splitlines()]
raw = 'https://raw.githubusercontent.com'
int_fac = f'{raw}/gldanoob/int-fac/2b406e74ae68e4df1e401a34724b6bb50148b336/formal'
coco = f'{raw}/CocoSgt/riemann-hypothesis-lean/7cbf7a0c32fca1badf05931879a37c3f8a2b03b4/src'


def fetch(destination, relative):
    root = Path(relative).parts[0]
    if root in ('Development', 'Formalism'):
        base = coco
    elif root == 'Cogentic':
        base = f'{int_fac}/cogentic'
    else:
        base = int_fac
    target = destination / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    with urlopen(f'{base}/{quote(relative)}', timeout=30) as response:
        target.write_bytes(response.read())


def verify(directory):
    for _, relative, expected in sources:
        if sha256((directory / relative).read_bytes()).hexdigest() != expected:
            raise ValueError(f'Upstream source does not match the checked version: {relative}')


src = upstream / 'src'
if src.is_dir():
    verify(src)
else:
    with tempfile.TemporaryDirectory(prefix='.prepare-', dir=upstream) as temporary:
        staging = Path(temporary) / 'src'
        with ThreadPoolExecutor(max_workers=8) as executor:
            for job in [executor.submit(fetch, staging, relative) for _, relative, _ in sources]:
                job.result()
        subprocess.run(['patch', '-p1', '--batch', '--forward', '--quiet',
                        '-i', str(upstream / 'lean-4.37.patch')], cwd=staging, check=True)
        verify(staging)
        staging.rename(src)
print(f'Verified {len(sources)} pinned upstream source files.')

#!/usr/bin/env python3
"""Check/build a selected Lean import closure without rebuilding cached artifacts.

Pass source roots in import order; each must already be extracted and patched.
The script does not download anything and writes Lean artifacts only to --output.
Existing output/package/toolchain oleans are reused by default. The default
mode is a dry-run: pass --build to compile only missing modules.
Individual Lean invocations are
capped at 60 seconds by default.
"""
import argparse
from collections import deque
import concurrent.futures
import fcntl
import filecmp
import hashlib
import heapq
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--lean', required=True, type=Path)
p.add_argument('--packages', required=True, type=Path)
p.add_argument('--mathlib-cache-mirror', type=Path,
               help='optional local copy of the pinned Mathlib compiled artifacts (no compilation)')
p.add_argument('--output', required=True, type=Path)
p.add_argument('--root', action='append', required=True, type=Path)
p.add_argument('--jobs', type=int, default=4,
               help='number of concurrent module builds')
p.add_argument('--lean-threads', type=int, default=1,
               help='Lean worker threads per module')
p.add_argument('--stack-kib', type=int, default=65536,
               help='Lean worker stack size in KiB')
p.add_argument('--timeout', type=int, default=60,
               help='maximum seconds per Lean invocation (default 60)')
p.add_argument('--build', action='store_true',
               help='compile modules missing from output and compatible caches')
p.add_argument('--list', action='store_true',
               help='list uncached dependencies and their source files')
p.add_argument('--explain', action='append', default=[], metavar='MODULE',
               help='show a shortest uncached import path from a build target to MODULE')
p.add_argument('--critical-path', action='store_true',
               help='show the longest chain of uncached imports, in build order')
p.add_argument('--keep-going', action='store_true',
               help='continue building independent modules after a failed invocation')
p.add_argument('--retry-timeouts', action='store_true',
               help='retry prior timeouts with identical sources, imports, and Lean settings')
p.add_argument('--defer', action='append', default=[], metavar='MODULE',
               help='let a separate snapshot build handle this module; pick up its artifact while working')
p.add_argument('--await-build', action='append', default=[], metavar='MODULE=PID',
               help='defer MODULE and watch a running external build, even when no other module is ready')
p.add_argument('--max-builds', type=int,
               help='stop after this many module attempts, even if more are ready')
p.add_argument('modules', nargs='+')
a = p.parse_args()
if min(a.jobs, a.lean_threads, a.stack_kib, a.timeout) < 1 or (a.max_builds is not None and a.max_builds < 1):
    p.error('--jobs, --lean-threads, --stack-kib, --timeout and --max-builds must be positive')
lean = a.lean.resolve()
packages = a.packages.resolve()
output = a.output.resolve()
roots = [r.resolve() for r in a.root]
lean_version = subprocess.check_output([lean, '--version'], text=True)
assert 'version 4.34.1,' in lean_version
assert subprocess.check_output(['git', '-C', packages / 'mathlib', 'rev-parse', 'HEAD'], text=True).strip() == 'd13f23b723b8a846827a245b89c10fc7d3f11612'
# Reuse only caches built with this exact toolchain. Some package manifests pin
# 4.34.0 while the main project uses 4.34.1; Lean rejects those cached headers.
match = re.search(r'version (\d+\.\d+\.\d+)', lean_version)
assert match
prebuilt = []
package_sources = []
for package in packages.iterdir():
    if not package.is_dir():
        continue
    toolchain_file = package / 'lean-toolchain'
    if toolchain_file.is_file():
        package_sources.append(package)
        # Never put a different Lean minor/patch toolchain's package cache on
        # the import path; Lean can reject its artifacts as incompatible.
        if f'v{match.group(1)}' in toolchain_file.read_text():
            cache = package / '.lake/build/lib/lean'
            if cache.is_dir():
                prebuilt.append(cache)
if a.mathlib_cache_mirror:
    mirror = a.mathlib_cache_mirror.resolve()
    pinned = packages / 'mathlib/.lake/build/lib/lean'
    if not (mirror / 'Mathlib.olean').is_file() or not filecmp.cmp(
            mirror / 'Mathlib.olean', pinned / 'Mathlib.olean', shallow=False):
        p.error('--mathlib-cache-mirror must contain the pinned Mathlib.olean')
    prebuilt.insert(0, mirror)
prebuilt.append(lean.parent.parent / 'lib/lean')
roots.extend(package_sources)
imports_re = re.compile(r'^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)', re.M)
comments_re = re.compile(r'/-.*?-\/|--[^\n]*', re.S)
# Each quoted module atom is a single path component even if it contains a dot.
def relfile(m, ext):
    parts = [q or u for q, u in re.findall(r'«([^»]*)»|([^.»«]+)', m)]
    return Path(*parts[:-1], parts[-1] + ext)

needs = {}
missing = set()
def collect(m):
    if m in needs or m in missing:
        return
    if ((output / relfile(m, '.olean')).is_file()
            or any((r / relfile(m, '.olean')).is_file() for r in prebuilt)):
        return
    f = relfile(m, '.lean')
    for root in roots:
        if (root / f).is_file():
            src = root / f
            break
    else:
        missing.add(m)
        return
    # Only the header can contain imports. Preserve newlines when erasing comments.
    text = comments_re.sub(lambda match: '\n' * match[0].count('\n') + ' ', src.read_text())
    header = []
    for line in text.splitlines():
        if not line.strip() or line.strip() in {'module', 'prelude'} or imports_re.fullmatch(line):
            header.append(line)
        else:
            break
    # Lean's `import all M` requests all declarations from M; `all` is a
    # modifier, not an importable module. Keep M in the dependency graph.
    deps = {d for match in imports_re.findall('\n'.join(header))
            for d in match.split() if d != 'all'}
    needs[m] = (root, src, deps)
    for d in sorted(deps):
        collect(d)

for m in a.modules:
    collect(m)
print(f'{len(needs)} uncached modules require compilation; {len(missing)} lack source', flush=True)
if missing:
    raise SystemExit('Missing source roots for:\n' + '\n'.join(sorted(missing)))
if a.list:
    for m in sorted(needs):
        print(f'{m}\t{needs[m][1]}')
if a.explain:
    parent = {m: None for m in a.modules if m in needs}
    todo = deque(parent)
    while todo:
        m = todo.popleft()
        for d in sorted(needs[m][2] & needs.keys()):
            if d not in parent:
                parent[d] = m
                todo.append(d)
    for asked in a.explain:
        if asked not in parent:
            print(f'{asked}: not in the uncached import closure', flush=True)
            continue
        chain = [asked]
        while (via := parent[chain[-1]]) is not None:
            chain.append(via)
        print(' → '.join(reversed(chain)), flush=True)
if a.critical_path:
    longest = {}

    def depth(m):
        if m not in longest:
            child = max(sorted(needs[m][2] & needs.keys()), key=depth, default=None)
            longest[m] = (1 if child is None else 1 + longest[child][0], child)
        return longest[m][0]

    endpoint = max((m for m in a.modules if m in needs), key=depth, default=None)
    if endpoint is None:
        print('Critical path: no uncached imports')
    else:
        print(f'Critical path: {depth(endpoint)} strictly ordered uncached modules')
        chain = []
        while endpoint is not None:
            chain.append(endpoint)
            _, endpoint = longest[endpoint]
        print('\n'.join(reversed(chain)))
if not a.build:
    print('Dry run: no compilation requested. Pass --build to compile only missing oleans.', flush=True)
    raise SystemExit(0)

output.mkdir(parents=True, exist_ok=True)
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [*prebuilt, output])), LEAN_NUM_THREADS=os.environ.get('LEAN_NUM_THREADS', '4'))

def timeout_key(root, src, deps):
    # Repeated root builds should not each burn a minute on the same oversized
    # module. A new source (including a split overlay), rebuilt import, or
    # changed invocation budget makes the previous timeout inapplicable.
    h = hashlib.sha256(src.read_bytes())
    h.update(repr((root, src, lean, lean_version, a.lean_threads, a.stack_kib,
                   a.timeout, env['LEAN_PATH'], env['LEAN_NUM_THREADS'])).encode())
    for d in sorted(deps):
        f = relfile(d, '.olean')
        for cache in [*prebuilt, output]:
            artifact = cache / f
            if artifact.is_file():
                st = artifact.stat()
                h.update(repr((artifact, st.st_ino, st.st_size, st.st_mtime_ns)).encode())
                break
    return h.hexdigest()


def build_one(m, timeout_log):
    root, src, deps = needs[m]
    dst = output / relfile(m, '.olean')
    # Lean source timestamps are not reliable provenance (archive extraction,
    # copied sources, and patches can all make them newer than valid oleans).
    # Never rebuild a compiled artifact in this output or compatible caches.
    if dst.is_file() or any((cache / relfile(m, '.olean')).is_file() for cache in prebuilt):
        return
    key = timeout_key(root, src, deps)
    if not a.retry_timeouts and timeout_log.is_file():
        previous, _, diagnostic = timeout_log.read_text().partition('\n')
        if previous == key:
            raise RuntimeError(f'{m}: skipping unchanged {a.timeout}s timeout '
                               f'(use --retry-timeouts to override)\n{diagnostic}')
    dst.parent.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    with tempfile.TemporaryDirectory(dir=dst.parent) as tmp:
        artifact = Path(tmp) / dst.name
        cmd = [lean, '-j', str(a.lean_threads), '-s', str(a.stack_kib), '-Dlinter.all=false',
               '-o', artifact, src.relative_to(root)]
        try:
            r = subprocess.run(cmd, cwd=root, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True, timeout=a.timeout)
        except subprocess.TimeoutExpired as exc:
            output_so_far = (exc.stdout or b'').decode(errors='replace')
            timeout_log.write_text(key + '\n' + output_so_far)
            raise RuntimeError(
                f'{m}: Lean invocation exceeded {a.timeout}s; no artifact published\n{output_so_far}'
            ) from exc
        if r.returncode or not artifact.is_file():
            raise RuntimeError(f'{m}: Lean exited with status {r.returncode}\n{r.stdout}')
        for sidecar in Path(tmp).iterdir():
            if sidecar != artifact:
                sidecar.replace(dst.parent / sidecar.name)
        # Publish the .olean last so another worker cannot read it early.
        artifact.replace(dst)
        timeout_log.unlink(missing_ok=True)
    if r.stdout:
        print(f'{m}: {r.stdout}', flush=True)
    print(f'Built {m} ({time.monotonic() - start:.1f}s)', flush=True)

def build(m):
    # Separate build-closure.py processes may target the same output. Lock
    # each module and recheck its artifact inside build_one before compiling.
    lock_dir = output.parent / (output.name + '.locks')
    lock_dir.mkdir(parents=True, exist_ok=True)
    lock_path = lock_dir / (str(relfile(m, '.olean')) + '.lock')
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    with lock_path.open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return False
        build_one(m, lock_path.with_suffix('.timeout'))
    return True

# Schedule as soon as a module's imports finish, rather than waiting for an
# entire dependency level. Prefer modules with many downstream users so later
# batches have more buildable work.
remaining_imports = {m: len(deps & needs.keys()) for m, (_, _, deps) in needs.items()}
users = {m: [] for m in needs}
for m, (_, _, deps) in needs.items():
    for d in deps & needs.keys():
        users[d].append(m)
order = [m for m, n in remaining_imports.items() if n == 0]
counts = remaining_imports.copy()
for m in order:
    for user in users[m]:
        counts[user] -= 1
        if counts[user] == 0:
            order.append(user)
if len(order) != len(needs):
    raise SystemExit('Import cycle blocks: ' + ', '.join(sorted(m for m, n in counts.items() if n)))
reach = {}
tail = {}
for m in reversed(order):
    reach[m] = {m}.union(*(reach[user] for user in users[m]))
    tail[m] = 1 + max((tail[user] for user in users[m]), default=0)


def priority(m):
    # Start the longest serial chain early; concurrency cannot recover time
    # lost to postponing it. Break ties by the number of consumers unlocked.
    return (-tail[m], -len(reach[m]), m)


def live_process(pid):
    try:
        # The comm field is parenthesized and can itself contain spaces or ')'.
        rest = Path(f'/proc/{pid}/stat').read_text().rsplit(')', 1)[1].split()
        return rest[19] if rest[0] not in {'Z', 'X', 'x'} else None  # starttime
    except (OSError, IndexError):
        return None


external = {}
for spec in a.await_build:
    m, sep, raw_pid = spec.rpartition('=')
    if not sep or not m or not raw_pid.isascii() or not raw_pid.isdecimal() or int(raw_pid) < 1:
        p.error(f'expected MODULE=PID, got {spec!r}')
    pid = int(raw_pid)
    external[m] = (pid, live_process(pid))

deferred = (set(a.defer) | external.keys()) & needs.keys()
ready = [priority(m) for m in order if not remaining_imports[m] and m not in deferred]
heapq.heapify(ready)
failed = set()
resolved = set()
contended = {}
attempted = 0

def resolve(m):
    resolved.add(m)
    for user in users[m]:
        remaining_imports[user] -= 1
        if remaining_imports[user] == 0 and user not in deferred and user not in resolved:
            heapq.heappush(ready, priority(user))

with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
    active = {}
    while True:
        now = time.monotonic()
        for m in deferred | failed | contended.keys():
            if (output / relfile(m, '.olean')).is_file():
                deferred.discard(m)
                failed.discard(m)
                contended.pop(m, None)
                resolve(m)
                print(f'Reused artifact from separate build: {m}', flush=True)
            elif m in contended and contended[m] <= now:
                del contended[m]
                heapq.heappush(ready, priority(m))
        def can_attempt():
            return (a.keep_going or not failed) and (a.max_builds is None or attempted < a.max_builds)
        while ready and len(active) < a.jobs and can_attempt():
            _, _, m = heapq.heappop(ready)
            active[ex.submit(build, m)] = m
            attempted += 1
        if not active:
            if can_attempt() and contended or any(
                m in deferred and start is not None and live_process(pid) == start
                for m, (pid, start) in external.items()
            ):
                time.sleep(1)
                continue
            # A producer may have published between the scan and the PID probe.
            if any((output / relfile(m, '.olean')).is_file() for m in deferred | failed | contended.keys()):
                continue
            break
        done, _ = concurrent.futures.wait(active, timeout=1 if deferred or failed or contended else None,
                                          return_when=concurrent.futures.FIRST_COMPLETED)
        for future in done:
            m = active.pop(future)
            try:
                acquired = future.result()
            except RuntimeError as exc:
                failed.add(m)
                print(exc, flush=True)
                continue
            if not acquired:
                # Another worker owns this module. Keep working on other ready
                # imports and try again without spending a build attempt.
                contended[m] = time.monotonic() + 1
                attempted -= 1
                continue
            resolve(m)
if len(resolved) != len(needs):
    print(f'{len(resolved)} resolved; {len(failed)} failed; {len(deferred)} deferred; '
          f'{len(needs) - len(resolved | failed | deferred)} unattempted', flush=True)
    raise SystemExit(1)

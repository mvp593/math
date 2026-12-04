#!/usr/bin/env python3
"""Check an oversized Lean source in bounded batches without splitting declarations.

Pass line numbers immediately before top-level commands. Reuse the same output
and arguments to resume after failure. Existing .oleans are never rebuilt.
The caller must set LEAN_PATH to the compatible dependency caches.
"""
import argparse
import fcntl
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean', type=Path, required=True)
    p.add_argument('--root', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--threads', type=int, default=2)
    p.add_argument('--stack-kib', type=int, default=65536, help='Lean worker stack size in KiB')
    p.add_argument('--timeout', type=int, default=55, choices=range(1, 61))
    p.add_argument('--finish', action='store_true', help='emit the .olean after the last prefix')
    p.add_argument('module', type=Path, help='source path relative to --root')
    p.add_argument('cut', type=int, nargs='*')
    a = p.parse_args()
    if a.module.is_absolute() or '..' in a.module.parts or a.module.suffix != '.lean':
        p.error('module must be a relative .lean path under --root')
    if min(a.threads, a.stack_kib) < 1:
        p.error('--threads and --stack-kib must be positive')
    lean = a.lean.resolve()
    output = a.output.resolve()
    dst = output / a.module.with_suffix('.olean')
    lock = output.with_name(output.name + '.locks') / a.module.with_suffix('.olean.lock')
    lock.parent.mkdir(parents=True, exist_ok=True)
    with lock.open('a') as handle:
        fcntl.flock(handle, fcntl.LOCK_EX)
        if dst.is_file():
            print(f'Reusing {dst}')
            return
        text = (a.root / a.module).read_bytes()
        lines = text.splitlines(keepends=True)
        if any(c <= 0 or c >= len(lines) for c in a.cut) or a.cut != sorted(set(a.cut)):
            p.error('cuts must be strictly increasing line numbers before EOF')
        # Include the compiler and import path in the identity of the saved state.
        identity = hashlib.sha256(text + os.fsencode(lean) + os.fsencode(os.getenv('LEAN_PATH', '')))
        state = output.with_name(output.name + '.snapshots') / a.module / identity.hexdigest()
        src = state / a.module
        src.parent.mkdir(parents=True, exist_ok=True)
        marker = state / 'checked-through'
        previous = int(marker.read_text()) if marker.exists() else 0

        def invoke(args, log):
            cmd = [str(lean), '-j', str(a.threads), '-s', str(a.stack_kib),
                   '-Dlinter.all=false', *args, str(a.module)]
            with log.open('w') as stream:
                try:
                    status = subprocess.run(cmd, cwd=state, timeout=a.timeout,
                                            stdout=stream, stderr=subprocess.STDOUT).returncode
                except subprocess.TimeoutExpired:
                    status = 124
            if status:
                print(log.read_text(errors='replace')[-6000:], flush=True)
                raise SystemExit(f'{a.module}: Lean exited with status {status}; see {log}')

        def load_args():
            return [f'--incr-load={previous}.snap'] if previous else []

        for cut in a.cut:
            if cut <= previous:
                continue
            src.write_bytes(b''.join(lines[:cut]))
            print(f'{a.module}: checking lines {previous + 1}–{cut}', flush=True)
            invoke([*load_args(), f'--incr-save={cut}.snap'], state / f'{cut}.log')
            temp_marker = marker.with_suffix('.tmp')
            temp_marker.write_text(str(cut))
            temp_marker.replace(marker)
            if previous:
                for suffix in ('.snap', '.snap.deps'):
                    (state / f'{previous}{suffix}').unlink(missing_ok=True)
            previous = cut
            print(f'{a.module}: checked through line {cut}', flush=True)

        if a.finish:
            src.write_bytes(text)
            dst.parent.mkdir(parents=True, exist_ok=True)
            print(f'{a.module}: checking through EOF', flush=True)
            with tempfile.TemporaryDirectory(dir=dst.parent) as tmp:
                artifact = Path(tmp) / dst.name
                invoke([*load_args(), '-Dinternal.cmdlineSnapshots=false', '-o', str(artifact)],
                       state / 'final.log')
                for sidecar in Path(tmp).iterdir():
                    if sidecar != artifact:
                        sidecar.replace(dst.parent / sidecar.name)
                artifact.replace(dst)
            print(f'Built {dst}', flush=True)


if __name__ == '__main__':
    main()

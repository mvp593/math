#!/usr/bin/env python3
"""Move the arithmetic gamma spine ahead of independent sheet estimates."""
import argparse
import hashlib
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path)
a = p.parse_args()
root = Path('ArtinPrimitiveRoots/A2/Reflection')
mod = 'ArtinPrimitiveRoots.A2.Reflection.'

# Offsets in the digest-checked reflection overlay, one-based and half-open.
# Each group imports just the previously checked helpers it references.
profiles = {
    32: ('9a71da8091aae9ac5e85ff419ea616d60adf5c9d44b8dd59203f3b97176c249f',
         [(22, 32, [])]),
    38: ('d0427fd2e53c77dbb01f3a01e2112fd119ae1969c6043f205e8a3f10856f1225',
         [(88, 144, [])]),
    40: ('fe9c6f24048871cef7899888dfe9156a34892795a6ce710bb2509863dac58f01',
         [(24, 44, []), (44, 76, []), (157, 171, []), (181, 207, [])]),
    41: ('81520dc0c17899859509a075ae89f94fa0ccdc9b1657a25c448c3550060ebd8d',
         [(24, 73, [(38, 88)]), (97, 108, [(41, 24)]), (146, 253, [])]),
    42: ('72aa28bf0e042544cc8bba3a55c14108e4adfeb806ad3a5b1fc72c0d8e4bc2cd',
         [(74, 124, []), (124, 222, [(38, 88)])]),
    43: ('3a48ad4174be0098c05c98cbcb247afa3f7f096f57d6faf09e1bae8ae5a007f2',
         [(24, 92, [(40, 44), (42, 124)]), (92, 136, [(40, 157), (41, 97), (43, 24)]),
          (136, 172, [(40, 157), (40, 181)]), (172, 220, [(41, 146), (42, 74), (43, 136)])]),
    44: ('72a30ac39638ba6fea2979272e6d1da05b55a629647011a8cef7880f72db7a8a',
         [(24, 48, [(42, 124), (43, 172)]),
          (48, 202, [(42, 74), (43, 92), (41, 146)])]),
    45: ('9e23d077df91f1f1baea078398b0fb314dc7fc9842bc90cbcd474894153310eb',
         [(24, 115, [(43, 136), (44, 24), (44, 48)])]),
}


def cached(stem):
    return a.compiled is not None and (a.compiled / root / (stem + '.olean')).is_file()


def imp(stem):
    return f'import {mod}{stem}\n'


def stem(part, lo):
    return f'MissingArithmetic{part:03}At{lo:04}'


def output(stem):
    return a.overlay / root / (stem + '.lean')


def arithmetic_imports(deps):
    return imp('MissingGenerators') + imp('MissingPart003') + ''.join(imp(stem(*dep)) for dep in deps)


rewrites = {}
for part, (expected, groups) in profiles.items():
    source = f'MissingPart{part:03}'
    original = output(source).read_bytes()
    # Migrate the earlier 040 split without touching its published helpers.
    if part == 40 and hashlib.sha256(original).hexdigest() == (
            'c8e1e42320e2e43b2dedad1aefbe2d46e4c9f2e206ac3c84bbfb69ce9838af83'):
        if cached(source):
            p.error(f'would duplicate declarations from checked {source}')
        target = stem(part, 24)
        lines = original.decode().splitlines(keepends=True)
        end = lines.index('end Reflection\n')
        if not cached(target):
            rewrites[target] = arithmetic_imports([]) + ''.join(
                lines[4:24] + lines[26:46] + lines[end:])
        rewrites[source] = imp(target) + ''.join(lines[:26] + lines[46:])
        continue
    if imp(stem(part, groups[0][0])).encode() in original:
        for lo, _, deps in groups:
            target = stem(part, lo)
            if not cached(target):
                current = output(target).read_text()
                is_import = lambda line: line.startswith(f'import {mod}')
                lines = current.splitlines(keepends=True)
                start = next(i for i, line in enumerate(lines) if not is_import(line))
                rewrites[target] = arithmetic_imports(deps) + ''.join(lines[start:])
        continue
    if cached(source):
        p.error(f'would duplicate declarations from checked {source}')
    if hashlib.sha256(original).hexdigest() != expected:
        p.error(f'unexpected source {source}')
    lines = original.decode().splitlines(keepends=True)
    end = lines.index('end Reflection\n')
    body = lines.copy()
    imports = []
    for lo, hi, deps in groups:
        target = stem(part, lo)
        imports.append(imp(target))
        if not cached(target):
            rewrites[target] = arithmetic_imports(deps) + ''.join(
                lines[1:21] + lines[lo - 1:hi - 1] + lines[end:])
        body[lo - 1:hi - 1] = [''] * (hi - lo)
    rewrites[source] = ''.join(lines[:1] + imports + body[1:])

factor = 'MissingIdealFactorization'
if not cached(factor):
    original = output(factor).read_text()
    old = imp('MissingPart045')
    if original.startswith(old):
        rewrites[factor] = (imp(stem(32, 22)) + imp(stem(45, 24)) + original[len(old):])

for path, text in rewrites.items():
    output(path).write_text(text)

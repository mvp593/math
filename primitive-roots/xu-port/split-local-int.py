#!/usr/bin/env python3
"""Split pinned Xu LocalInt into finite and complex Jacquet import chains."""
import argparse
import hashlib
from pathlib import Path
import re

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('xu', type=Path)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path)
a = p.parse_args()
path = Path('ArtinPrimitiveRoots/Theta/LocalInt.lean')
src = (a.xu / path).read_bytes()
if hashlib.sha256(src).hexdigest() != 'f120550e8349abd00955a0d98239e0c4e4e8cbee08ede9de553287494b6cc608':
    p.error('unexpected LocalInt source')
text = src.decode()
lines = text.splitlines(keepends=True)
ns = 'ArtinPrimitiveRoots.A1.Theta'
mod = 'ArtinPrimitiveRoots.Theta.'
base_imports = ''.join(lines[:16])
base_context = ''.join(lines[16:33])
fin_context = ''.join(lines[33:41])
vector_context = lines[779] + '\n'
option_context = lines[2819] + '\n'
residue_context = 'attribute [local instance] localResidueMaximal localResidueField\n\n'
complex_context = ''.join(lines[9349:9353])
private = re.compile(r'^private ((?:noncomputable )?(?:theorem|def) )([\w.]+)', re.M)
private_roots = {name.split('.')[0] for _, name in private.findall(text)}
name_re = r"[\w.']+"
public = re.compile(r'^(?:theorem|def) (' + name_re + r')', re.M)
renames = re.compile(r"(?<![\w.'])(?:" + '|'.join(sorted(private_roots)) + r")(?![\w'])")
exports = {}
dst = a.overlay / path
dst.parent.mkdir(parents=True, exist_ok=True)


def command_start(i, first):
    # A declaration's immediately preceding doc comment and `set_option … in`
    # belong to that command. Do not leave them at the end of the previous part.
    j = i
    while j > first:
        if lines[j - 1].rstrip().endswith('-/'):
            k = j - 1
            while k >= first and not lines[k].startswith(('/--', '/-!')):
                k -= 1
            if k >= first:
                j = k
                continue
        if lines[j - 1].startswith('set_option ') and lines[j - 1].rstrip().endswith(' in'):
            j -= 1
            continue
        return j
    return j


def simplify_residue_zero_proof(source):
    # Avoid broad simp/unfolding of the residue field equivalence, which
    # searches for unrelated FaithfulSMul instances.
    return source.replace(
        '    have heq := congrArg e hclass\n'
        '    simpa [completionResidueClass, completionResidueCenter, e, M] using heq\n',
        '    apply e.symm.injective\n'
        '    rw [map_zero e.symm]\n'
        '    exact hclass\n',
    )


def emit_chain(branch, first, last, section, mandatory=()):
    # Keep typical parts below 220 lines. Large single declarations remain
    # intact; they can be factored further only if the bounded check needs it.
    declaration = re.compile(r'^(?:private )?(?:noncomputable )?(?:def|theorem) ')
    candidates = {command_start(i, first) for i in range(first, last) if declaration.match(lines[i])}
    stops = [first]
    for i in sorted(candidates | set(mandatory) | {last}):
        if i in mandatory or i - stops[-1] >= 155:
            stops.append(i)
    if stops[-1] != last:
        stops.append(last)
    previous = None
    for n, (lo, hi) in enumerate(zip(stops, stops[1:]), 1):
        part = f'LocalInt{branch}{n:02d}'
        imports = base_imports if previous is None else f'import {mod}{previous}\n\n'
        context = base_context + (fin_context if section == 'LocalInt' else complex_context)
        if section == 'LocalInt':
            context += ''.join(fragment for index, fragment in
                               ((779, vector_context), (2819, option_context), (5474, residue_context)) if index < lo)
        original = simplify_residue_zero_proof(''.join(lines[lo:hi]))
        # The private theorem's simp registration survives importing its part.
        original = original.replace(', localAddChar_apply]', ']')
        for name in public.findall(original):
            exports[name] = (branch, n, part)
        body = private.sub(r'\1\2', original)
        body = renames.sub(lambda m: 'localIntAux_' + m[0], body)
        part_file = path.with_stem(part)
        if a.compiled is None or not (a.compiled / part_file.with_suffix('.olean')).is_file():
            dst.with_stem(part).write_text(imports + context + body + f'\nend {section}\n\nend {ns}\n')
        previous = part
    return previous


# The complex section uses no declarations from the finite section. The
# public umbrella imports both, but most direct consumers need only one.
finitum = emit_chain('Fin', 41, 9347, 'LocalInt', (779, 2819, 5474))
complexum = emit_chain('Complex', 9353, 11132, 'ComplexInt')
dst.write_text(f'import {mod}{finitum}\nimport {mod}{complexum}\n')

# Match exported names in consumers. Ambiguous aliases conservatively retain
# both candidate imports. Preserve the umbrella if there is no explicit use.
short_names = {}
for name in exports:
    short_names.setdefault(name.split('.')[-1], []).append(name)
uses = re.compile(r"(?<![\w'])(?:" + '|'.join(map(re.escape, sorted(short_names, key=len, reverse=True))) + r")(?![\w'])")
import_line = f'import {mod}LocalInt\n'
for src_path in (a.xu / 'ArtinPrimitiveRoots').rglob('*.lean'):
    rel = src_path.relative_to(a.xu)
    if a.compiled is not None and (a.compiled / rel.with_suffix('.olean')).is_file():
        continue
    overlay = a.overlay / rel
    consumer = (overlay if overlay.is_file() else src_path).read_text()
    if rel == Path('ArtinPrimitiveRoots/Theta/Proofs/TH_LOCAL_COEFF/UnitShell.lean'):
        patched = simplify_residue_zero_proof(consumer)
        if patched != consumer:
            overlay.parent.mkdir(parents=True, exist_ok=True)
            overlay.write_text(patched)
            consumer = patched
    if import_line not in consumer:
        continue
    wants = {}
    for token in uses.finditer(consumer):
        for name in short_names[token[0]]:
            branch, n, part = exports[name]
            if branch not in wants or wants[branch][0] < n:
                wants[branch] = (n, part)
    if wants:
        overlay.parent.mkdir(parents=True, exist_ok=True)
        overlay.write_text(consumer.replace(import_line, ''.join(f'import {mod}{part}\n' for _, part in sorted(wants.values())), 1))

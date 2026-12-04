#!/usr/bin/env python3
"""Partition pinned large Xu modules at declaration boundaries, retaining scopes."""
import argparse
import hashlib
from pathlib import Path
import re

SOURCES = {
    'seed-e3': ('Spec/Proofs/SPEC_SMOOTH_SEED/E3.lean',
                'c8560e78cda25c7c38c401aafa621019f2eb248f4a003f8baaea92fa0d020248'),
    'spec-eisenstein-extra': ('Spec/EisensteinExtra.lean',
                              'e25e790872e60c8b0cfa8721dc1555762f9e616252c81570fc801a81f77a5990'),
    'spec-residue-combination': ('Spec/Proofs/SPEC_CUSP/ResidueLinearCombination.lean',
                                 '12dff2d515cb0137a804e190e519fc60946162d879085d46f388e8f4b237add7'),
    'theta-eis': ('Theta/Eis.lean',
                  'a437e7ef5bcf023ee8f1e9530effe1d5313a6443b855c2f11ecaf190ef33c66d'),
    'theta-assemble': ('Theta/Assemble.lean',
                       'abce9da3a798cb648a0f39b307551f9dd71712643e03a9ac6119df60269c2d56'),
    'theta-res': ('Theta/Res.lean',
                  '1ddefb45e6b34cae21598b257f5e32fca8cfa4cb67c4593a9f59892e2cb9536e'),
    'analysis-s': ('Theta/AnalysisS.lean',
                   '06e96cd5c65f2ea1e3ea016134acbec3d4219d9c5c5b007fdd2c061fdbfabcd0'),
    'local-whit': ('Theta/LocalWhit.lean',
                   '536ebb4cbbc457bf989901a347677b880fe6a25fe80303da881e7774d44989a9'),
    'reflection': ('A2/Reflection/Missing.lean',
                   'fd138a270ec4e99c23f02d2f4b2dfa1335c89da296e505a0e5233ace3521f35a'),
    'reflection-nodes': ('A2/Reflection/Nodes.lean',
                         '4053061966553f9b9782a095f6f4760fbdca5bb802d64c2247b60ea11b9c07ab'),
    'a2-poisson': ('A2/Poisson/Missing.lean',
                   '27fbe89cd472307d57ea75eb9d51053d7df610ffb9a003ed0012aa833c7d6844'),
    'a2-zero-free': ('A2/ZeroFree/Missing.lean',
                     '7fe85a1b1546b6aceef7e81acee878dd24293761e99e70cb4b6c2285d3c9d1ef'),
    'a2-zero-free-nodes': ('A2/ZeroFree/Nodes.lean',
                           '864382e0117d151f6cb85b4e0928da175ce39227caa9dff2ec6cccf88ad6f760'),
    'qs-p1-analytic': ('Proofs/qs_p1_p/Analytic.lean',
                       'd30bc5ed9442b3a054027a07644a300a9d47c6acb0a45070b22204c8eccd51f1'),
    'qs-c3-helpers': ('Proofs/qs_c_p/C3Helpers.lean',
                      '6bd36dd7ee2f9cf31d3c2494bc6e7fed0d06d098cb13b13276ecbd9a7beac165'),
    'qs-c3-cancel': ('A2/Proofs/A2-QS-CANCEL/C3.lean',
                     'a259793752e31b2c277b223e1175b2647bde8bd79f5c85c464c8528c8832e99c'),
}
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('xu', type=Path)
p.add_argument('overlay', type=Path)
p.add_argument('source', choices=SOURCES)
p.add_argument('--compiled', type=Path)
a = p.parse_args()
rel, digest = SOURCES[a.source]
path = Path('ArtinPrimitiveRoots') / rel
src = (a.xu / path).read_bytes()
if hashlib.sha256(src).hexdigest() != digest:
    p.error(f'unexpected original {path}')
if a.compiled is not None and (a.compiled / path.with_suffix('.olean')).is_file():
    raise SystemExit(0)
text = src.decode()
lines = text.splitlines(keepends=True)

def fragment(start, end):
    return ''.join(lines[start - 1:end - 1])


def start_of_command(i, lower):
    while i > lower:
        j = i - 1
        if a.source in {'qs-c3-helpers', 'qs-c3-cancel', 'reflection-nodes', 'theta-res'}:
            # Keep command modifiers and docstrings attached across blank lines.
            while j >= lower and not lines[j - 1].strip():
                j -= 1
        if j < lower:
            return i
        prev = lines[j - 1]
        if prev.rstrip().endswith('-/'):
            while j >= lower and not lines[j - 1].startswith(('/--', '/-!')):
                j -= 1
            if j >= lower:
                i = j
                continue
        if prev.startswith('@[') or (prev.startswith(('set_option ', 'open ', 'include ', 'omit '))
                                      and prev.rstrip().endswith(' in')):
            i -= 1
            continue
        return i
    return i


first_header = None
if a.source == 'seed-e3':
    imports = fragment(1, 7).replace('import ArtinPrimitiveRoots.Spec.Energy\n',
                                     'import ArtinPrimitiveRoots.Spec.EnergyPart17\n', 1)
    header = fragment(7, 19)
    regions = [(19, 5212, '', '', [(2716, fragment(2714, 2716))])]
elif a.source == 'spec-eisenstein-extra':
    imports, header = fragment(1, 8), fragment(8, 22)
    regions = [(22, 3028, '', '', [(2486, fragment(2485, 2486))])]
elif a.source == 'spec-residue-combination':
    imports, header = fragment(1, 6), fragment(6, 20)
    regions = [(start, end, '', '', []) for start, end in
               [(20, 445), (445, 499), (499, 521), (521, 646), (646, 828)]]
    regions.append((828, 3225, '', '', [(1213, 'attribute [local instance] c3LogSpaceAddGroup\n')]))
elif a.source == 'theta-eis':
    imports, header = fragment(1, 29), fragment(29, 47)
    if (a.overlay / 'ArtinPrimitiveRoots/Spec/MainCore.lean').is_file():
        imports = imports.replace('import ArtinPrimitiveRoots.Spec.Main\n',
                                  'import ArtinPrimitiveRoots.Spec.MainCore\n', 1)
    regions = [(47, 7098, '', 'end Eis\n', [])]
elif a.source == 'theta-assemble':
    # The exterior arithmetic is independent of the analytic theta construction.
    imports = fragment(1, 6) + '\n'
    first_header = fragment(30, 57)
    header = (fragment(30, 44) + fragment(47, 57)
              + 'attribute [local instance] thetaExterior_residue_maximal thetaExterior_residue_field\n\n')
    regions = [(220, 2780, '', 'end Assemble\n', [])]
elif a.source == 'theta-res':
    imports = fragment(2, 5) + fragment(55, 56) + 'import ArtinPrimitiveRoots.Theta.Eis\n\n'
    header = fragment(65, 87)
    continuation_start = start_of_command(439, 87)
    regions = [(87, continuation_start, '', 'end Res\n', []),
               (continuation_start, 1331, '', 'end Res\n', [])]
elif a.source == 'analysis-s':
    imports, header = fragment(1, 30), fragment(30, 52)
    regions = [(52, 2080, '', 'end AnalysisS\n', [])]
elif a.source == 'local-whit':
    imports = fragment(1, 9)
    # Use the checking overlay if split-local-int.py has narrowed this import.
    previously = a.overlay / path.with_stem('LocalWhitPart001')
    if not previously.is_file():
        previously = a.overlay / path
    if previously.is_file():
        narrowed = re.findall(r'^import ArtinPrimitiveRoots\.Theta\.LocalInt(?:Fin|Complex)\d+\n',
                              previously.read_text(), re.M)
        if narrowed:
            imports = imports.replace('import ArtinPrimitiveRoots.Theta.LocalInt\n', ''.join(narrowed), 1)
    header = fragment(9, 31)
    regions = [(start, end, '', 'end LocalWhit\n', [])
               for start, end in [(31, 2024), (2024, 2060), (2060, 3630)]]
elif a.source == 'a2-poisson':
    # The tactic is global and is declared only in the first part. Re-seed
    # Lean's imported proof cache in every part, as in the original module.
    imports, first_header = fragment(1, 85), fragment(85, 93)
    postponed = []
    # Attach the probe and Euler product imports at their first use even
    # when part 001 is cached: its narrow artifact doesn't include them.
    for first_use, deps in [(2047, fragment(23, 52)), (8714, fragment(2, 8)),
                            (10420, fragment(8, 21))]:
        assert deps in imports
        imports = imports.replace(deps, '', 1)
        postponed.append((first_use, deps))
    reflection = Path('ArtinPrimitiveRoots/A2/Reflection/MissingPart005')
    if (a.overlay / reflection.with_suffix('.lean')).is_file():
        full = 'import ArtinPrimitiveRoots.A2.Reflection.Missing\n'
        if (a.overlay / reflection.with_stem('MissingPrimeNorm').with_suffix('.lean')).is_file():
            imports = imports.replace(full, 'import ArtinPrimitiveRoots.A2.Reflection.MissingPart005\n', 1)
            postponed.append((8420, 'import ArtinPrimitiveRoots.A2.Reflection.MissingPrimeNorm\n'))
        else:
            imports = imports.replace(full, 'import ArtinPrimitiveRoots.A2.Reflection.MissingPart030\n', 1)
    header = fragment(62, 72) + first_header
    weights = Path('ArtinPrimitiveRoots/A2/Proofs/A2_WEIGHTS/ExistAt0031.lean')
    weights_split = ((a.overlay / weights).is_file() or a.compiled is not None
                     and (a.compiled / weights.with_suffix('.olean')).is_file())
    private_weights_macro = fragment(610, 619)
    public_weights_macro = ('local macro "po_weights_sol_private% " id:ident : term =>\n'
        '  pure (Lean.mkIdent (`ArtinPrimitiveRoots.Proofs.a2_weights_p ++ id.getId))\n')
    correction = path.with_stem('MissingEulerCorrection')
    poisson_probe = path.with_stem('MissingProbeLow')
    separate_probe = ((a.overlay / reflection.with_stem('MissingPart097').with_suffix('.lean')).is_file()
                      and (a.compiled is None or (a.overlay / poisson_probe).is_file() or not
                           (a.compiled / path.with_stem('MissingPart011').with_suffix('.olean')).is_file()))
    poisson_definitions = path.with_stem('MissingIntegralDefinitions')
    extract_poisson_defs = (a.compiled is None or
        not any((a.compiled / path.with_stem(f'MissingPart{i:03}').with_suffix('.olean')).is_file()
                for i in (17, 18, 35)) or
        (a.compiled / poisson_definitions.with_suffix('.olean')).is_file())
    poisson_def_ranges = {17: (4352, 4357), 18: (4666, 4669), 35: (10498, 10499)}
    extract_correction = (a.compiled is None or not
        (a.compiled / path.with_stem('MissingPart043').with_suffix('.olean')).is_file()
        or (a.compiled / correction.with_suffix('.olean')).is_file())
    regions = [
        (101, 4671, fragment(93, 101), 'end Poisson\n',
         [(619, fragment(610, 619)), (4339, fragment(4338, 4339))]),
        (4681, 11874, fragment(4674, 4681), 'end PoissonSupplementary\n',
         [(10498, fragment(10497, 10498)), (10521, fragment(10520, 10521))]),
        (11885, 12173, fragment(11876, 11885), 'end FinalPoissonClauses\n', []),
        (12182, 12222, fragment(12174, 12182), 'end CanonicalEulerObject\n', []),
    ]
elif a.source == 'a2-zero-free':
    imports, header = fragment(1, 19), fragment(19, 32)
    height = Path('ArtinPrimitiveRoots/A2/Proofs/A2_ROWS/HeightConvolution.lean')
    if a.compiled is None or not (a.compiled / height.with_suffix('.olean')).is_file():
        original = (a.xu / height).read_text()
        old = 'import ArtinPrimitiveRoots.A2.Poisson.Missing\n'
        assert old in original
        # This is a real integral estimate; it uses no Poisson declarations.
        out = a.overlay / height
        out.parent.mkdir(parents=True, exist_ok=True)
        original = original.replace(old, 'import Mathlib.MeasureTheory.Group.Integral\n', 1)
        # With the narrow import list, prove continuity at the nonzero base
        # explicitly instead of relying on Poisson's fun_prop registrations.
        old_proof = "    refine Integrable.mono' hgauss ?_ ?_\n    · fun_prop\n"
        assert old_proof in original
        out.write_text(original.replace(old_proof, """    refine Integrable.mono' hgauss ?_ ?_
    · apply Continuous.aestronglyMeasurable
      refine (Real.continuous_exp.comp (((continuous_const.add continuous_id).pow 2).neg)).mul ?_
      apply continuous_iff_continuousAt.mpr
      intro v
      exact (Real.continuousAt_rpow_const _ _ (Or.inl (by positivity))).comp
        ((continuous_const.add continuous_abs).continuousAt (x := v))
""", 1))
    poisson = path.parent.parent / 'Poisson/MissingPart035.lean'
    correction = poisson.with_stem('MissingEulerCorrection')
    narrow_poisson = ((a.overlay / poisson).is_file() and ((a.overlay / correction).is_file()
        or a.compiled is not None and (a.compiled / correction.with_suffix('.olean')).is_file()))
    poisson_defs = poisson.with_stem('MissingIntegralDefinitions')
    early_poisson_defs = narrow_poisson and (a.overlay / poisson_defs).is_file()
    if narrow_poisson:
        poisson_imports = ('import ArtinPrimitiveRoots.A2.Poisson.MissingPart004\n'
                           'import ArtinPrimitiveRoots.A2.Poisson.MissingIntegralDefinitions\n'
                           if early_poisson_defs else
                           'import ArtinPrimitiveRoots.A2.Poisson.MissingPart018\n'
                           'import ArtinPrimitiveRoots.A2.Poisson.MissingPart035\n')
        imports = imports.replace('import ArtinPrimitiveRoots.A2.Poisson.Missing\n',
                                  poisson_imports, 1)
    # Keep the incomplete Euler-factor dictionary and its consumer data
    # independent of the much longer analytic row estimates.
    def zero_free_cached(part):
        return (a.compiled is not None and
                (a.compiled / path.with_stem(part).with_suffix('.olean')).is_file())

    early_data = (not zero_free_cached('MissingPart001') or zero_free_cached('MissingDensityData'))
    early_factors = (not any(zero_free_cached(f'MissingPart{i:03}') for i in (26, 27))
                     or zero_free_cached('MissingEulerFactors'))
    early_dictionary = early_factors and not zero_free_cached('MissingPart047')
    lseries = Path('ArtinPrimitiveRoots/A2/Proofs/A2_PRINCIPAL_INPUTS/LSeries.lean')
    if a.compiled is None or not (a.compiled / lseries.with_suffix('.olean')).is_file():
        original = (a.xu / lseries).read_text()
        old = 'import ArtinPrimitiveRoots.A2.ZeroFree.Missing\n'
        assert original.startswith(old)
        out = a.overlay / lseries
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text('import ArtinPrimitiveRoots.A2.Interface\n' + original[len(old):])
    density = fragment(11624, 11628)
    regions = [
        (41, 11579, fragment(32, 41), 'end ZeroFree\n',
         [(6575, fragment(6574, 6575)), (9541, fragment(9540, 9541))]),
        (11589, 11620, fragment(11581, 11589), 'end ZeroFreeSupplement\n', []),
        (11628, 11652, density, 'end DensityCoherence\n', []),
        (11655, 12371, density + fragment(11652, 11655),
         'end A2DeletionProofs\nend DensityCoherence\n', []),
        (12373, 12475, density, 'end DensityCoherence\n', []),
        (12483, 12525, fragment(12479, 12483), 'end FrequencyRowCoherence\n', []),
    ]
elif a.source == 'qs-p1-analytic':
    imports, header = fragment(1, 7), fragment(7, 31)
    regions = [(31, 4241, '', '', [])]
elif a.source == 'qs-c3-cancel':
    imports, header = fragment(1, 20), fragment(20, 55)
    regions = [(55, 1757, '', '', []), (1757, 2616, '', '', [])]
elif a.source == 'qs-c3-helpers':
    imports, header = fragment(1, 4), fragment(4, 22)
    first_header = fragment(4, 24)  # includes the first declaration's docstring
    regions = [(24, 2383, '', '', []), (2388, 2624, '', '', [])]
elif a.source == 'a2-zero-free-nodes':
    imports, header = fragment(1, 17), fragment(17, 35)
    open_state = fragment(2459, 2460) + fragment(2642, 2645)
    regions = [
        (35, 470, '', '', []),
        (477, 660, fragment(470, 477), 'end Proofs.A2Z1\n', []),
        (661, 3173, '', '', [(2460, fragment(2459, 2460)), (2645, fragment(2642, 2645))]),
        (3177, 3341, open_state + fragment(3173, 3177), 'end Proofs.A2Z1\n', []),
        (3342, 4172, open_state, '', []),
    ]
elif a.source == 'reflection-nodes':
    qbasic = a.overlay / 'ArtinPrimitiveRoots/A2/QuadraticSieveBasics.lean'
    assert qbasic.is_file(), 'generate QuadraticSieveBasics before splitting Reflection.Nodes'
    narrow_start = start_of_command(2896, 27)
    narrow_end = start_of_command(3062, narrow_start + 1)
    imports = (fragment(1, 11).replace('import ArtinPrimitiveRoots.A2.QuadraticSieve\n',
                                      'import ArtinPrimitiveRoots.A2.QuadraticSieveBasics\n')
               .replace('import ArtinPrimitiveRoots.A2.ZeroFree.Nodes\n',
                        'import ArtinPrimitiveRoots.A2.ZeroFree.NodesPart001\n'))
    header = fragment(11, 27)
    regions = [(27, narrow_start, '', '', []), (narrow_end, 3735, '', '', [])]
else:
    imports, header = fragment(1, 31), fragment(31, 42)
    narrow_assemble = (a.overlay / 'ArtinPrimitiveRoots/Theta/AssembleAnalytic.lean').is_file()
    if narrow_assemble:
        imports = imports.replace('import ArtinPrimitiveRoots.Theta.Assemble\n', '', 1)
        imports = imports.replace('import ArtinPrimitiveRoots.A1.ThetaInterfaceMain\n', '', 1)
        exterior_import = next(line for line in
            (a.overlay / 'ArtinPrimitiveRoots/Theta/Assemble.lean').read_text().splitlines(keepends=True)
            if line.startswith('import ArtinPrimitiveRoots.Theta.AssembleExterior'))
    factor = Path('ArtinPrimitiveRoots/Proofs/th_factor_b/Analytic.olean')
    if ((a.compiled is None or not (a.compiled / factor).is_file())
            and (a.overlay / factor.with_stem('UnitPart').with_suffix('.lean')).is_file()):
        # Do not mix a split lemma with its already compiled unsplit copy.
        imports = imports.replace('import ArtinPrimitiveRoots.Proofs.th_factor_b.Analytic\n',
                                  'import ArtinPrimitiveRoots.Proofs.th_factor_b.UnitPart\n', 1)
    if (a.overlay / 'ArtinPrimitiveRoots/A2/ZeroFree/NodesPart003.lean').is_file():
        # Reflection uses the early ideal-divisor estimate, not the later
        # reciprocal and zero-detector estimates.
        imports = imports.replace('import ArtinPrimitiveRoots.A2.ZeroFree.Nodes\n',
                                  'import ArtinPrimitiveRoots.A2.ZeroFree.NodesPart003\n', 1)
    extract_generators = (a.compiled is None or not
        (a.compiled / path.with_stem('MissingPart015').with_suffix('.olean')).is_file()
        or (a.compiled / path.with_stem('MissingGenerators').with_suffix('.olean')).is_file())
    extract_norm = (a.compiled is None or not
        (a.compiled / path.with_stem('MissingPart030').with_suffix('.olean')).is_file()
        or (a.compiled / path.with_stem('MissingPrimeNorm').with_suffix('.olean')).is_file())
    extract_factorization = (a.compiled is None or not
        (a.compiled / path.with_stem('MissingPart084').with_suffix('.olean')).is_file()
        or (a.compiled / path.with_stem('MissingIdealFactorization').with_suffix('.olean')).is_file())
    regions = [(42, 294, '', '', [])]
    spans = [(294, 17822), (17824, 21813), (21814, 24239), (24240, 24320),
             (24327, 24683), (24685, 24823), (24825, 25545)]
    for first, last in spans:
        state = []
        if first == 294:
            state = [(576, 'attribute [local instance] rfResidueMaximal rfResidueField\n'),
                     (10289, fragment(10288, 10289)),
                     (10293, fragment(10292, 10293))]
        elif first == 17824:
            state = [(20554, fragment(20553, 20554)), (21445, fragment(21444, 21445))]
        assert lines[last - 1].split()[0] == 'end'
        regions.append((first + 7, last, fragment(first, first + 7), lines[last - 1], state))

namespace_close = next(i for i in range(len(lines) - 1, -1, -1)
                       if lines[i].startswith('end ArtinPrimitiveRoots.'))
namespace_end = ''.join(lines[namespace_close:])
private = re.compile(r'^(?:(@\[[^\n]*?\]\s+))?private '
                     r'((?:noncomputable )?(?:lemma|theorem|def|abbrev|structure|instance) )([\w.\']+)', re.M)
roots = {name.split('.')[0] for _, _, name in private.findall(text)}
names = '|'.join(map(re.escape, sorted(roots)))
namespace = lines[namespace_close].removeprefix('end ').strip()
tokens = re.compile(r"(?<![\w.'])(?:" + names + r")(?![\w'])")
qualified = re.compile(r"(?<![\w'])(" + re.escape(namespace) + r"\.)(" + names + r")(?![\w'])")
prefix = {'seed-e3': 'seedAux_', 'spec-eisenstein-extra': 'specEisAux_',
          'spec-residue-combination': 'specResidueAux_',
          'theta-eis': 'eisAux_', 'theta-assemble': 'assembleAux_', 'theta-res': 'resAux_',
          'analysis-s': 'analysisSAux_',
          'local-whit': 'localWhitAux_', 'reflection': 'reflectionAux_',
          'reflection-nodes': 'reflectionNodeAux_',
          'a2-poisson': 'poissonAux_', 'a2-zero-free': 'zeroFreeAux_',
          'a2-zero-free-nodes': 'zeroFreeNodeAux_', 'qs-p1-analytic': 'qsP1Aux_',
          'qs-c3-helpers': 'qsC3Aux_', 'qs-c3-cancel': 'qsC3CancelAux_'}[a.source]
decl = re.compile(r'^(?:@\[[^\n]*?\] )?(?:private )?(?:noncomputable )?'
                  r'(?:def|lemma|theorem|abbrev|structure|instance|inductive) ')
mod = '.'.join(f'«{atom}»' if '-' in atom else atom for atom in path.parent.parts) + '.'
dst = a.overlay / path
dst.parent.mkdir(parents=True, exist_ok=True)
previous = None
n = 0
narrow_prefix = None
part_stem = 'AssembleExterior' if a.source == 'theta-assemble' else dst.stem
for lo, hi, context, close, states in regions:
    if a.source == 'reflection-nodes' and lo == narrow_end:
        narrow_prefix = previous
    possible = sorted({start_of_command(i, lo) for i in range(lo, hi) if decl.match(lines[i - 1])})
    cuts = [lo]
    for i in possible:
        if i - cuts[-1] >= 175:
            cuts.append(i)
    cuts.append(hi)
    for first, last in zip(cuts, cuts[1:]):
        n += 1
        part = f'{part_stem}Part{n:03d}'
        head = (imports + (first_header or header) if previous is None
                else f'import {mod}{previous}\n\n' + header)
        if a.source == 'reflection-nodes' and first <= 432 < last:
            head = 'import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-NARROW».Integralize\n' + head
        if a.source == 'a2-poisson':
            # The one-prime local arithmetic is independent of Mellin
            # inversion. Rejoin the proof streams at their first use.
            if n == 10 and separate_probe:
                head = 'import ArtinPrimitiveRoots.A2.Reflection.MissingPart097\n' + head
            if n == 11 and separate_probe:
                head = f'import {mod}MissingPart009\n\n' + header
            if n == 19:
                head = f'import {mod}MissingPart006\n\n' + header
            for user, dep in [(26, 11), (27, 12), (36, 18)]:
                if n == user:
                    head = f'import {mod}MissingPart{dep:03d}\n' + head
            head = ''.join(deps for first_use, deps in postponed if first <= first_use < last) + head
            if extract_correction and first == 12182:
                head = f'import {mod}MissingEulerCorrection\n' + head
            if extract_poisson_defs and n in poisson_def_ranges:
                head = f'import {mod}MissingIntegralDefinitions\n' + head
        if a.source == 'a2-zero-free':
            # Independent principal, small-row, and contour estimates meet
            # only when their respective bounds are combined.
            row_deps = {9: (6,), 10: (8, 9), 11: (8,), 12: (8,), 15: (3,),
                        16: (13, 15), 18: (14, 16), 20: (13, 15), 21: (9, 20),
                        22: (10, 18, 21), 23: (17, 19, 22), 25: (10, 11),
                        38: (1,), 39: (32, 38), 40: (25, 39), 41: (37, 40),
                        42: (28, 38), 43: (32, 42), 45: (24, 41, 44)}
            if n in row_deps:
                head = ''.join(f'import {mod}MissingPart{p:03d}\n' for p in row_deps[n]) + '\n' + header
            if early_poisson_defs and n in (4, 29):
                head = 'import ArtinPrimitiveRoots.A2.Poisson.MissingPart035\n' + head
            # The vertical estimates in 026–035 only need the common definitions
            # in 001; resume importing the small-row estimates at their first use.
            if n == 26:
                head = f'import {mod}MissingPart001\n\n' + header
            if n == 36:
                head = f'import {mod}MissingPart025\n' + head
            if n == 45 and (a.overlay / path.parent.parent / 'Poisson/MissingProbeLow.lean').is_file():
                head = 'import ArtinPrimitiveRoots.A2.Poisson.MissingProbeLow\n' + head
            if narrow_poisson:
                for first_use, dep in [(10522, 'MissingEulerCorrection'), (11263, 'MissingPart041')]:
                    if first <= first_use < last:
                        head = f'import ArtinPrimitiveRoots.A2.Poisson.{dep}\n' + head
            if early_data and n in (1, 51, 52):
                head = f'import {mod}MissingDensityData\n' + head
            if early_factors and n in (26, 27, 38, 49, 51):
                head = f'import {mod}MissingEulerFactors\n' + head
            if early_dictionary:
                if n == 47:
                    head = 'import ArtinPrimitiveRoots.A2.Interface\n\n' + header
                if n == 48:
                    head = 'import ArtinPrimitiveRoots.Hecke.Dictionary\n' + head
                if n == 49:
                    head = ('import ArtinPrimitiveRoots.Hecke.Elementary.EulerProduct.Analytic\n'
                            'import ArtinPrimitiveRoots.Hecke.Theta.IdealNormSummability\n' + head)
            if n == 52:
                head = 'import ArtinPrimitiveRoots.A2.Proofs.A2_ZERO_DETECT.DensityCore\n' + head
                if not early_data:
                    head = f'import {mod}MissingPart001\n' + head
            if n == 53:
                head = f'import {mod}MissingPart046\n' + head
        if a.source == 'theta-res' and first == continuation_start:
            head = fragment(1, 64) + head
        if a.source == 'reflection' and narrow_assemble and first <= 4945 < last:
            head = exterior_import + head
        if (a.source == 'reflection' and first <= 22053 < last
                and (dst.parent / 'NodesNarrowSieve.lean').is_file()):
            head = f'import {mod}NodesNarrowSieve\n{head}'
        state = ''.join(s for at, s in states if first >= at)
        original = fragment(first, last)
        if a.source == 'a2-zero-free':
            if early_data and n == 1:
                assert first == 41 and last >= 62
                original = fragment(62, last)
            elif early_factors and n == 26:
                assert first <= 6721 < 6747 <= last
                original = fragment(first, 6721) + fragment(6747, last)
            elif early_factors and n == 27:
                assert first <= 6789 < 6805 <= last
                original = fragment(first, 6789) + fragment(6805, last)
        if a.source == 'a2-poisson':
            if weights_split:
                original = original.replace(private_weights_macro, public_weights_macro)
                state = state.replace(private_weights_macro, public_weights_macro)
            if extract_correction and first == 12182:
                original = fragment(12188, last)
            if extract_poisson_defs and n in poisson_def_ranges:
                lo_def, hi_def = poisson_def_ranges[n]
                assert first <= lo_def < hi_def <= last
                original = fragment(first, lo_def) + fragment(hi_def, last)
        if a.source == 'reflection' and narrow_assemble and first == 42:
            # Reflection estimates take a setup as an input. Its existence
            # is needed at the endpoint, not by the quantitative estimates.
            assert last == 294
            original = fragment(first, 143)
        if a.source == 'reflection' and extract_generators and first <= 4311 < last:
            assert last >= 4324
            head = f'import {mod}MissingGenerators\n' + head
            original = fragment(first, 4311) + fragment(4324, last)
        if a.source == 'reflection' and extract_norm and first <= 8532 < last:
            assert last >= 8536
            head = f'import {mod}MissingPrimeNorm\n' + head
            original = fragment(first, 8532) + fragment(8536, last)
        if a.source == 'reflection' and extract_factorization and first == 21821:
            # Keep the local ideal factorization usable without completing
            # the later analytic reflection estimates.
            head = f'import {mod}MissingIdealFactorization\n' + head
            original = fragment(21844, last)
        body = private.sub(r'\1\2\3', original)
        if a.source == 'spec-residue-combination':
            # The unused generated SizeOf and injectivity machinery expands
            # dependent L²/energy fields and exhausts the wall-clock budget.
            body = re.sub(r'^structure C3(?:SpectralSetup|CuspData)\b',
                          r'set_option genSizeOf false in\nset_option genInjectivity false in\n\g<0>',
                          body, flags=re.M)
        if roots:
            body = qualified.sub(lambda m: m[1] + prefix + m[2], body)
            body = tokens.sub(lambda m: prefix + m[0], body)
        if a.source == 'a2-poisson' and n == 11 and separate_probe:
            marker = '/-- `prop:probe-low`'
            before, probe = body.split(marker, 1)
            probe, norms = probe.split('set_option maxHeartbeats 10000000 in\n', 1)
            if a.compiled is None or not (a.compiled / poisson_probe.with_suffix('.olean')).is_file():
                (a.overlay / poisson_probe).write_text(
                    f'import {mod}MissingPart010\n\n' + header + context + state
                    + marker + probe + '\n' + close + '\n' + namespace_end)
            body = before + 'set_option maxHeartbeats 10000000 in\n' + norms
        part_file = path.with_stem(part)
        if a.compiled is None or not (a.compiled / part_file.with_suffix('.olean')).is_file():
            dst.with_stem(part).write_text(head + context + state + body + '\n' + close + '\n' + namespace_end)
        previous = part

wrapper = f'import {mod}{previous}\n'
if a.source == 'a2-poisson' and separate_probe:
    wrapper += f'import {mod}MissingProbeLow\n'
if a.source == 'a2-poisson' and extract_poisson_defs and (a.compiled is None or not
        (a.compiled / poisson_definitions.with_suffix('.olean')).is_file()):
    (a.overlay / poisson_definitions).write_text(f'import {mod}MissingPart001\n\n' + header
        + fragment(93, 101) + fragment(*poisson_def_ranges[17]) + fragment(*poisson_def_ranges[18])
        + 'end Poisson\n\n' + fragment(4674, 4681) + fragment(10497, 10499)
        + 'end PoissonSupplementary\n\n' + namespace_end)
if a.source == 'a2-poisson' and extract_correction:
    out = a.overlay / correction
    if a.compiled is None or not (a.compiled / correction.with_suffix('.olean')).is_file():
        out.write_text(fragment(1, 2) + fragment(21, 22) + '\n' + header
                       + fragment(12174, 12188) + 'end CanonicalEulerObject\n\n' + namespace_end)
if a.source == 'a2-zero-free':
    def write_zero_free_api(stem, context, body):
        if not zero_free_cached(stem):
            (a.overlay / path.with_stem(stem)).write_text(
                'import ArtinPrimitiveRoots.A2.Interface\n\n' + header + context + body
                + '\n' + namespace_end)

    if early_data:
        write_zero_free_api('MissingDensityData',
            'variable {D : FieldData F} {S : SData F CE condη}\n'
            'variable (η : HeckeChar F) (U : FrequencyData S D η) (HA : HeckeAnalysis F)\n',
            fragment(41, 62))
    if early_factors:
        helpers = private.sub(r'\1\2\3', fragment(6721, 6747) + fragment(6789, 6805))
        helpers = tokens.sub(lambda m: prefix + m[0], qualified.sub(lambda m: m[1] + prefix + m[2], helpers))
        write_zero_free_api('MissingEulerFactors', 'variable {S : SData F CE condη}\n', helpers)
    if narrow_poisson:
        wrapper = 'import ArtinPrimitiveRoots.A2.Poisson.Missing\n' + wrapper
if a.source == 'reflection-nodes':
    assert narrow_prefix
    narrow = path.with_stem('NodesNarrowSieve')
    if a.compiled is None or not (a.compiled / narrow.with_suffix('.olean')).is_file():
        body = fragment(narrow_start, narrow_end)
        body = qualified.sub(lambda m: m[1] + prefix + m[2], body)
        body = tokens.sub(lambda m: prefix + m[0], body)
        (a.overlay / narrow).write_text(f'import {mod}{narrow_prefix}\n' +
            ('import ArtinPrimitiveRoots.A2.QuadraticSieveNarrow\n\n'
             if (a.overlay / 'ArtinPrimitiveRoots/A2/QuadraticSieveNarrow.lean').is_file()
             else 'import ArtinPrimitiveRoots.A2.QuadraticSieve\n\n') + header + body + namespace_end)
    core = path.with_stem('NodesCore')
    if a.compiled is None or not (a.compiled / core.with_suffix('.olean')).is_file():
        (a.overlay / core).write_text(wrapper)
    wrapper = f'import {mod}NodesCore\nimport {mod}NodesNarrowSieve\n'
    consumers = ['A2/Interface.lean', 'A2/Proofs/A2_PRODUCERS/Reflection.lean',
                 'A2/Proofs/A2_PRODUCERS/Sheet.lean', 'A2/Proofs/A2_RF_FORWARD/MaskTau.lean',
                 'A2/Proofs/A2_RF_FORWARD/PrimeGauss.lean']
    for rel in consumers:
        consumer = path.parents[2] / rel
        if a.compiled is None or not (a.compiled / consumer.with_suffix('.olean')).is_file():
            out = a.overlay / consumer
            source = (out if out.is_file() else a.xu / consumer).read_text()
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_text(source.replace(f'import {mod}Nodes\n', f'import {mod}NodesCore\n', 1))
if a.source == 'theta-assemble':
    analytic = path.with_stem('AssembleAnalytic')
    if a.compiled is None or not (a.compiled / analytic.with_suffix('.olean')).is_file():
        (a.overlay / analytic).write_text(fragment(1, 44) + fragment(47, 220)
                                          + 'end Assemble\n\n' + namespace_end)
    wrapper = f'import {mod}AssembleAnalytic\n{wrapper}'
    consumer = path.parents[1] / 'A1' / 'ThetaInterfaceMain.lean'
    if a.compiled is None or not (a.compiled / consumer.with_suffix('.olean')).is_file():
        out = a.overlay / consumer
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text((a.xu / consumer).read_text().replace(
            f'import {mod}Assemble\n', f'import {mod}AssembleAnalytic\n', 1))
dst.write_text(wrapper)

if a.source == 'a2-zero-free-nodes':
    a2 = path.parents[1]
    for rel, cutoff in {'Reflection/Nodes.lean': 1,
                        'Proofs/A2-QS-MATRIX/M1.lean': 3}.items():
        consumer = a2 / rel
        if a.compiled is not None and (a.compiled / consumer.with_suffix('.olean')).is_file():
            continue
        out = a.overlay / consumer
        source = (out if out.is_file() else a.xu / consumer).read_text()
        updated = source.replace(f'import {mod}Nodes\n', f'import {mod}NodesPart{cutoff:03d}\n', 1)
        if updated != source:
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_text(updated)

if a.source == 'reflection':
    # These earlier consumers use only the named setup and generator API.
    # Do not serialize them behind the expensive final reflection proof.
    proofs = path.parents[2] / 'A2' / 'Proofs'
    if narrow_assemble:
        setup = path.with_stem('MissingSetup')
        if a.compiled is None or not (a.compiled / setup.with_suffix('.olean')).is_file():
            body = fragment(143, 294)
            body = qualified.sub(lambda m: m[1] + prefix + m[2], body)
            body = tokens.sub(lambda m: prefix + m[0], body)
            (a.overlay / setup).write_text(f'import {mod}MissingPart001\n'
                'import ArtinPrimitiveRoots.A1.ThetaInterfaceMain\n\n' + header + body + namespace_end)
        dst.write_text(f'import {mod}MissingSetup\n' + wrapper)
    gen = path.with_stem('MissingGenerators')
    if extract_generators and (a.compiled is None or not (a.compiled / gen.with_suffix('.olean')).is_file()):
        (a.overlay / gen).write_text(f'import {mod}MissingPart002\n\n'
            + header + fragment(294, 301) + fragment(4311, 4324) + 'end Reflection\n\n' + namespace_end)
    gen_api = 'MissingGenerators' if extract_generators else 'MissingPart015'
    cuts = {
        'A2_WEIGHTS/Finite.lean': 'MissingPart001',
        'A2_WEIGHTS/Complex.lean': 'MissingPart001',
        'A2_WEIGHTS/Exist.lean': 'MissingPart001',
        'A2_RF_MOMENT/Angular.lean': 'MissingPart001',
        'A2_RF_MOMENT/Generator.lean': gen_api,
        'A2_EULER/Definitions.lean': gen_api,
        'A2_PROBE/Lead/Defs.lean': gen_api,
    }
    for rel, cutoff in cuts.items():
        consumer = proofs / rel
        if a.compiled is not None and (a.compiled / consumer.with_suffix('.olean')).is_file():
            continue
        out = a.overlay / consumer
        source = (out if out.is_file() else a.xu / consumer).read_text()
        updated = re.sub(r'^import ' + re.escape(mod) + r'Missing(?:Part\d+|Generators)?\n',
                         f'import {mod}{cutoff}\n', source, count=1, flags=re.M)
        if updated != source:
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_text(updated)

    norm = path.with_stem('MissingPrimeNorm')
    if extract_norm and (a.compiled is None or not (a.compiled / norm.with_suffix('.olean')).is_file()):
        (a.overlay / norm).write_text('import ArtinPrimitiveRoots.A2.Interface\n\n'
            + header + fragment(8532, 8536) + namespace_end)
    norm_api = 'MissingPrimeNorm' if extract_norm else 'MissingPart030'
    for original in (a.xu / proofs / 'A2_EULER').rglob('*.lean'):
        consumer = original.relative_to(a.xu)
        if a.compiled is not None and (a.compiled / consumer.with_suffix('.olean')).is_file():
            continue
        out = a.overlay / consumer
        source = (out if out.is_file() else original).read_text()
        required = f'import {mod}{norm_api}\n'
        if 'qI_prime_gt_one' in source and required not in source:
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_text(required + source)

    factorization = path.with_stem('MissingIdealFactorization')
    if extract_factorization and (a.compiled is None or not (a.compiled / factorization.with_suffix('.olean')).is_file()):
        body = private.sub(r'\1\2\3', fragment(21821, 21844))
        body = qualified.sub(lambda m: m[1] + prefix + m[2], body)
        body = tokens.sub(lambda m: prefix + m[0], body)
        (a.overlay / factorization).write_text(f'import {mod}MissingPart045\n\n'
            + header + fragment(21814, 21821) + body + 'end FinalSourceClauses\n\n' + namespace_end)

    # This consumer names four original private constants via Lean Name
    # construction. Import the part exposing them and use normal identifiers.
    consumer = proofs / 'A2_EULER/Parts/e_c/PrimeInfrastructure.lean'
    if a.compiled is None or not (a.compiled / consumer.with_suffix('.olean')).is_file():
        source = (a.xu / consumer).read_text()
        source, removed = re.subn(r'^local macro "reflection% .*\n  pure .*\n    .*\n', '', source, flags=re.M)
        source, replaced = re.subn(r'\breflection% (\w+)', r'ArtinPrimitiveRoots.A2.reflectionAux_\1', source)
        assert removed == 1 and replaced == 5, 'unexpected PrimeInfrastructure source'
        out = a.overlay / consumer
        out.parent.mkdir(parents=True, exist_ok=True)
        factorization_api = 'MissingIdealFactorization' if extract_factorization else 'MissingPart084'
        out.write_text(f'import {mod}{factorization_api}\n' + source)

#!/usr/bin/env python3
"""Connect the archived Euler consumers to the split Reflection declarations."""
import argparse
import re
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('archive', type=Path)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path)
a = p.parse_args()
root = Path('ArtinPrimitiveRoots/A2/Proofs/A2_EULER/Parts/e_c')
providers = {
    'rf_isGen_extPow': 'MissingArithmetic040At0024',
    'rf_local_primeGen_valuation': 'MissingPart021',
    'rf_primeGen_globalVal_one_of_ne': 'MissingArithmetic043At0092',
    'rf_isGen_extMul': 'MissingArithmetic040At0044',
    'rf_chi_argument_zpow': 'MissingArithmetic041At0146',
    'rf_isGen_one': 'MissingArithmetic042At0124',
    'rf_allowed_one': 'MissingArithmetic042At0124',
}
macro = r'^local macro "reflection% .*\n  pure .*\n    .*\n'
uses = r'\breflection% (rf_\w+)'
for stem in ('LocalPhases', 'UnitQuotients', 'LocalSubstitution',
             'GeneratorCharacters', 'FrequencyFactors'):
    path = root / (stem + '.lean')
    if a.compiled is not None and (a.compiled / path.with_suffix('.olean')).is_file():
        continue
    dest = a.overlay / path
    source = (dest if dest.exists() else a.archive / path).read_text()
    names = re.findall(uses, source)
    if not names and 'ArtinPrimitiveRoots.A2.reflectionAux_rf_' in source:
        continue  # already adapted
    if not names or not set(names) <= providers.keys():
        p.error(f'unexpected Reflection calls in {path}: {names}')
    rewritten, count = re.subn(macro, '', source, flags=re.M)
    if count != 1:
        p.error(f'expected exactly one private-name macro in {path}')
    imports = ''.join(f'import ArtinPrimitiveRoots.A2.Reflection.{m}\n'
                      for m in sorted({providers[name] for name in names}))
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(imports + re.sub(uses, r'ArtinPrimitiveRoots.A2.reflectionAux_\1', rewritten))

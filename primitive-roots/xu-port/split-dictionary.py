#!/usr/bin/env python3
"""Expose Xu's checked ray/idele dictionary as bounded compilation units."""
import argparse
import hashlib
from pathlib import Path
import re

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('xu', type=Path)
p.add_argument('overlay', type=Path)
a = p.parse_args()
base = Path('ArtinPrimitiveRoots/Hecke/Dictionary.lean')
source = (a.xu / base).read_bytes()
if hashlib.sha256(source).hexdigest() != '6a0e38923481baea8f7a4ac2ae7beff15a6b5194d61eecd6c3557091eea4aed3':
    p.error('unexpected Xu dictionary source')
# Give the proof of primality away from the modulus inline because the current
# ClassFieldTheory revision keeps finitePrimeFractionalIdeal_mem_primeTo private.
lines = source.decode().replace(
    '⟨finitePrimeFractionalIdeal v, finitePrimeFractionalIdeal_mem_primeTo m v hv⟩ := by',
    '⟨finitePrimeFractionalIdeal v, by\n'
    '          intro w hw\n'
    '          exact FractionalIdeal.count_maximal_coprime F w fun h => (h ▸ hv) hw⟩ := by',
).splitlines(keepends=True)
private = re.compile(r'^private ((?:noncomputable )?(?:def|theorem|lemma|instance|abbrev|structure) )([\w\']+)', re.M)
names = {m[2] for m in private.finditer(''.join(lines))}
tokens = re.compile(r"(?<![\w.'])((?:" + '|'.join(map(re.escape, sorted(names))) + r"))(?![\w'])")
cuts = [0, 134, 242, 399, 519, 637, 778, 937, 1042, 1212, 1404, 1566,
        1692, 1907, 2018, 2175, 2351, 2462, 2635, 2761]
dst = a.overlay / base
dst.parent.mkdir(parents=True, exist_ok=True)
for i, (lo, hi) in enumerate(zip(cuts, cuts[1:]), 1):
    header = ('' if i == 1 else f'import ArtinPrimitiveRoots.Hecke.DictionaryPart{i-1}\n\n' +
              ''.join(lines[28:41]))
    out = dst if hi == cuts[-1] else dst.with_stem(f'DictionaryPart{i}')
    body = private.sub(r'\1\2', ''.join(lines[lo:hi]))
    body = tokens.sub(lambda m: 'heckeDictionaryAux_' + m[1], body)
    end = '\nend ArtinPrimitiveRoots.Dictionary\n'
    if i == 18:
        # The principal ideal witness depends on no character. Check it
        # separately, then bound the elaborator's context for the finprod step.
        first = body.index('    obtain ⟨a, ha0, x, hx, hRay')
        last = body.index('  have hprime :')
        witness, finish = body[first:last].split('    let pfun ', 1)
        j = witness.index('    have hρP :')
        k = witness.index('    have hexp (')
        witness = witness[:j] + witness[k:]
        common = '''    {m : RayClassModulus F} (T : Finset (FinPlace F))
    (v : FinPlace F) (hvM : v ∉ m.finitePart.support) (hvT : v ∈ T)'''
        unindent = lambda text: '\n'.join(line[2:] if line.startswith('  ') else line
                                            for line in text.split('\n'))
        dst.with_stem('DictionaryPrincipalWitness').write_text(header + '''
/-- Isolate one prime in the excluded finite set using a ray principal ideal. -/
theorem dictionaryPrincipalWitness
''' + common + ''' :
    ∃ P : rayClassPrimeToIdeals m, P ∈ rayPrincipalIdealSubgroupInPrimeTo m ∧
      rayIdealExponent P v = 1 ∧
      ∀ q : FinPlace F, q ∈ T → q ≠ v → rayIdealExponent P q = 0 := by
  classical
''' + unindent(witness) + '  exact ⟨P, hP, hexpV, hexpOther⟩\n' + end)
        header = header.replace('DictionaryPart17', 'DictionaryPrincipalWitness')
        dst.with_stem('DictionaryPrimeDetection').write_text(header + '''
/-- Agreement on the unexcluded primes implies agreement on a selected prime. -/
theorem dictionaryPrimeDetection (m : RayClassModulus F) (T : Finset (FinPlace F))
    (ρ : rayClassPrimeToIdeals m →* ℂˣ)
    (hprincipal : ∀ P, P ∈ rayPrincipalIdealSubgroupInPrimeTo m → ρ P = 1)
    (hDirect : ∀ (q : FinPlace F) (hqM : q ∉ m.finitePart.support),
      q ∉ T → ρ (primeToRayIdeal m q hqM) = 1)
    (v : FinPlace F) (hvM : v ∉ m.finitePart.support) (hvT : v ∈ T) :
    ρ (primeToRayIdeal m v hvM) = 1 := by
  classical
  obtain ⟨P, hP, hexpV, hexpOther⟩ := dictionaryPrincipalWitness T v hvM hvT
  have hρP : ρ P = 1 := hprincipal P hP
''' + unindent('    let pfun ' + finish) + end)
        header = header.replace('DictionaryPrincipalWitness', 'DictionaryPrimeDetection')
        body = body[:first] + '''    exact dictionaryPrimeDetection m T ρ (by
      intro P hP
      have hclassOne : qmap P = 1 := (QuotientGroup.eq_one_iff _).mpr hP
      simp [ρ, f, g, hclassOne]) hDirect v hvM hvT
''' + body[last:]
    out.write_text(header + body + end)

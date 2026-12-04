#!/usr/bin/env python3
"""Check Xu's Kummer descent separately from the analytic A2 theorem.

Keep the original closed entry points as wrappers. The factored proofs take
an explicit Lean proposition, not an axiom or a stub for the A2 theorem.
"""
import argparse
import hashlib
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('xu', type=Path)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path, required=True)
a = p.parse_args()
root = Path('ArtinPrimitiveRoots')


def module(rel):
    return '.'.join((root / (rel + '.lean')).with_suffix('').parts)


def imp(rel):
    return 'import ' + module(rel) + '\n'


def cached(rel):
    return (a.compiled / root / (rel + '.olean')).is_file()


def read(rel, digest):
    src = (a.xu / root / (rel + '.lean')).read_bytes()
    if hashlib.sha256(src).hexdigest() != digest:
        p.error(f'unexpected source {rel}')
    lines = src.decode().splitlines(keepends=True)
    return lambda start, end=None: ''.join(lines[start - 1:None if end is None else end - 1])


def write(rel, src):
    if not cached(rel):
        dst = a.overlay / root / (rel + '.lean')
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_text(src)


def replace(src, old, new, count=1):
    if src.count(old) != count:
        p.error(f'expected {count} occurrence(s) of {old!r}')
    return src.replace(old, new)


boundary = 'Hecke/Boundary'
bcore = 'Hecke/BoundaryCore'
euler = 'Splitting/Proofs/S7_EULER/'
upstairs = euler + 'upstairs_continuation_nonvanishing'
upcore = euler + 'UpstairsOfHecke'
quotient = euler + 'quotient_factor_of_euler_identity'
zero, zcore = 'Splitting/ZeroFree', 'Splitting/ZeroFreeOfHecke'
field, fcore = 'Splitting/FieldBounds', 'Splitting/FieldBoundsOfHecke'
if cached(boundary) or cached(upstairs) or cached(zero) or cached(field):
    raise SystemExit(0)

b = read(boundary, 'cf93eb0184ba4ced40f6d6c8beed804d50bed1f9e3fba9a58fdae4de2a0731ed')
u = read(upstairs, 'e37503888626930d95cd210cad92d20e58f9de13be03bdf89196c298ed142966')
q = read(quotient, '0606c1f2b82d07637c5e32f32354e6f0cc6be8688297ae9c67454fef693c5047')
z = read(zero, 'd387302ec77228343bdb88874d1f7c6f123a8976c577de57ee75a71d94c31356')
f = read(field, 'c5a60dadcb06d9746ce1fd44ede694419de56d6956310da1db53637d456af1d3')

raw_a2 = b(31, 36).split(' := by\n', 1)[0]
a2_prop = replace(raw_a2, 'theorem a2_zero_free_every_continuation ', '  ∀ ')
# Named hypotheses are useful in the theorem but not needed in its proposition.
a2_prop = replace(a2_prop, '\n    (hΛ : ', '\n    (_ : ')
a2_prop = replace(a2_prop, '\n    (hL : ', '\n    (_ : ')
a2_prop = replace(a2_prop, ') :\n    ∀ s', '),\n    ∀ s')
raw_hecke = b(57, 62).split(' := by\n', 1)[0]
hecke_prop = replace(raw_hecke, 'theorem thm_hecke_zero_free ', '  ∀ ')
hecke_prop = replace(hecke_prop, 'ℂˣ) :\n', 'ℂˣ),\n')
write(bcore, b(1, 2) + '\n' + b(11, 25) + '\n' + b(43, 48) + '\n'
      + '/-- The nonvanishing statement supplied by A2 for every analytic continuation. -/\n'
      + 'def EveryContinuationZeroFree : Prop :=\n' + a2_prop + '\n\n'
      + '/-- Meromorphic zero-freeness in the form used by the Kummer descent. -/\n'
      + 'def HeckeZeroFree : Prop :=\n' + hecke_prop + '\n\n'
      + 'theorem hecke_zero_free_of_every_continuation (h : EveryContinuationZeroFree) :\n'
      + '    HeckeZeroFree := by\n  intro n _ h12 m η\n'
      + replace(b(62), 'a2_zero_free_every_continuation n', 'h n', count=2))
write(boundary, imp(bcore) + b(2, 3) + '\n' + b(11, 22) + b(26, 43)
      + b(49, 57) + raw_hecke + ' :=\n'
      + '  hecke_zero_free_of_every_continuation (@a2_zero_free_every_continuation) n h12 m η\n\n'
      + 'theorem hecke_zero_free : HeckeZeroFree := @thm_hecke_zero_free\n\n' + b(145))

write(quotient, imp(bcore) + q(2))
write(upcore, imp(bcore) + u(2, 19)
      + 'theorem upstairs_nonvanishing_of_hecke_zero_free (h : HeckeZeroFree) (a : ℤ) (q : ℕ)\n'
      + replace(u(20), 'ArtinPrimitiveRoots.HeckeBoundary.thm_hecke_zero_free (12 * q)', 'h (12 * q)'))
write(upstairs, imp(boundary) + imp(upcore) + u(5, 19) + u(19, 40).replace(' := by\n', ' :=\n')
      + '  upstairs_nonvanishing_of_hecke_zero_free hecke_zero_free a q m Art E X hE hEne hEuler\n\n'
      + u(140))

zimports = (z(1, 2) + imp(upcore) + imp(quotient) + imp(euler + 'zero_free_of_holomorphic_factor')
            + imp(euler + 'compositum_native_abelian'))
zbody = replace(z(4), 'theorem sp_upstairs_factor (a',
                'theorem sp_upstairs_factor_of_hecke_zero_free (h : HeckeZeroFree) (a')
zbody = replace(zbody, 'upstairs_continuation_nonvanishing a q m Art',
                'upstairs_nonvanishing_of_hecke_zero_free h a q m Art')
write(zcore, zimports + zbody)
write(zero, imp(zcore) + imp(boundary) + z(3, 4) + z(4, 25)
      + z(31, 58).replace(' := by\n', ' :=\n')
      + '  sp_upstairs_factor_of_hecke_zero_free hecke_zero_free a q hq hq5\n\n' + z(104))

fbody = replace(f(2), 'theorem spl_field_bounds (a',
                'theorem spl_field_bounds_of_hecke_zero_free (h : ArtinPrimitiveRoots.HeckeBoundary.HeckeZeroFree) (a')
fbody = replace(fbody, 'sp_upstairs_factor a q hq hq5', 'sp_upstairs_factor_of_hecke_zero_free h a q hq hq5')
write(fcore, imp(zcore) + fbody)
write(field, imp('Splitting/ZeroFree') + imp(fcore) + f(2, 36).replace(' := by\n', ' :=\n')
      + '  spl_field_bounds_of_hecke_zero_free ArtinPrimitiveRoots.HeckeBoundary.hecke_zero_free a ha\n\n'
      + f(115))

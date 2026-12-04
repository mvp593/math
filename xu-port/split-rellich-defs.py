#!/usr/bin/env python3
"""Split the pinned Rellich chart interface and name its dependent field types."""
import argparse
import hashlib
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('xu', type=Path)
p.add_argument('overlay', type=Path)
a = p.parse_args()
rel = Path('ArtinPrimitiveRoots/Spec/Proofs/SPEC_RELLICH/Defs.lean')
source = (a.xu / rel).read_bytes()
if hashlib.sha256(source).hexdigest() != 'dcbf922885a8442f0d562e7eb1a58c6068b1c6241b7ed28ad34899c928f8bb26':
    p.error('unexpected Rellich definitions source')
lines = source.decode().splitlines(keepends=True)
dst = a.overlay / rel
dst.parent.mkdir(parents=True, exist_ok=True)
end = '\nend ArtinPrimitiveRoots.A1.Spec\n'
head = ''.join(lines[6:16]) + '\nopen scoped RellichChart\n\nvariable {F : Type} [Field F] [NumberField F]\n'
module = 'ArtinPrimitiveRoots.Spec.Proofs.SPEC_RELLICH.'
dst.with_stem('DefsPrefix').write_text(''.join(lines[:150]) + end)
dst.with_stem('ChartMap').write_text(f'import {module}DefsPrefix\n\n' + head + '''
/-- The supported H¹ linear map used by each component of a test chart. -/
abbrev RellichChartMap (Γ : Subgroup SL(2,𝓞 F)) (K : Set (RellichCoord F))
    (hK : IsCompact K) := testSubmodule F Γ →ₗ[ℝ] ↥(RellichEuclidean.h1On K hK.measurableSet)

def rellichChartMassRep {Γ : Subgroup SL(2,𝓞 F)} {K : Set (RellichCoord F)}
    {hK : IsCompact K} (ψ : X F → ℝ) (part : ℂ → ℝ) (u : RellichChartMap Γ K hK) : Prop :=
  ∀ f, ∀ᵐ p ∂(volume : Measure (RellichCoord F)),
    RellichEuclidean.h1OnToL2 K hK.measurableSet (u f) p =
      part (rellichLocalized F ψ (f : X F → ℂ) p)

def rellichChartGradRep {Γ : Subgroup SL(2,𝓞 F)} {K : Set (RellichCoord F)}
    {hK : IsCompact K} (ψ : X F → ℝ) (part : ℂ → ℝ) (u : RellichChartMap Γ K hK) : Prop :=
  ∀ f, ∀ᵐ p ∂(volume : Measure (RellichCoord F)),
    rellichChartGradient K hK.measurableSet (u f) p =
      RellichEuclidean.grad (fun q => part (rellichLocalized F ψ (f : X F → ℂ) q)) p

def rellichChartReI {Γ : Subgroup SL(2,𝓞 F)} {K : Set (RellichCoord F)}
    {hK : IsCompact K} (u v : RellichChartMap Γ K hK) : Prop := ∀ f, u (Complex.I • f) = -v f

def rellichChartImI {Γ : Subgroup SL(2,𝓞 F)} {K : Set (RellichCoord F)}
    {hK : IsCompact K} (u v : RellichChartMap Γ K hK) : Prop := ∀ f, v (Complex.I • f) = u f
''' + end)
dst.write_text(f'import {module}ChartMap\n\n' + head + '''
-- Neither generated lemma family is used by the downstream localization proof.
set_option genSizeOf false
set_option genInjectivity false

''' + ''.join(lines[150:155]) + '''  re : RellichChartMap Γ support compact
  im : RellichChartMap Γ support compact
  re_rep : rellichChartMassRep (hK := compact) ψ Complex.re re
  im_rep : rellichChartMassRep (hK := compact) ψ Complex.im im
  re_grad_rep : rellichChartGradRep (hK := compact) ψ Complex.re re
  im_grad_rep : rellichChartGradRep (hK := compact) ψ Complex.im im
  re_I : rellichChartReI (hK := compact) re im
  im_I : rellichChartImI (hK := compact) re im
''' + end)

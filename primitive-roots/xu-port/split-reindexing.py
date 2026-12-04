#!/usr/bin/env python3
"""Split the pinned OAI ActiveReindexing source at closed namespace boundaries."""
import argparse
import hashlib
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('oai', type=Path)
p.add_argument('overlay', type=Path)
a = p.parse_args()
base = Path('OAI/NumberTheory/DirichletL/GaussSum/ActiveReindexing.lean')
text = (a.oai / base).read_bytes()
lines = text.decode().splitlines(keepends=True)
cuts = [0, 242, 268, 296, 429, 562, len(lines)]
ends = ['end CubicEisenstein', 'end CompletedGauss.FreeReflection',
        'end CubicEisenstein.FixedFourierGeometry', 'end CanonicalRowCompletion.ActualFiber',
        'end CanonicalRowCompletion', 'end OAI']
if len(lines) != 609 or any(lines[hi - 1].strip() != end for hi, end in zip(cuts[1:], ends)):
    p.error(f'unexpected source ({hashlib.sha256(text).hexdigest()})')
dst = a.overlay / base
dst.parent.mkdir(parents=True, exist_ok=True)
for i, (lo, hi) in enumerate(zip(cuts, cuts[1:]), 1):
    header = ('' if lo == 0 else f'import OAI.NumberTheory.DirichletL.GaussSum.ActiveReindexingPart{i-1}\n' +
              ''.join(lines[1:77]))
    out = dst if hi == len(lines) else dst.with_stem(f'ActiveReindexingPart{i}')
    body = ''.join(lines[lo:hi])
    if i == 2:
        old = '''  exact (sixReflectedBranch I F Q Q0 hI hQ K levelBound levelScale hlevel hbound e
    (fixedCuspArrayWithPhase cusp u phaseArray)
    (fixedCuspArrayWithPhase_norm_le_one cusp u phaseArray hphase) rowPhase hrow).withExtractedFixedCuspArrayWithPhase_value cusp u phaseArray hphase rowPhase hrow
      W a b ha hsupp hW X ρ q hX hρ hq hK k hk'''
        new = '''  dsimp only [sixPhaseFixedCuspBranch]
  exact extractedBranchValue (sixReflectedBranch I F Q Q0 hI hQ K levelBound levelScale hlevel hbound e
    (fixedCuspArrayWithPhase cusp u phaseArray)
    (fixedCuspArrayWithPhase_norm_le_one cusp u phaseArray hphase) rowPhase hrow)
    cusp u phaseArray hphase rowPhase hrow W a b ha hsupp hW X ρ q hX hρ hq hK k hk'''
        marker = 'theorem sixPhaseFixedCuspBranch_value_eq_rawValue'
        helper = '''-- Keep the branch abstract during the kernel's projection reductions.
private theorem extractedBranchValue {levelBound K : ℝ} {I F Q : Ideal Eis}
    (d : ReflectedBranchData levelBound K I F Q) (cusp : Fin 3) (u : Eisˣ)
    (phaseArray : ℕ → Ideal Eis → Ideal Eis → ℂ) (hphase : ∀ m n b, ‖phaseArray m n b‖ ≤ 1)
    (rowPhase : ℕ → idealRange (completedResidualScale K I Q) → ℂ) (hrow : ∀ m k, ‖rowPhase m k‖ ≤ 1)
    (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) (hsupp : Function.support W ⊆ Set.Icc a b)
    (hW : ContDiff ℝ ∞ W) (X ρ q : ℝ) (hX : 0 < X) (hρ : 0 < ρ) (hq : 1 < q)
    (hK : 0 < completedResidualScale K I Q) (k : idealRange (completedResidualScale K I Q))
    (hk : completedResidualScale K I Q / 2 ≤ (Ideal.absNorm k.val : ℝ)) :
    let d' := d.withExtractedFixedCuspArrayWithPhase cusp u phaseArray hphase rowPhase hrow
    d'.value W X ρ q k = d'.rawValue (d'.extractedFixedCuspArrayWithPhase cusp u phaseArray) rowPhase W X ρ q k := by
  refine (d.withExtractedFixedCuspArrayWithPhase_value cusp u phaseArray hphase rowPhase hrow
    W a b ha hsupp hW X ρ q hX hρ hq hK k hk).trans ?_
  rfl

'''
        body = body.replace(marker, helper + marker, 1)
        if body.count(old) != 1:
            p.error('unexpected proof for sixPhaseFixedCuspBranch_value_eq_rawValue')
        body = body.replace(old, new)
    out.write_text(header + body + ('' if out == dst else '\nend\n\nend OAI\n'))

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatrixStrip
import AdaptiveNativeMatrixCyclo
import AdaptiveNativeMatrixDiv
import AdaptiveNativeMatrixMod
import AdaptiveNativeSitePhase
import AdaptiveNativeSiteWord

namespace AdaptiveTape.NativeMatrix
open Polynomial NativeSite NativeLarge NativeFieldZmod
noncomputable section
variable {p b : ℕ} [Fact p.Prime]

/-- Compute a phase entry from the two small digit indices. The number of
reduction steps depends on the local modulus, never the spectator volume. -/
def entry (p b i j k : ℕ) [Fact p.Prime] : ZMod p :=
  let g := cyclotomicBuilt (p := p) (stripIter p b b)
  (iterateLeadingTerm g (2*b+1) (X^(i+k))).coeff j

theorem entry_correct (hb : 0 < b) (i : Fin b) (j k : Fin (phaseRadixAt p b)) :
    entry p b i.val j.val k.val =
      phaseMatrix (p := p) (strippedRadix_pos (Fact.out : p.Prime) hb) i.val j k := by
  have hp : p.Prime := Fact.out
  have hh := strippedRadix_pos hp hb
  have hdeg : 0 < (cyclotomic (strippedRadix p b) (ZMod p)).natDegree := by
    rw [natDegree_cyclotomic]
    exact phaseRadixAt_pos hp hb
  have he : ((X : (ZMod p)[X]) ^ (i.val + k.val)).natDegree ≤ 2*b := by
    rw [natDegree_X_pow]
    have hk := k.isLt.trans_le ((phaseRadixAt_spec hp) b hb).2
    omega
  unfold entry
  rw [stripIter_self_eq_strippedRadix hp hb,cyclotomicBuilt_eq]
  exact (congrArg (fun g : (ZMod p)[X] => g.coeff j.val)
    (iterateLeadingTerm_eq_modByMonic (cyclotomic.monic _ _) hdeg he)).trans
      (cyclotomicCoord_pow_add_apply_coeff hh i.val k j).symm

#print axioms entry_correct
end
end AdaptiveTape.NativeMatrix
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ChenFocalTailEstimate
import Submission.TightCorner.ChenRoleFamily
import Submission.TightCorner.ChenFocalTailM

/-! Instantiate the frozen-family estimate with the actual chronological-family
certificate, including all realizable residuals at every threshold. -/

namespace TightCorner
open OAI.MatroidProphet OAI.MatroidProphet.Pivots MeasureTheory Finset

theorem chen_fixed_family_mean {n k : ℕ} {a : ℤ} {e : Fin 2}
    (M : Matroid (Fin n)) (hE : M.E = Set.univ) (fallback : Fin n)
    (F : ℤ → Set (Fin n)) (L : ParityWindow a e → Set (Fin n))
    (label : Fin k → Fin n) (hl : Function.Injective label) (Y : Finset (Fin k)) :
    uniformAverage (fun b => chenMultiplicityExcess (chenFixedRoleFamily M F L label Y)
      (chenFocalRoleEvent b)) ≤ ((alpha : ℝ) * k + (bY : ℝ) * Y.card + 1) / (d : ℝ) := by
  obtain ⟨vfun, cfun, ha⟩ := chenFixedRoleFamily_affine M hE fallback F L label hl Y
  refine chen_frozen_family_meanM Y _ (chen_frozen_family_tailM Y _ ?_ vfun cfun ha)
  intro r R hR
  have h := (mem_chenFixedRoleFamily M F L label Y r R).mp hR
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

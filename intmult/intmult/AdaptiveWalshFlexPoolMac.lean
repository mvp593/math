/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPoolOut

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape Film
open scoped Classical
noncomputable section
set_option maxHeartbeats 410000
variable {P : Parent} {U D ε Y : ℝ} (c : Calls P) (src : CoreSource) (x : P.Bank) (n : ℕ)
    (i : Film.Index P.k) (q : Query P.k)

theorem scattered_ok (a : Enclosed P U D ε) (hx : Quiet x U)
    (h : Cleared D ε (poolJobs c src x n i q)) (y : P.Bank) (hy : Quiet y Y)
    (fit : Y + visitPeak P U ε ≤ limit P.k) :
    Quiet (scattered c src x n i q y) (Y + visitPeak P U ε) ∧
    ∀ v, gap v (read (scattered c src x n i q y)) (extract v (read y) + chargedTerm x i q v) ≤
      chargedCost P (massBound P.k) ε := by
  have hu := a.hu
  have he := a.he
  have hm : 0 ≤ visitPeak P U ε := by unfold visitPeak massBound commonPeak amplitude lineCost sumPeak; positivity
  have room : massBound P.k * commonPeak P U ε + Y ≤ limit P.k := by
    unfold visitPeak at fit; linarith only [fit]
  have m v w b z := mac_range _ _ _ (factor_le i q) (sent_range c src x n i q v a hx h w z) (hy v w b z) room
  constructor
  · intro v w b z
    rw [scattered_read c src x n i q v]
    split
    · exact (m v w b z).2.trans (by unfold visitPeak; linarith only [])
    · exact (hy v w b z).trans (le_add_of_nonneg_right hm)
  · intro v
    have mb := (norm_nonneg _).trans (factor_le i q)
    have nn : 0 ≤ 1 / (2:ℝ)^(70*P.k) + massBound P.k * ((commonAxes P.k).length * ε) := by positivity
    apply gap_of_point _ _ _ nn
    intro z
    rw [atView,scattered_read c src x n i q v,Pi.add_apply,Pi.add_apply,Pi.add_apply,pooled_term]
    split
    · exact (mac_shift v.part (factor i q) _ _ (outgoing v x i q z) (m v v.w v.b z).1).trans
        (add_le_add le_rfl (mul_le_mul (factor_le i q) (sent_gap c src x n i q v a hx h z)
          (norm_nonneg _) mb))
    · rw [add_zero]
      change ‖(extract v (read y) v.w v.b z : ℂ) - (extract v (read y) v.w v.b z : ℂ)‖ ≤ _
      rwa [sub_self,norm_zero]

#print axioms scattered_ok
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

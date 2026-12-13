/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintMeter
import AdaptiveNativeAstraChartCharge

/-! A callback criterion independent of how rows are grouped into walks.
The count is the length of the exact list, not its support. -/
namespace AdaptiveTape.NativeSite.AstraMint.Score
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame InterchangeFrameExec InterchangeStepLedger
open NativeAstraChart NativeAstraChart.Slab
open private guarded from AdaptiveNativeAstraChartCharge
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} {A : Score (WidePacket cutoff)}

/-- All children are thin label-row requests, possibly reached after other
requests. The count condition includes every stroke of the pencil. -/
theorem demandTariff (D : Radices cutoff parameter) (t : Stroke A → List Packet)
    (thin : ∀ u q, q ∈ t u → ∃ a : Demand (D.job u.i), a.child (job_slack D u.i) = q)
    (count : ∀ u, ((A.b u.i).stages:ℝ) * ((t u).length:ℝ) ≤
      NativeLedger.frameTheta parameter u.i.val.n * (N D u.i:ℝ)) :
    A.Tariff parameter t := by
  obtain ⟨K,hK,h⟩ := charge D
  have hk : 0 ≤ K := zero_le_one.trans hK
  have each (u : Stroke A) (q : Packet) (hq : q ∈ t u) :
      (N D u.i : ℝ) * mass q ≤ K * (2 + packetLogWidth u.i.val) * mass u.i.val := by
    obtain ⟨d,rfl⟩ := thin u q hq
    exact h u.i d
  refine ⟨?_,⟨1,K,hk,?_⟩,⟨1,K,hK,?_⟩⟩
  · intro u q hq
    obtain ⟨d,rfl⟩ := thin u q hq
    exact d.contract (job_slack D u.i)
  · intro u
    let w := K * (2 + packetLogWidth u.i.val) * mass u.i.val
    have hl : 0 ≤ packetLogWidth u.i.val := zero_le_one.trans (packetLogWidth_ge_one _)
    have hw : 0 ≤ w := by unfold w mass; positivity
    have hn : (0:ℝ) < N D u.i := by exact_mod_cast Slab.positive D u.i
    apply le_of_mul_le_mul_left _ hn
    rw [pow_one,mul_left_comm]
    have hs := guarded (t u) mass (N D u.i) w (each u)
    refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (count u) hw).trans (le_of_eq (by unfold w; ac_rfl))
  · intro u q hq
    rw [pow_one]
    have hn : (1:ℝ) ≤ N D u.i := by exact_mod_cast Slab.positive D u.i
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) hn).trans (each u q hq)

#print axioms demandTariff
end
end AdaptiveTape.NativeSite.AstraMint.Score
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

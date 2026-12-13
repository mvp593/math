/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTariffFactor
import AdaptiveNativeAstraMintMeter
import AdaptiveNativeAstraChartReserveMeter

/-! Charge the ordered reached packet list, not a set or a template.
Plates may depend on the current stroke, including its data. -/
namespace AdaptiveTape.NativeSite.AstraMint.Score
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame InterchangeFrameExec InterchangeStepLedger
open NativeAstraChart NativeAstraChart.Slab NativeAstraChart.Layout NativeAstraChart.Slab.Walk
open private guarded from AdaptiveNativeAstraChartCharge
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} {A : Score (WidePacket cutoff)} {D : Radices cutoff parameter}

theorem platesTariff (p : Stroke A → Plates D)
    (arity : ∀ i, (A.b i).m = interchangeArity parameter i.val.n) :
    A.Tariff parameter (fun u => (p u).calls u.i) := by
  obtain ⟨K,hK,h⟩ := charge D
  have hk : 0 ≤ K := zero_le_one.trans hK
  have each (u : Stroke A) (q : Packet) (hq : q ∈ (p u).calls u.i) :
      (N D u.i : ℝ) * mass q ≤ K * (2 + packetLogWidth u.i.val) * mass u.i.val := by
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hq
    exact h u.i d
  refine ⟨?_,⟨1,K,hk,?_⟩,⟨1,K,hK,?_⟩⟩
  · intro u q hq
    apply ((p u).short u.i q _).2.2
    rw [Plates.trace]; exact hq
  · intro u
    let i := u.i
    let w := K * (2 + packetLogWidth i.val) * mass i.val
    have hl : 0 ≤ packetLogWidth i.val := zero_le_one.trans (packetLogWidth_ge_one _)
    have hw : 0 ≤ w := by unfold w mass; positivity
    have hn : (0:ℝ) < N D i := by exact_mod_cast Slab.positive D i
    have hc : (((p u).calls i).length:ℝ) ≤ 2*(N D i:ℝ)*a (D.job i) := by
      exact_mod_cast (p u).count i
    have hr : ((A.b i).stages:ℝ) * (2*(a (D.job i):ℝ)) ≤ NativeLedger.frameTheta parameter i.val.n :=
      stages_reserve_le_theta (A.b i) parameter i.val.n (arity i)
    have hs : (N D i:ℝ) * (((p u).calls i).map mass).sum ≤
        (N D i:ℝ) * (2*(a (D.job i):ℝ)) * w := by
      refine (guarded _ mass _ w (each u)).trans ?_
      exact mul_le_mul_of_nonneg_right (hc.trans (le_of_eq (by ac_rfl))) hw
    have hh : (((p u).calls i).map mass).sum ≤ 2*(a (D.job i):ℝ) * w := by
      rw [mul_assoc] at hs
      exact le_of_mul_le_mul_left hs hn
    rw [pow_one]
    refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (A.b i).stages)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hr hw).trans (le_of_eq (by unfold w i; ac_rfl))
  · intro u q hq
    rw [pow_one]
    have hn : (1:ℝ) ≤ N D u.i := by exact_mod_cast Slab.positive D u.i
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) hn).trans (each u q hq)

#print axioms platesTariff
end
end AdaptiveTape.NativeSite.AstraMint.Score
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

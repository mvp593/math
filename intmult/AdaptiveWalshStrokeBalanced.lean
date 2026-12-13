/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeRescale
import AdaptiveWalshScheduledDescriptorFilm

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot FixedPoint
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
open Lift
noncomputable section
set_option maxHeartbeats 540000
variable {k : ℕ}

def full (x : Record k) := (2:ℂ)^(9*k) * value k x

theorem trim_full (x : Record k) : ‖full (trim x) - value k x‖ ≤ spike (61*k) := by
  have e : full (trim x) - value k x =
      (2:ℂ)^(9*k) * (value k (trim x) - value k x / (2:ℂ)^(9*k)) := by
    rw [full,mul_sub,mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0))]
  rw [e,norm_mul,norm_pow,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left (trim_error x) (by positivity)).trans (shrink (by omega)).le

theorem boost_error (x : Record k) (h : ‖full x‖ ≤ (2:ℝ)^(24*k)) :
    ‖value k (boost x) - full x‖ ≤ spike (70*k) := by
  have fit : ‖(((2:ℚ)^(9*k) : ℚ) : ℂ) * value k x + value k 0‖ ≤ (2:ℝ)^(24*k) := by
    simpa only [value_zero,add_zero,Rat.cast_pow,Rat.cast_ofNat,full] using h
  simpa only [boost,full,spike,value_zero,add_zero,Rat.cast_pow,Rat.cast_ofNat] using
    scheduledPredictor_macDefect _ x 0 (walshFixedPoint_headroom _ fit)

theorem balanced_step (b : ℕ) (a x : Record k) (h :
    ‖(b:ℂ) * full a + value k x‖ + spike (61*k) ≤ (2:ℝ)^(24*k)) :
    ‖full (walshGrainMulAdd (exactFraction (b:ℚ)) a (trim x)) -
      ((b:ℂ) * full a + value k x)‖ ≤ 2 * spike (61*k) := by
  let t := (b:ℂ) * value k a + value k (trim x)
  have eq : (2:ℂ)^(9*k) * t = (b:ℂ) * full a + full (trim x) := by unfold t full; ring
  have ht : ‖(2:ℂ)^(9*k) * t - ((b:ℂ) * full a + value k x)‖ ≤ spike (61*k) := by
    rw [eq,add_sub_add_left_eq_sub]; exact trim_full x
  have fit : ‖t‖ ≤ (2:ℝ)^(24*k) := by
    have gt : ‖t‖ ≤ ‖(2:ℂ)^(9*k) * t‖ := by
      rw [norm_mul,norm_pow,Complex.norm_ofNat]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))
    exact gt.trans ((norm_le_norm_sub_add _ _).trans ((add_le_add ht le_rfl).trans ((add_comm _ _).le.trans h)))
  have head : ‖((b:ℚ):ℂ) * value k a + value k (trim x)‖ ≤ (2:ℝ)^(24*k) := by
    rw [Rat.cast_natCast]; exact fit
  have err := scheduledPredictor_macDefect (b:ℚ) a (trim x) (walshFixedPoint_headroom _ head)
  rw [Rat.cast_natCast] at err
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ ht)
  rw [full,← mul_sub,norm_mul,norm_pow,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left err (by positivity)).trans (shrink (by omega)).le

#print axioms trim_full
#print axioms boost_error
#print axioms balanced_step
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

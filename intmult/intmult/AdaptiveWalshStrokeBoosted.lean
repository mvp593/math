/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeEncoded

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot FixedPoint
open Lift
noncomputable section
variable {k : ℕ}

theorem boosted_gap (hk : 2 ≤ k) (a b : HermiteFraction) (ha : Safe k a) (hb : Safe k b) :
    ‖value k (boost (encode k a b)) - pairValue a b‖ ≤ spike (60*k) := by
  have mag : ‖pairValue a b‖ ≤ (2:ℝ)^(23*k) + 2^(23*k) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    unfold pairValue; dsimp only
    exact add_le_add (by exact_mod_cast ha.2) (by exact_mod_cast hb.2)
  have h := encoded_gap a b ha hb
  have fit : ‖full (encode k a b)‖ ≤ (2:ℝ)^(24*k) := by
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add h mag).trans ?_)
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 23*k+2 ≤ 24*k))
    rw [pow_add]; linarith only [spike_le (61*k),one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 23*k)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (boost_error _ fit) h).trans ?_)
  rw [two_mul]
  exact (add_le_add le_rfl (spike_pair (r := 60*k+1) (by omega) (by omega))).trans
    (spike_pair (by omega) le_rfl)

#print axioms boosted_gap
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

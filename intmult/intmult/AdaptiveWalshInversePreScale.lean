/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshLiveCorrectionHeadroom

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalshNode

/-- One inverse correction cell is pre-divided by a common power of two.
Both components and all degrees use the same scale, so it can be removed
once after the inverse axes. -/
def walshInverseScaledFraction (k : ℕ) (q : HermiteFraction) : HermiteFraction :=
  (q.1, walshPreScaleDen (tally (9*k)) q.2)

@[simp] theorem walshInverseScaledFraction_value (k : ℕ) (q : HermiteFraction) :
    hermiteFractionValue (walshInverseScaledFraction k q) = hermiteFractionValue q / (2:ℚ)^(9*k) := by
  simp [walshInverseScaledFraction, hermiteFractionValue_preScale, tally_length]

/-- The scale turns the concrete exact-output headroom plus the packet error
into a `2^(15k)` cell envelope, leaving a width exponent for the lane norm. -/
theorem walshInverseScaledFraction_headroom (k : ℕ) (hk : 1 ≤ k) (q : HermiteFraction)
    (hv : hermiteFractionValid q) (v : ℚ) (hm : |v| ≤ (2:ℚ)^(23*k))
    (he : |hermiteFractionValue q - v| ≤ 1 / (2:ℚ)^(58*k)) :
    hermiteFractionValid (walshInverseScaledFraction k q) ∧
    |hermiteFractionValue (walshInverseScaledFraction k q)| ≤ (2:ℚ)^(15*k) ∧
    WalshRecordFitsAt k (walshInverseScaledFraction k q) := by
  have hv' : hermiteFractionValid (walshInverseScaledFraction k q) :=
    walshPreScaleDen_pos _ _ hv
  have hpow : (1:ℚ) ≤ 2^(23*k) := one_le_pow₀ (by norm_num)
  have hunit : 1 / (2:ℚ)^(58*k) ≤ 1 :=
    (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have hb : |hermiteFractionValue q| ≤ (2:ℚ)^(24*k) := by
    calc
      _ ≤ |hermiteFractionValue q - v| + |v| := by
        simpa only [sub_add_cancel] using abs_add_le (hermiteFractionValue q - v) v
      _ ≤ (2:ℚ)^(23*k) + (2:ℚ)^(23*k) := add_le_add (he.trans (hunit.trans hpow)) hm
      _ = (2:ℚ)^(23*k+1) := by rw [pow_succ]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hb' : |hermiteFractionValue (walshInverseScaledFraction k q)| ≤ (2:ℚ)^(15*k) := by
    rw [walshInverseScaledFraction_value, abs_div, abs_of_pos (by positivity : (0:ℚ) < 2^(9*k))]
    apply (div_le_iff₀ (by positivity : (0:ℚ) < 2^(9*k))).2
    rwa [← pow_add, show 15*k + 9*k = 24*k by omega]
  exact ⟨hv', hb', walshInverseFractionFits _ hv' (hb'.trans
    (pow_le_pow_right₀ (by norm_num) (by omega)))⟩

/-- At production volume the pre-scaled encoded row fits the inverse lane
norm with the encoder's rounding still charged. -/
theorem walshInverseScaledLane_norm {k N : ℕ} {s : PhysicalWalshNode.Shape}
    (width : s.w = componentBits k) (q : ℕ → HermiteFraction) (v : ℕ → ℚ)
    (hk : 1 ≤ k) (hN : N ≤ 2^(2*k)) (hv : ∀ n < N, hermiteFractionValid (q n))
    (hm : ∀ n < N, |v n| ≤ (2:ℚ)^(23*k))
    (he : ∀ n < N, |hermiteFractionValue (q n) - v n| ≤ 1 / (2:ℚ)^(58*k)) :
    ‖atWidth N (meaningRow (fractionBits k)
       (walshInverseEncodeRow width (fun n => walshInverseScaledFraction k (q n))))‖ ≤
      (2:ℝ)^(16*k) + 1 / (2:ℝ)^(69*k) := by
  let Q := fun n => walshInverseScaledFraction k (q n)
  let V := atWidth N (fun n => (hermiteFractionValue (Q n) : ℂ))
  let Y := atWidth N (meaningRow (fractionBits k) (walshInverseEncodeRow width Q))
  have hf n hn := walshInverseScaledFraction_headroom k hk (q n) (hv n hn) (v n) (hm n hn) (he n hn)
  have henc : ‖Y - V‖ ≤ 1 / (2:ℝ)^(69*k) :=
    walshInverseEncodeRow_lane width Q hN (fun n hn => (hf n hn).1) (fun n hn => (hf n hn).2.2)
  have hcell (i : Fin N) : ‖V i‖ ≤ (2:ℝ)^(15*k) := by
    change ‖(hermiteFractionValue (Q i.val) : ℂ)‖ ≤ _
    rw [Complex.norm_ratCast]
    exact_mod_cast (hf i.val i.isLt).2.1
  have hs := sum_norm_sq_le_of_bound (fun i => V i) ((2:ℝ)^(15*k)) (by positivity) hcell
  rw [Fintype.card_fin] at hs
  have hn : (N:ℝ) ≤ (2:ℝ)^(2*k) := by exact_mod_cast hN
  have hV : ‖V‖ ≤ (2:ℝ)^(16*k) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    refine hs.trans ((mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans_eq ?_)
    rw [← pow_mul, ← pow_add, ← pow_mul]
    congr 1
    omega
  change ‖Y‖ ≤ _
  calc
    _ = ‖(Y - V) + V‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by simpa [add_comm] using add_le_add henc hV)

#print axioms walshInverseScaledLane_norm
#print axioms walshInverseScaledFraction_headroom
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

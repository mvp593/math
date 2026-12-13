/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedHorner

/-! Accuracy to the exact finite inverse lift. The power-of-two
compensation only needs `9*k+1` numerator bits, not unary length. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted.Lift
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space FixedPoint
noncomputable section
set_option maxHeartbeats 450000

variable {k b n R : ℕ}

theorem range_gain (hb : b < R) (hn : n ≤ R) (hk : R^2 ≤ k) : ((b:ℝ)+1)^n ≤ 2^k := by
  have h : (b:ℝ)+1 ≤ 2^R := by exact_mod_cast (show b+1 ≤ R from hb).trans (Nat.lt_two_pow_self.le)
  apply (pow_le_pow_left₀ (by positivity) h n).trans
  rw [← pow_mul]; apply pow_le_pow_right₀ (by norm_num)
  rw [pow_two] at hk; exact (Nat.mul_le_mul_left _ hn).trans hk

theorem exactGo_finite (b : ℕ) (y : Fin n → ℂ) :
    exactGo b y (List.finRange n) = ∑ i : Fin n, (b:ℂ)^i.val * y i := by
  induction n with
  | zero => simp [exactGo]
  | succ n ih =>
    rw [List.finRange_succ,Fin.sum_univ_succ]
    have h : exactGo b y (0::(List.finRange n).map Fin.succ) =
        (b:ℂ) * exactGo b (y ∘ Fin.succ) (List.finRange n) + y 0 := by
      simp only [exactGo,List.foldr_cons,List.foldr_map,Function.comp_def]
    rw [h,ih,Finset.mul_sum,add_comm]
    simp only [Function.comp_apply,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc]

theorem accuracy (hk : 4 ≤ k) (hb : b < R) (hn : n ≤ R) (hR : R^2 ≤ k)
    {q r : HermiteFraction}
    (valid : hermiteFractionValid q) (cast : hermiteFractionValue q = b)
    (vr : hermiteFractionValid r) (cr : hermiteFractionValue r = (2:ℚ)^(9*k))
    (f : Fin n → Record k) (y : Fin n → ℂ) (hy : ∀ i, ‖y i‖ ≤ (2:ℝ)^(12*k+2))
    (hf : ∀ i, ‖value k (f i) - y i‖ ≤ spike (67*k)) :
    ‖value k (walshGrainMulAdd r (go q f (List.finRange n)) 0) -
      (2:ℂ)^(9*k) * (∑ i : Fin n, (b:ℂ)^i.val * y i)‖ ≤ 1/(2:ℝ)^(55*k) := by
  let ls := List.finRange n
  have gain : ((b:ℝ)+1)^ls.length ≤ 2^k := by simpa [ls] using range_gain hb hn hR
  obtain ⟨mag, err⟩ := round hk valid cast f y hy hf ls gain
  let t := exactGo b y ls
  have fit : ‖((↑((2:ℕ)^(9*k))):ℂ) * t + 0‖ ≤ (2:ℝ)^(23*k) := by
    rw [add_zero,norm_mul,Complex.norm_natCast,Nat.cast_pow,Nat.cast_ofNat]
    apply (mul_le_mul_of_nonneg_left (mag.trans (mul_le_mul_of_nonneg_right gain (by positivity))) (by positivity)).trans
    rw [← pow_add,← pow_add]; apply pow_le_pow_right₀ (by norm_num); omega
  have e : ‖value k (go q f ls) - t‖ ≤ spike (65*k) := by
    apply (err.trans (mul_le_mul_of_nonneg_right gain (by unfold spike; positivity))).trans
    exact (shrink (by omega)).le
  have shr : (↑((2:ℕ)^(9*k)):ℝ) * spike (65*k)+0 = spike (56*k) := by
    rw [add_zero,Nat.cast_pow,Nat.cast_ofNat]; exact shrink (by omega)
  have zero : ‖value k 0 - 0‖ ≤ 0 := by rw [value_zero,sub_self,norm_zero]
  have cr' : hermiteFractionValue r = (↑((2:ℕ)^(9*k)):ℚ) := by rw [Nat.cast_pow,Nat.cast_ofNat,cr]
  have he := step (by omega) vr cr' _ _ _ _ _ _ e zero fit (shr.le.trans (spike_le _))
  rw [shr,add_zero,Nat.cast_pow,Nat.cast_ofNat] at he
  rw [← exactGo_finite]
  exact he.trans (spike_pair (r := 55*k) (by omega) (by omega))

#print axioms accuracy
#print axioms exactGo_finite
end
end AdaptiveTape.SharedExecution.AstraWeighted.Lift
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

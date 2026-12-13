/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshExactCorrectionSupport

namespace AdaptiveTape
open OAI.LinearAlgebra.FiniteFourier Matrix
open private querySign from AdaptiveWalshHermite
open private decoder_nat_bound from AdaptiveWalshGeneratedSolveBound

/-- Exact repair magnitude uses only one Lagrange factor. In particular its
bound does not amplify the source by the full two-decoder stability budget. -/
theorem generatedWalshExactCorrection_magnitude (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) (hwidth : walshPredictorBits k ≤ k)
    (X : Fin (walshShiftCount k) → ℚ) (B : ℚ) (_hB : 0 ≤ B)
    (hX : ∀ j, |X j| ≤ B) (i : Fin (walshRepairChecks k)) :
    let ρ := fun j : Fin (walshShiftCount k) => (j.val : ℚ)
    let e := walshTapeRepairEmbedding k sign
    let j := (walshTapeRepairPositions k sign).length
    let p := generatedWalshRepairPredictorValue k sign
    let q : ℚ := querySign sign
    let H := repairCheck ρ (walshRepairChecks k)
    let out := binaryHermiteCorrection ρ p q e (walshTapeRepairPositions_fit k sign)
      (H *ᵥ (p * X), H *ᵥ X)
    let E := (j : ℚ) * ((1 + walshShiftCount k)^j * (((2:ℚ)^k + 1)^2 * B))
    |out.1 i| ≤ E ∧ |out.2 i| ≤ E := by
  intro ρ e j p q H out E
  have hi : Function.Injective ρ := by
    intro a b h
    apply Fin.ext
    change (a.val : ℚ) = (b.val : ℚ) at h
    exact_mod_cast h
  let L := lagrangeCheckDecode (ρ ∘ e) (walshTapeRepairPositions_fit k sign)
  let d (t : Fin j) := -(p (e t) + 2*q) / 2
  let r (t : Fin j) := (p (e t) - q) * X (e t)
  let f := Lᵀ *ᵥ (d * r)
  have he : out = (f, q • f) := binaryHermiteCorrection_exact_sparse ρ p hi q e _
    (walshPredictorSupport k sign) X
  rw [he]
  have hq : |q| = 1 := by simp [q, querySign, abs_pow]
  have hd (t : Fin j) : |d t| ≤ (2:ℚ)^k + 1 := by
    have hp := generatedPredictor_abs_le_pow_k sign hwidth (e t)
    dsimp only [d]
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℚ) < 2)]
    apply (div_le_iff₀ (by norm_num : (0:ℚ) < 2)).2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hq, mul_one, abs_of_pos (by norm_num : (0:ℚ) < 2)]
    have h0 : 0 ≤ (2:ℚ)^k := by positivity
    change |p (e t)| ≤ (2:ℚ)^k at hp
    linarith
  have hr (t : Fin j) : |r t| ≤ ((2:ℚ)^k + 1) * B := by
    dsimp only [r]
    rw [abs_mul]
    refine mul_le_mul ?_ (hX _) (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans ?_
    rw [hq]
    exact add_le_add (generatedPredictor_abs_le_pow_k sign hwidth (e t)) le_rfl
  have hf : |f i| ≤ E := by
    change |∑ t : Fin j, L t i * (d t * r t)| ≤ _
    calc
      _ ≤ ∑ t : Fin j, |L t i * (d t * r t)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin j, (1 + (walshShiftCount k : ℚ))^j * (((2:ℚ)^k + 1)^2 * B) := by
        apply Finset.sum_le_sum
        intro t _
        rw [abs_mul, abs_mul, pow_two, mul_assoc ((2:ℚ)^k + 1)]
        exact mul_le_mul (decoder_nat_bound e (walshTapeRepairPositions_fit k sign) t i)
          (mul_le_mul (hd t) (hr t) (abs_nonneg _) (by positivity)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = E := by simp [E, nsmul_eq_mul]
  refine ⟨hf, ?_⟩
  change |q * f i| ≤ E
  rw [abs_mul, hq, one_mul]
  exact hf

/-- The one-decoder magnitude factor fits in five width exponents at the
existing cutoff. The estimate uses the budget for the actual repair count. -/
theorem walshExactCorrection_gain (k : ℕ) (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (j : ℕ) (hj : j ≤ walshRepairChecks k) :
    (j : ℚ) * (1 + (walshShiftCount k : ℚ))^j * ((2:ℚ)^k + 1)^2 ≤ (2:ℚ)^(5*k) := by
  let b := 6 * walshShiftDegree k ^ 2
  have hc : b * walshRepairChecks k + 2 + b ≤ k := criterion_of_log_two k hx
  have hk : 2 ≤ k := by omega
  have hbj := Nat.mul_le_mul_left b hj
  have hb : 1 ≤ b := by
    dsimp [b]
    have hd := two_le_shiftDegree k
    have hh : 0 < walshShiftDegree k ^ 2 := pow_pos (by omega) _
    omega
  have hjs : j ≤ b*j := by simpa using Nat.mul_le_mul_right j hb
  have hw : (walshShiftCount k : ℚ) = 2^b := by rw [shiftCount_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hwb : (1:ℚ) ≤ 2^b := one_le_pow₀ (by norm_num)
  have hj' : (j:ℚ) ≤ (2:ℚ)^b := by
    rw [← hw]
    exact_mod_cast hj.trans (repairChecks_le_shiftCount k)
  have hC : (1+(walshShiftCount k : ℚ))^j ≤ (2:ℚ)^((b+1)*j) := by
    rw [hw, pow_mul (2:ℚ) (b+1) j, pow_succ (2:ℚ) b]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hD : (2:ℚ)^k + 1 ≤ (2:ℚ)^(k+1) := by
    have h : (1:ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith
  calc
    _ ≤ (2:ℚ)^b * (2:ℚ)^((b+1)*j) * ((2:ℚ)^(k+1))^2 := by gcongr
    _ = (2:ℚ)^(b + (b+1)*j + (k+1)*2) := by rw [← pow_mul (2:ℚ) (k+1) 2, ← pow_add, ← pow_add]
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- The concrete generated exact solver multiplies a pointwise spectral
magnitude bound by at most `2^(5k)` in either output. -/
theorem generatedWalshExactCorrection_dyadicMagnitude (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) (hwidth : walshPredictorBits k ≤ k)
    (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (X : Fin (walshShiftCount k) → ℚ) (B : ℚ) (hB : 0 ≤ B)
    (hX : ∀ j, |X j| ≤ B) (i : Fin (walshRepairChecks k)) :
    let ρ := fun j : Fin (walshShiftCount k) => (j.val : ℚ)
    let e := walshTapeRepairEmbedding k sign
    let p := generatedWalshRepairPredictorValue k sign
    let q : ℚ := querySign sign
    let H := repairCheck ρ (walshRepairChecks k)
    let out := binaryHermiteCorrection ρ p q e (walshTapeRepairPositions_fit k sign)
      (H *ᵥ (p * X), H *ᵥ X)
    |out.1 i| ≤ (2:ℚ)^(5*k) * B ∧ |out.2 i| ≤ (2:ℚ)^(5*k) * B := by
  let j := (walshTapeRepairPositions k sign).length
  have h := generatedWalshExactCorrection_magnitude k sign hwidth X B hB hX i
  have hgain := mul_le_mul_of_nonneg_right
    (walshExactCorrection_gain k hx j (walshTapeRepairPositions_fit k sign)) hB
  simp only [mul_assoc] at hgain
  exact ⟨h.1.trans hgain, h.2.trans hgain⟩

#print axioms generatedWalshExactCorrection_dyadicMagnitude
#print axioms walshExactCorrection_gain
#print axioms generatedWalshExactCorrection_magnitude
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

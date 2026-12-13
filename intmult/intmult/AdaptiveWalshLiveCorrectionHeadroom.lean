/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshExactCorrectionMagnitude

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.LinearAlgebra.FiniteFourier Matrix
open private asRecord from AdaptiveWalshMomentPacket
open private querySign from AdaptiveWalshHermite

/-- From the live source norm and node volume, the actual spectrum in either
component has magnitude at most `2^(18k)` at every frequency. -/
theorem walshLiveSpectrum_headroom {a W k : ℕ} {s : Shape} (part : Bool)
    (hl : 0 < s.level) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ)^(16*k))
    (g : ℕ) (hg : g < groups W s) (t : Fin s.suff) (z : NodeAddress a s)
    (j : Fin (walshShiftCount k)) :
    |walshLiveSpectrum part width x g t z j| ≤ (2:ℚ)^(18*k) := by
  let X : NodeAddress a s → ℚ := fun u => if part then walshOrdinalBankRe width x g t j u
    else walshOrdinalBankIm width x g t j u
  have hcell (u : NodeAddress a s) : |X u| ≤ (2:ℚ)^(16*k) := by
    have hn : rowPos a s g u t < count (a+1) s := by
      exact rowPos_lt_count s hl g u t hg
    have hb : ‖value k (asRecord width (x j (rowPos a s g u t)))‖ ≤ (2:ℝ)^(16*k) := by
      rw [value_asRecord]
      exact (nodeValues_entry_le (x j) hn).trans (hsrc j)
    have hre := (Complex.abs_re_le_norm _).trans hb
    have him := (Complex.abs_im_le_norm _).trans hb
    rw [walshOrdinalValue_eq width x g t j u] at hre him
    cases part
    · simp [Complex.mul_im] at him
      exact_mod_cast him
    · simp [Complex.mul_re] at hre
      exact_mod_cast hre
  have he : walshLiveSpectrum part width x g t z j =
      ∑ u, Plan.walshMatrix (a+1) ((a+1)^(s.level-1)) z u * X u := by
    cases part <;> exact walshCheckSample_eq_sum _ _ _
  rw [he]
  have hc : (Fintype.card (NodeAddress a s) : ℚ) ≤ (2:ℚ)^(2*k) := by
    exact_mod_cast (walshInverseAddress_le_count a s hl).trans hvol
  calc
    _ ≤ ∑ u, |Plan.walshMatrix (a+1) ((a+1)^(s.level-1)) z u * X u| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : NodeAddress a s, (2:ℚ)^(16*k) := by
      apply Finset.sum_le_sum
      intro u _
      rw [abs_mul]
      exact (mul_le_mul (walshInverseEntry_abs_le_one z u) (hcell u)
        (abs_nonneg _) (by norm_num : (0:ℚ) ≤ 1)).trans_eq (one_mul _)
    _ = (Fintype.card (NodeAddress a s) : ℚ) * (2:ℚ)^(16*k) := by simp [nsmul_eq_mul]
    _ ≤ (2:ℚ)^(2*k) * (2:ℚ)^(16*k) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

set_option maxHeartbeats 1200000 in
/-- Exact correction coefficients for the live spectra are bounded by
`2^(23k)` in either output and either stored component. -/
theorem walshLiveExactCorrection_headroom {a W k : ℕ} {s : Shape} (part : Bool)
    (hl : 0 < s.level) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ)^(16*k))
    (sign : Fin (walshQueryCount k) → ZMod 2) (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (g : ℕ) (hg : g < groups W s) (t : Fin s.suff) (z : NodeAddress a s)
    (i : Fin (walshRepairChecks k)) :
    let out := binaryHermiteCorrection (fun b => (b.val : ℚ))
      (generatedWalshRepairPredictorValue k sign) (querySign sign : ℚ)
      (walshTapeRepairEmbedding k sign) (walshTapeRepairPositions_fit k sign)
      ((fun l => walshRationalWeightedCheck part width x sign l g t z),
        (fun l => if part then walshLiveCheckRe width x l g t z else walshLiveCheckIm width x l g t z))
    |out.1 i| ≤ (2:ℚ)^(23*k) ∧ |out.2 i| ≤ (2:ℚ)^(23*k) := by
  dsimp only
  rw [walshLiveReferenceChecks_eq]
  have h := generatedWalshExactCorrection_dyadicMagnitude k sign
    (walshPredictorBits_le_of_clog k (by omega)) hx (walshLiveSpectrum part width x g t z)
    ((2:ℚ)^(18*k)) (by positivity) (walshLiveSpectrum_headroom part hl hvol width x hsrc g hg t z) i
  rw [← pow_add, show 5*k + 18*k = 23*k by omega] at h
  exact h

#print axioms walshLiveExactCorrection_headroom
#print axioms walshLiveSpectrum_headroom
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

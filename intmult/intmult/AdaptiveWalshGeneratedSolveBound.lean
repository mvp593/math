/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshLagrangeBound
import AdaptiveWalshFitPredictor
import AdaptiveWalshTapeRepairSolve

namespace AdaptiveTape
open Matrix
open private querySign from AdaptiveWalshHermite

private theorem decoder_nat_bound {j w s : ℕ} (e : Fin j ↪ Fin w) (hjs : j ≤ s)
    (b : Fin j) (t : Fin s) :
    |lagrangeCheckDecode (fun u => ((e u).val : ℚ)) hjs b t| ≤ (1+(w : ℚ))^j := by
  rw [lagrangeCheckDecode_entry]
  split
  · rename_i ht
    refine lagrangeCoefficients_abs_le (fun u : Fin j => ((e u).val : ℚ))
      (w : ℚ) (Nat.cast_nonneg w) ?_ ?_ b ⟨t.val, ht⟩
    · intro u
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (e u).isLt.le
    · intro u v hne
      have hne' : (e u).val ≠ (e v).val := fun h => hne (e.injective (Fin.ext h)).symm
      rcases lt_or_gt_of_ne hne' with h | h
      · have h' : ((e u).val : ℚ) + 1 ≤ (e v).val := by exact_mod_cast h
        have hh : ((e u).val : ℚ) - (e v).val ≤ 0 := by linarith
        rw [abs_of_nonpos hh]
        linarith
      · have h' : ((e v).val : ℚ) + 1 ≤ (e u).val := by exact_mod_cast h
        have hh : 0 ≤ ((e u).val : ℚ) - (e v).val := by linarith
        rw [abs_of_nonneg hh]
        linarith
  · rw [abs_zero]
    positivity

set_option maxHeartbeats 1200000 in
/-- A concrete row bound for the matrix of the generated repair solver.
The nodes and diagonal are those of the actual repair embedding. -/
theorem generatedWalshCorrection_row_bound (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) (hwidth : walshPredictorBits k ≤ k)
    (i : Fin (walshRepairChecks k)) :
    let e := walshTapeRepairEmbedding k sign
    let j := (walshTapeRepairPositions k sign).length
    let L := lagrangeCheckDecode (fun b => ((e b).val : ℚ)) (walshTapeRepairPositions_fit k sign)
    let d := fun b => -(generatedWalshRepairPredictorValue k sign (e b) + 2 * (querySign sign : ℚ)) / 2
    let C : ℚ := (1 + walshShiftCount k)^j
    (∑ t, |(Lᵀ * Matrix.diagonal d * L) i t|) ≤
      (walshRepairChecks k : ℚ) * (j * (C * ((2:ℚ)^k + 1) * C)) := by
  intro e j L d C
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine correctionMatrix_row_bound L d C ((2:ℚ)^k + 1) hC (by positivity) ?_ ?_ i
  · exact decoder_nat_bound e (walshTapeRepairPositions_fit k sign)
  · intro b
    have hp := generatedPredictor_abs_le_pow_k sign hwidth (e b)
    have hz : |(querySign sign : ℚ)| = 1 := by simp [querySign, abs_pow]
    dsimp only [d]
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℚ) < 2)]
    apply (div_le_iff₀ (by norm_num : (0:ℚ) < 2)).2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hz, mul_one, abs_of_pos (by norm_num : (0:ℚ) < 2)]
    have hk : 0 ≤ (2:ℚ)^k := by positivity
    linarith

set_option maxHeartbeats 1200000 in
/-- Both outputs of the generated Hermite solve obey the explicit error
budget for independently perturbed predictor-weighted and plain checks. -/
theorem generatedWalshCorrection_error (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) (hwidth : walshPredictorBits k ≤ k)
    (px x px₀ x₀ : Fin (walshRepairChecks k) → ℚ) (ε δ : ℚ)
    (hp : ∀ t, |px t - px₀ t| ≤ ε) (hx : ∀ t, |x t - x₀ t| ≤ δ)
    (i : Fin (walshRepairChecks k)) :
    let e := walshTapeRepairEmbedding k sign
    let j := (walshTapeRepairPositions k sign).length
    let z : ℚ := querySign sign
    let solve := binaryHermiteCorrection (fun b => (b.val : ℚ))
      (generatedWalshRepairPredictorValue k sign) z e (walshTapeRepairPositions_fit k sign)
    let C : ℚ := (1 + walshShiftCount k)^j
    let E := (walshRepairChecks k : ℚ) * (j * (C * ((2:ℚ)^k + 1) * C)) * (ε + δ)
    |(solve (px,x)).1 i - (solve (px₀,x₀)).1 i| ≤ E ∧
      |(solve (px,x)).2 i - (solve (px₀,x₀)).2 i| ≤ E := by
  intro e j z solve C E
  let L := lagrangeCheckDecode (fun b => ((e b).val : ℚ)) (walshTapeRepairPositions_fit k sign)
  let d := fun b => -(generatedWalshRepairPredictorValue k sign (e b) + 2*z) / 2
  let M := Lᵀ * Matrix.diagonal d * L
  have hsolve (p q : Fin (walshRepairChecks k) → ℚ) :
      solve (p,q) = (M *ᵥ (p - z • q), z • (M *ᵥ (p - z • q))) :=
    binaryHermiteCorrection_matrix (fun b => (b.val : ℚ)) _ z e _ (p,q)
  rw [hsolve, hsolve]
  have hz : |z| = 1 := by simp [z, querySign, abs_pow]
  have hnonneg : 0 ≤ ε + δ :=
    add_nonneg ((abs_nonneg _).trans (hp i)) ((abs_nonneg _).trans (hx i))
  have hrow := generatedWalshCorrection_row_bound k sign hwidth i
  have hfirst : |(M *ᵥ (px - z • x)) i - (M *ᵥ (px₀ - z • x₀)) i| ≤ E :=
    (mulVec_residual_error M z hz.le px x px₀ x₀ ε δ hp hx i).trans
      (mul_le_mul_of_nonneg_right hrow hnonneg)
  refine ⟨hfirst, ?_⟩
  change |z * (M *ᵥ (px - z • x)) i - z * (M *ᵥ (px₀ - z • x₀)) i| ≤ E
  rw [← mul_sub, abs_mul, hz, one_mul]
  exact hfirst

#print axioms generatedWalshCorrection_row_bound
#print axioms generatedWalshCorrection_error
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptivePrecisionSchedule

namespace AdaptiveTape

/-- The packed grid has enough precision for the guarded Walsh trajectory,
including the dimension factor and amplification over partial intervals. -/
theorem guardedWalsh_fixedPoint_precision {ι : Type*} [Fintype ι]
    (op : ℕ → EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
    (traj : ℕ → EuclideanSpace ℂ ι) (N k : ℕ)
    (hk : 1 ≤ k) (count : (N : ℝ) ≤ 2^k) (volume : (Fintype.card ι : ℝ) ≤ 2^(2*k))
    (input : ‖traj 0‖ ≤ (2 : ℝ)^(13*k))
    (gain : ∀ j ≤ N, ∀ i ≤ j, ‖exactInterval op i (j-i)‖ ≤ (2 : ℝ)^k)
    (localFault : ∀ i < N, ‖traj i‖ ≤ (2 : ℝ)^(16*k) → ∀ a : ι,
      ‖(traj (i+1) - op i (traj i)) a‖ ≤ (1 + ‖traj i‖) / (2 : ℝ)^(70*k)) :
    ∀ j ≤ N, ‖traj j‖ ≤ (2 : ℝ)^(16*k) ∧
      ‖traj j - exactInterval op 0 j (traj 0)‖ < 1 / (2 : ℝ)^(50*k) := by
  let u := (1 + (2 : ℝ)^(16*k)) / (2 : ℝ)^(70*k)
  let δ := (2 : ℝ)^k * u
  have hδ : 0 ≤ δ := by dsimp [δ, u]; positivity
  have localNorm (i : ℕ) (hi : i < N) (hg : ‖traj i‖ ≤ (2 : ℝ)^(16*k)) :
      ‖traj (i+1) - op i (traj i)‖ ≤ δ := by
    let z := traj (i+1) - op i (traj i)
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hz : ‖z‖ ≤ Real.sqrt (Fintype.card ι) * u := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
      calc
        ∑ a, ‖z a‖ ^ 2 ≤ ∑ _a : ι, u ^ 2 := by
          refine Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
          exact (localFault i hi hg a).trans (div_le_div_of_nonneg_right
            (add_le_add_right hg 1) (by positivity))
        _ = _ := by simp
    have hdim : Real.sqrt (Fintype.card ι) ≤ (2 : ℝ)^k := by
      refine (Real.sqrt_le_sqrt volume).trans_eq ?_
      rw [Nat.mul_comm, pow_mul, Real.sqrt_sq (by positivity)]
    exact hz.trans (mul_le_mul_of_nonneg_right hdim hu)
  have htotal : (N : ℝ) * ((2 : ℝ)^k * δ) < 1 / (2 : ℝ)^(50*k) := by
    have ht : (1 : ℝ) < 2^(16*k) := one_lt_pow₀ (by norm_num) (by omega)
    have hsum : 1 + (2 : ℝ)^(16*k) < 2^(16*k+1) := by rw [pow_succ]; linarith
    calc
      _ ≤ (2 : ℝ)^k * ((2 : ℝ)^k * δ) := mul_le_mul_of_nonneg_right count (by positivity)
      _ = (2 : ℝ)^(3*k) * u := by
        dsimp [δ]
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, show k+k+k=3*k by omega]
      _ < (2 : ℝ)^(3*k) * ((2 : ℝ)^(16*k+1) / (2 : ℝ)^(70*k)) := by
        exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hsum (by positivity)) (by positivity)
      _ ≤ _ := by
        rw [← mul_div_assoc, ← pow_add]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        rw [← pow_add, one_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hunit : 1 / (2 : ℝ)^(50*k) ≤ 1 :=
    (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have hM : (2 : ℝ)^(14*k) + 1 ≤ 2^(16*k) := by
    have hp : (2 : ℝ)^(14*k) ≤ 2^(16*k-1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : (1 : ℝ) ≤ 2^(16*k-1) := one_le_pow₀ (by norm_num)
    rw [show 16*k=(16*k-1)+1 by omega, pow_succ]
    linarith
  have hex (j : ℕ) (hj : j ≤ N) : ‖exactInterval op 0 j (traj 0)‖ ≤ (2 : ℝ)^(14*k) := by
    calc
      _ ≤ ‖exactInterval op 0 j‖ * ‖traj 0‖ := (exactInterval op 0 j).le_opNorm _
      _ ≤ (2 : ℝ)^k * (2 : ℝ)^(13*k) :=
        mul_le_mul (by simpa using gain j hj 0 (Nat.zero_le j)) input (norm_nonneg _) (by positivity)
      _ = _ := by rw [← pow_add, show k+13*k=14*k by omega]
  intro j hj
  have margin : (2 : ℝ)^(14*k) + (N : ℝ) * ((2 : ℝ)^k * δ) ≤ (2 : ℝ)^(16*k) := by
    linarith [htotal.le, hunit, hM]
  have bound := guardedInterval_fault_bound op traj N (by positivity) hδ margin hex
    (fun t ht i hi => gain t ht (i+1) hi) localNorm j hj
  have hcast : (j : ℝ) ≤ N := by exact_mod_cast hj
  exact ⟨bound.1, (bound.2.trans (mul_le_mul_of_nonneg_right hcast (by positivity))).trans_lt htotal⟩

/-- Use the nested span of the emitted action stream to obtain the interval
gain required by the packed-grid estimate. -/
theorem nestedWalsh_fixedPoint_precision {ι : Type*} [Fintype ι]
    (op : ℕ → EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
    (traj : ℕ → EuclideanSpace ℂ ι) (N k : ℕ) {A : ℝ} {B d : ℕ}
    (hk : 1 ≤ k) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h : NestedInterval op A B d 0 N)
    (countBound : ((B^(d+1) : ℕ) : ℝ) ≤ 2^k)
    (gainBound : ((A^B)^(d+1))^2 ≤ 2^k)
    (volume : (Fintype.card ι : ℝ) ≤ 2^(2*k))
    (input : ‖traj 0‖ ≤ (2 : ℝ)^(13*k))
    (localFault : ∀ i < N, ‖traj i‖ ≤ (2 : ℝ)^(16*k) → ∀ a : ι,
      ‖(traj (i+1) - op i (traj i)) a‖ ≤ (1 + ‖traj i‖) / (2 : ℝ)^(70*k)) :
    ∀ j ≤ N, ‖traj j‖ ≤ (2 : ℝ)^(16*k) ∧
      ‖traj j - exactInterval op 0 j (traj 0)‖ < 1 / (2 : ℝ)^(50*k) := by
  have bounds := nestedInterval_bounds op hA hB h
  refine guardedWalsh_fixedPoint_precision op traj N k hk
    ((Nat.cast_le.mpr bounds.1).trans countBound) volume input ?_ localFault
  intro j hj i hij
  simpa only [Nat.zero_add] using (bounds.2.2.2 i j hij hj).trans gainBound

#print axioms guardedWalsh_fixedPoint_precision
#print axioms nestedWalsh_fixedPoint_precision

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Fault propagation for Section 4. Partial intervals can amplify errors;
using the bound for a whole interval once per fault avoids multiplying that
bound at each ordinary instruction. -/
namespace AdaptiveTape

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Execute `len` exact instructions, beginning at instruction `start`. -/
def exactInterval (op : ℕ → E →L[ℝ] E) (start : ℕ) : ℕ → E →L[ℝ] E
  | 0 => ContinuousLinearMap.id ℝ E
  | len + 1 => (op (start + len)).comp (exactInterval op start len)

/-- A cut in an instruction interval is a composition of the two subintervals.
This allows gain certificates to contract complete child calls. -/
theorem exactInterval_append (op : ℕ → E →L[ℝ] E) (start m n : ℕ) :
    exactInterval op start (m + n) =
      (exactInterval op (start + m) n).comp (exactInterval op start m) := by
  induction n with
  | zero => ext x; simp [exactInterval]
  | succ n ih =>
    rw [Nat.add_succ, exactInterval, exactInterval, ih, Nat.add_assoc]
    rfl

/-- Exact additive-fault expression at every prefix, with each fault
transported over just the suffix following its own instruction. -/
theorem exactInterval_fault_sum (op : ℕ → E →L[ℝ] E) (traj : ℕ → E) (n : ℕ) :
    traj n - exactInterval op 0 n (traj 0) =
      ∑ i ∈ Finset.range n, exactInterval op (i + 1) (n - (i + 1))
        (traj (i + 1) - op i (traj i)) := by
  induction n with
  | zero => simp [exactInterval]
  | succ n ih =>
    rw [exactInterval, Finset.sum_range_succ]
    simp only [Nat.zero_add, ContinuousLinearMap.comp_apply, Nat.sub_self, exactInterval,
      ContinuousLinearMap.id_apply]
    have hsum : (∑ i ∈ Finset.range n, exactInterval op (i + 1) (n + 1 - (i + 1))
        (traj (i + 1) - op i (traj i))) =
        op n (∑ i ∈ Finset.range n, exactInterval op (i + 1) (n - (i + 1))
          (traj (i + 1) - op i (traj i))) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have il := Finset.mem_range.mp hi
      rw [show n + 1 - (i + 1) = (n - (i + 1)) + 1 by omega, exactInterval,
        ContinuousLinearMap.comp_apply, show i + 1 + (n - (i + 1)) = n by omega]
    rw [hsum, ← ih, map_sub]
    abel

theorem exactInterval_fault_bound (op : ℕ → E →L[ℝ] E) (traj : ℕ → E) (n : ℕ)
    {K δ : ℝ} (hK : 0 ≤ K)
    (gain : ∀ i < n, ‖exactInterval op (i+1) (n-(i+1))‖ ≤ K)
    (localFault : ∀ i < n, ‖traj (i+1) - op i (traj i)‖ ≤ δ) :
    ‖traj n - exactInterval op 0 n (traj 0)‖ ≤ n * (K * δ) := by
  rw [exactInterval_fault_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range n, K * δ := by
      apply Finset.sum_le_sum
      intro i hi
      have il := Finset.mem_range.mp hi
      exact ((exactInterval op (i+1) (n-(i+1))).le_opNorm _).trans
        (mul_le_mul (gain i il) (localFault i il) (norm_nonneg _) hK)
    _ = _ := by simp

/-- Close the first-overflow argument for all reached prefixes. The local
rounding contract need only hold inside the input guard `R`. `M` bounds the
exact internal states, not the represented trajectory. -/
theorem guardedInterval_fault_bound (op : ℕ → E →L[ℝ] E) (traj : ℕ → E) (N : ℕ)
    {K δ M R : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (margin : M + N * (K * δ) ≤ R)
    (exactBound : ∀ j ≤ N, ‖exactInterval op 0 j (traj 0)‖ ≤ M)
    (gain : ∀ j ≤ N, ∀ i < j, ‖exactInterval op (i+1) (j-(i+1))‖ ≤ K)
    (localFault : ∀ i < N, ‖traj i‖ ≤ R → ‖traj (i+1) - op i (traj i)‖ ≤ δ) :
    ∀ j ≤ N, ‖traj j‖ ≤ R ∧ ‖traj j - exactInterval op 0 j (traj 0)‖ ≤ j * (K * δ) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have diff := exactInterval_fault_bound op traj j hK (gain j hj)
      (fun i hi => localFault i (hi.trans_le hj) (ih i hi (hi.le.trans hj)).1)
    refine ⟨?_, diff⟩
    have leN : (j : ℝ) ≤ N := by exact_mod_cast hj
    calc
      ‖traj j‖ = ‖(traj j - exactInterval op 0 j (traj 0)) + exactInterval op 0 j (traj 0)‖ := by
        rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ R := by
        have h := mul_le_mul_of_nonneg_right leN (mul_nonneg hK hδ)
        linarith [exactBound j hj]

/-- An explicit precision margin for the draft's coarse exponential bounds.
The input guard is in norm, so it also bounds individual Euclidean coordinates.
The constants leave room for the boundary accuracy of the pinned convolution. -/
theorem guardedWalsh_precision (op : ℕ → E →L[ℝ] E) (traj : ℕ → E) (N k : ℕ)
    (hk : 1 ≤ k) (count : (N : ℝ) ≤ 2^k) (input : ‖traj 0‖ ≤ (2 : ℝ)^(13*k))
    (gain : ∀ j ≤ N, ∀ i ≤ j, ‖exactInterval op i (j-i)‖ ≤ (2 : ℝ)^k)
    (localFault : ∀ i < N, ‖traj i‖ ≤ (2 : ℝ)^(16*k) →
      ‖traj (i+1) - op i (traj i)‖ ≤ 1 / (2 : ℝ)^(80*k)) :
    ∀ j ≤ N, ‖traj j‖ ≤ (2 : ℝ)^(16*k) ∧
      ‖traj j - exactInterval op 0 j (traj 0)‖ < 1 / (2 : ℝ)^(50*k) := by
  let δ := 1 / (2 : ℝ)^(80*k)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have htotal : (N : ℝ) * ((2 : ℝ)^k * δ) ≤ 1 / (2 : ℝ)^(78*k) := by
    calc
      _ ≤ (2 : ℝ)^k * ((2 : ℝ)^k * δ) := mul_le_mul_of_nonneg_right count (by positivity)
      _ = _ := by
        rw [← mul_assoc, ← pow_add]
        dsimp [δ]
        rw [show 80*k = (k+k) + 78*k by omega, pow_add]
        field_simp
        rw [pow_two, ← pow_add, ← pow_add]
  have hsmall : 1 / (2 : ℝ)^(78*k) < 1 / (2 : ℝ)^(50*k) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  have hunit : 1 / (2 : ℝ)^(50*k) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    exact one_le_pow₀ (by norm_num)
  have hM : (2 : ℝ)^(14*k) + 1 ≤ (2 : ℝ)^(16*k) := by
    have hp : (2 : ℝ)^(14*k) ≤ (2 : ℝ)^(16*k - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : (1 : ℝ) ≤ (2 : ℝ)^(16*k - 1) := one_le_pow₀ (by norm_num)
    rw [show 16*k = (16*k - 1) + 1 by omega, pow_succ]
    linarith
  have hex (j : ℕ) (hj : j ≤ N) : ‖exactInterval op 0 j (traj 0)‖ ≤ (2 : ℝ)^(14*k) := by
    calc
      _ ≤ ‖exactInterval op 0 j‖ * ‖traj 0‖ := (exactInterval op 0 j).le_opNorm _
      _ ≤ (2 : ℝ)^k * (2 : ℝ)^(13*k) := by
        exact mul_le_mul (by simpa using gain j hj 0 (Nat.zero_le j)) input (norm_nonneg _) (by positivity)
      _ = _ := by rw [← pow_add, show k + 13*k = 14*k by omega]
  have hm : (2 : ℝ)^(14*k) + (N : ℝ) * ((2 : ℝ)^k * δ) ≤ (2 : ℝ)^(16*k) := by
    linarith [htotal, hsmall.le, hunit, hM]
  intro j hj
  have b := guardedInterval_fault_bound op traj N (by positivity) hδ hm hex
    (fun j hj i hi => gain j hj (i+1) hi) localFault j hj
  have hcast : (j : ℝ) ≤ N := by exact_mod_cast hj
  exact ⟨b.1, ((b.2.trans (mul_le_mul_of_nonneg_right hcast (by positivity))).trans htotal).trans_lt hsmall⟩

end

/-- Convert a local coordinate estimate (including coefficient and grid
rounding) into the full Euclidean trajectory guarantee. The allowed padded
array has up to `2^(2*k)` coordinates, including all live roles. -/
theorem guardedWalsh_grid_precision {ι : Type*} [Fintype ι]
    (op : ℕ → EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
    (traj : ℕ → EuclideanSpace ℂ ι) (N k : ℕ)
    (hk : 1 ≤ k) (count : (N : ℝ) ≤ 2^k) (volume : (Fintype.card ι : ℝ) ≤ 2^(2*k))
    (input : ‖traj 0‖ ≤ (2 : ℝ)^(13*k))
    (gain : ∀ j ≤ N, ∀ i ≤ j, ‖exactInterval op i (j-i)‖ ≤ (2 : ℝ)^k)
    (localFault : ∀ i < N, ‖traj i‖ ≤ (2 : ℝ)^(16*k) → ∀ a : ι,
      ‖(traj (i+1) - op i (traj i)) a‖ ≤ (1 + ‖traj i‖) / (2 : ℝ)^(100*k)) :
    ∀ j ≤ N, ‖traj j‖ ≤ (2 : ℝ)^(16*k) ∧
      ‖traj j - exactInterval op 0 j (traj 0)‖ < 1 / (2 : ℝ)^(50*k) := by
  refine guardedWalsh_precision op traj N k hk count input gain ?_
  intro i hi hg
  let z := traj (i+1) - op i (traj i)
  let u := (1 + ‖traj i‖) / (2 : ℝ)^(100*k)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hz : ‖z‖ ≤ Real.sqrt (Fintype.card ι) * u := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
    calc
      ∑ a, ‖z a‖ ^ 2 ≤ ∑ _a : ι, u ^ 2 :=
        Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (localFault i hi hg a) _
      _ = _ := by simp
  have hdim : Real.sqrt (Fintype.card ι) ≤ (2 : ℝ)^k := by
    refine (Real.sqrt_le_sqrt volume).trans_eq ?_
    rw [Nat.mul_comm, pow_mul, Real.sqrt_sq (by positivity)]
  calc
    _ ≤ (2 : ℝ)^k * u := hz.trans (mul_le_mul_of_nonneg_right hdim hu)
    _ ≤ (2 : ℝ)^k * ((2 : ℝ)^(16*k+1) / (2 : ℝ)^(100*k)) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ)^(16*k) := one_le_pow₀ (by norm_num)
      dsimp [u]
      gcongr
      rw [pow_succ]
      linarith
    _ ≤ 1 / (2 : ℝ)^(80*k) := by
      rw [← mul_div_assoc, ← pow_add]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      rw [← pow_add, one_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

#print axioms guardedWalsh_grid_precision
#print axioms guardedWalsh_precision
#print axioms exactInterval_fault_sum
#print axioms guardedInterval_fault_bound

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

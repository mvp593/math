import Submission.Record.Target
import Submission.OAI.Combinatorics.ProgressionColoring.UniformTransfer

namespace OAI.QuantitativeVanDerWaerden

/-- This is the remaining construction interface, not the record theorem.
The proof uses the pinned carry-aware digit product, with `K` chosen before `r`. -/
theorem uniformTarget_of_cyclic {c : ℝ} (h : CyclicLowerBound c) : UniformTarget c :=
  uniform_lower_of_cyclicLowerBound h

/-- A proved one-ninth target implies the exact fixed-coefficient statement
used by the trusted leaderboard challenge. The challenge model and `W` are
unchanged; only the exponent is weakened. -/
theorem trustedUniformLowerBound_of_oneNinth
    (h : UniformTarget (1 / 9 : ℝ)) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ r ≥ 2,
      (k : ℝ) ^ ((1 / 100000 : ℝ) * k * (Nat.log 2 r : ℝ)) <
        (W r k : ℝ) := by
  obtain ⟨K, hK⟩ := h
  refine ⟨max K 2, ?_⟩
  intro k hk r hr
  have hkK : K ≤ k := (le_max_left K 2).trans hk
  have hk2 : 2 ≤ k := (le_max_right K 2).trans hk
  have hexp : (1 / 100000 : ℝ) * k * (Nat.log 2 r : ℝ) ≤
      (1 / 9 : ℝ) * k * (Nat.log 2 r : ℝ) := by
    have hc : (1 / 100000 : ℝ) ≤ 1 / 9 := by norm_num
    have hkR : (0 : ℝ) ≤ k := by positivity
    have hlog : (0 : ℝ) ≤ (Nat.log 2 r : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc hkR) hlog
  have hk1 : 1 ≤ k := by omega
  have hpow := Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ (k : ℝ) by exact_mod_cast hk1) hexp
  calc
    _ ≤ (k : ℝ) ^ ((1 / 9 : ℝ) * k * (Nat.log 2 r : ℝ)) := hpow
    _ < (W r k : ℝ) := hK k hkK r hr

/-- The precise trusted challenge conclusion follows directly from the
one-ninth cyclic construction interface. -/
theorem trustedUniformLowerBound_of_cyclicOneNinth
    (h : CyclicLowerBound (1 / 9 : ℝ)) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ r ≥ 2,
      (k : ℝ) ^ ((1 / 100000 : ℝ) * k * (Nat.log 2 r : ℝ)) <
        (W r k : ℝ) := by
  exact trustedUniformLowerBound_of_oneNinth (uniformTarget_of_cyclic h)

end OAI.QuantitativeVanDerWaerden

import MediumPNTLiIdentity
import Artin.PrimeDistribution
import LogarithmicIntegralIncrementBound

/-- Recenter the uniform real-endpoint PNT estimate at the archive's strict
prime prefix and its `Li(N)` convention. -/
theorem mediumPNT_archived_global_Li_prefix_bound (A : ℝ) (hA : 0 ≤ A) :
    ∃ T₀ : ℝ, 4 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ N : ℕ,
      3 ≤ N → (N : ℝ) ≤ T →
      |(Nat.primeCounting (N - 1) : ℝ) - Artin.PrimeDistribution.logarithmicIntegral N| ≤
        2 ^ A * T / (Real.log T) ^ A + 1 / Real.log 2 := by
  obtain ⟨T₀, hT₀, huniform⟩ :=
    mediumPNT_primeCounting_log_integral_uniform_prefix_bound A hA
  refine ⟨max T₀ 4, le_max_right _ _, ?_⟩
  intro T hT N hN hNT
  have hlarge : T₀ ≤ T := le_trans (le_max_left _ _) hT
  let n : ℕ := N - 1
  have hn2 : 2 ≤ n := by dsimp [n]; omega
  have hnplus : n + 1 = N := by dsimp [n]; omega
  have hnT : (n : ℝ) ≤ T := by
    have hcast : (n : ℝ) ≤ N := by dsimp [n]; exact_mod_cast Nat.sub_le N 1
    exact hcast.trans hNT
  have hmain := huniform T (n : ℝ) hlarge (by exact_mod_cast hn2) hnT
  have hliNprev : Artin.PrimeDistribution.logarithmicIntegral n =
      ∫ t in (2:ℝ)..(n:ℝ), 1 / Real.log t := by
    rw [Artin.PrimeDistribution.logarithmicIntegral]
    have hnreal : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn2
    rw [max_eq_right hnreal]
    simp [one_div]
  have hpiCast : (Nat.primeCounting ⌊(n:ℝ)⌋₊ : ℝ) =
      (Nat.primeCounting n : ℝ) := by simp
  have hinc := PrimitiveRootPrimes.archived_logarithmicIntegral_increment_abs_le n hn2
  have hbound : |(Nat.primeCounting n : ℝ) - Artin.PrimeDistribution.logarithmicIntegral n| ≤
      2 ^ A * T / (Real.log T) ^ A := by
    rw [hliNprev]
    simpa [Real.norm_eq_abs, hpiCast] using hmain
  have hlogn : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hinv : 1 / Real.log (n:ℝ) ≤ 1 / Real.log 2 := by
    apply (div_le_div_iff₀ hlogn hlog2).2
    have hlogle : Real.log 2 ≤ Real.log (n:ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
    nlinarith [hlogle]
  calc
    |(Nat.primeCounting (N - 1) : ℝ) - Artin.PrimeDistribution.logarithmicIntegral N| =
        |(Nat.primeCounting n : ℝ) - Artin.PrimeDistribution.logarithmicIntegral (n + 1)| := by
          simp [n, hnplus]
    _ ≤ |(Nat.primeCounting n : ℝ) - Artin.PrimeDistribution.logarithmicIntegral n| +
        |Artin.PrimeDistribution.logarithmicIntegral n -
          Artin.PrimeDistribution.logarithmicIntegral (n + 1)| := abs_sub_le _ _ _
    _ = |(Nat.primeCounting n : ℝ) - Artin.PrimeDistribution.logarithmicIntegral n| +
        |Artin.PrimeDistribution.logarithmicIntegral (n + 1) -
          Artin.PrimeDistribution.logarithmicIntegral n| := by
            congr 1 <;> rw [abs_sub_comm]
    _ ≤ 2 ^ A * T / (Real.log T) ^ A + 1 / Real.log 2 :=
      add_le_add hbound (hinc.trans (by simpa [one_div] using hinv))

/-- The same recentering bound includes the two small endpoints, where both
strict prime counting and the normalized archive Li integral vanish. -/
theorem mediumPNT_archived_global_Li_all_prefixes (A : ℝ) (hA : 0 ≤ A) :
    ∃ T₀ : ℝ, 4 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ N : ℕ,
      (N : ℝ) ≤ T →
      |(Nat.primeCounting (N - 1) : ℝ) - Artin.PrimeDistribution.logarithmicIntegral N| ≤
        2 ^ A * T / (Real.log T) ^ A + 1 / Real.log 2 := by
  obtain ⟨T₀, hT₀, hlarge⟩ := mediumPNT_archived_global_Li_prefix_bound A hA
  refine ⟨T₀, hT₀, ?_⟩
  intro T hT N hNT
  by_cases hN : 3 ≤ N
  · exact hlarge T hT N hN hNT
  · have hNle : N ≤ 2 := by omega
    have hprime : Nat.primeCounting (N - 1) = 0 :=
      Nat.primeCounting_eq_zero_iff.mpr (by omega)
    have hLi : Artin.PrimeDistribution.logarithmicIntegral N = 0 := by
      rw [Artin.PrimeDistribution.logarithmicIntegral]
      have hcast : (N:ℝ) ≤ 2 := by exact_mod_cast hNle
      rw [max_eq_left hcast]
      simp
    rw [hprime, hLi]
    have hT4 : 4 ≤ T := le_trans hT₀ hT
    have hlog : 0 < Real.log T := Real.log_pos (by linarith)
    have hpow : 0 < (Real.log T) ^ A := Real.rpow_pos_of_pos hlog A
    have hscale : 0 ≤ T / (Real.log T) ^ A := div_nonneg (by linarith) hpow.le
    have hfactor : 0 ≤ (2:ℝ) ^ A := Real.rpow_nonneg (by norm_num) A
    have hlog2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
    simp only [Nat.cast_zero, sub_zero, abs_zero]
    change 0 ≤ (2:ℝ) ^ A * T / (Real.log T) ^ A + 1 / Real.log 2
    exact add_nonneg (div_nonneg (mul_nonneg hfactor (by linarith)) hpow.le)
      (div_nonneg (by norm_num) hlog2.le)

#print axioms mediumPNT_archived_global_Li_prefix_bound
#print axioms mediumPNT_archived_global_Li_all_prefixes

import Artin.RoughPairNormalization
import OAI.NumberTheory.EgyptianFractions.DivisorSquareMean

open Filter

namespace PrimitiveRootPrimes

/-- The classical divisor-square mean estimate needed by the rough-pair
normalization.  The harmonic-cube proof is reused from the local OAI source;
`⌊y⌋` is bounded by `y`, and `1 + log y ≤ 2 log y` eventually. -/
theorem classicalDivisorSquareMoment :
    Artin.RoughPairNormalization.ClassicalDivisorSquareMoment := by
  refine ⟨8, by norm_num, ?_⟩
  refine Filter.Eventually.mono (Filter.eventually_ge_atTop (Real.exp 1)) ?_
  intro y hy
  let N : ℕ := ⌊y⌋₊
  have hy1 : 1 ≤ y := by
    have : 1 ≤ Real.exp 1 := by norm_num
    exact this.trans hy
  have hlog : 1 ≤ Real.log y :=
    (Real.le_log_iff_exp_le (y := y) (by positivity)).2 hy
  have hNpos : 0 < N := by
    dsimp [N]
    exact Nat.floor_pos.mpr hy1
  have hNle : (N : ℝ) ≤ y := by
    dsimp [N]
    exact Nat.floor_le (by linarith : (0:ℝ) ≤ y)
  have hlogN : Real.log (N : ℝ) ≤ Real.log y :=
    Real.log_le_log (by exact_mod_cast hNpos) hNle
  have hlogNnonneg : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hsum :
      (∑ ℓ ∈ Finset.Icc 1 N, (ℓ.divisors.card : ℝ) ^ 2) ≤
        (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := by
    have hs := OAI.Problem337.DivisorSquareMean.sum_card_divisors_sq_le_log N
    have hset : Finset.Icc 1 N = Finset.Ioc 0 N := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    simpa [hset] using hs
  calc
    (∑ ℓ ∈ Finset.Icc 1 ⌊y⌋₊, (ℓ.divisors.card : ℝ) ^ 2)
        = ∑ ℓ ∈ Finset.Icc 1 N, (ℓ.divisors.card : ℝ) ^ 2 := by rfl
    _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := hsum
    _ ≤ y * (2 * Real.log y) ^ 3 := by
      apply mul_le_mul hNle ?_ (by positivity) (by positivity)
      apply pow_le_pow_left₀ (by linarith) ?_ 3
      nlinarith
    _ = 8 * y * (Real.log y) ^ (3 : ℕ) := by ring

end PrimitiveRootPrimes

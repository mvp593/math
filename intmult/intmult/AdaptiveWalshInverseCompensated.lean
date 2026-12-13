/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshInversePreScale

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass

private theorem inverse_axisBudget {a k : ℕ} (ha : a+1 ≤ k) :
    (1 / (2:ℝ)^(69*k)) + ((a+1 : ℕ) : ℝ) * (1 / (2:ℝ)^(68*k)) ≤ 1 / (2:ℝ)^(67*k) := by
  have hk : 1 ≤ k := by omega
  have h : a+1+1 ≤ 2^k := by
    have hpow : ∀ n : ℕ, n+1 ≤ 2^n := by
      intro n
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ]; omega
    exact (Nat.add_le_add_right ha 1).trans (hpow k)
  have h' : ((a+1 : ℕ) : ℝ) + 1 ≤ (2:ℝ)^k := by exact_mod_cast h
  have hp : (2:ℝ)^(68*k) ≤ 2^(69*k) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ 1 / (2:ℝ)^(68*k) + ((a+1 : ℕ) : ℝ) * (1 / (2:ℝ)^(68*k)) :=
      add_le_add_left (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by positivity) hp) _
    _ = (((a+1 : ℕ) : ℝ) + 1) / (2:ℝ)^(68*k) := by ring
    _ ≤ (2:ℝ)^k / (2:ℝ)^(68*k) := div_le_div_of_nonneg_right h' (by positivity)
    _ = _ := by rw [show 68*k = k + 67*k by omega, pow_add]; field_simp

/-- Inverse encoding and all reached axes, including compensation of the
common pre-scale, cost at most `2^(-58k)` at a production ordinal. This bound
is relative to the unscaled *decoded solver* fractions. -/
theorem walshReachedInverse_compensated {a W k : ℕ}
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (q : ℕ → HermiteFraction) (v : ℕ → ℚ)
    (hv : ∀ n < laneCount a W s, hermiteFractionValid (q n))
    (hm : ∀ n < laneCount a W s, |v n| ≤ (2:ℚ)^(23*k))
    (he : ∀ n < laneCount a W s, |hermiteFractionValue (q n) - v n| ≤ 1 / (2:ℚ)^(58*k))
    (g : ℕ) (hg : g < groups W s) (t : Fin s.suff) (z : NodeAddress a s) :
    let y := walshInverseEncodeRow width (fun n => walshInverseScaledFraction k (q n))
    ‖(2:ℂ)^(9*k) * meaningRow (fractionBits k)
      (Reached.applyAxes hw parent s (List.finRange (a+1)) y) (rowPos a s g z t) -
      ∑ u : NodeAddress a s,
        ((Plan.walshMatrix (a+1) ((a+1)^(s.level-1)) z u : ℚ) : ℂ) *
          (hermiteFractionValue (q (rowPos a s g u t)) : ℂ)‖ ≤ 1 / (2:ℝ)^(58*k) := by
  intro y
  have hl : 0 < s.level := by omega
  have ha := Reached.axes_le_of_count_pos hl hvol
  have hk : 1 ≤ k := by omega
  have hN := (laneCount_le_count (a := a) hw hl hd).trans hvol
  let Q := fun n => walshInverseScaledFraction k (q n)
  let V : IdealRow := fun n => (hermiteFractionValue (Q n) : ℂ)
  have hf n hn := walshInverseScaledFraction_headroom k hk (q n) (hv n hn) (v n) (hm n hn) (he n hn)
  have henc := walshInverseEncodeRow_lane width Q hN (fun n hn => (hf n hn).1) (fun n hn => (hf n hn).2.2)
  have hnorm := walshInverseScaledLane_norm width q v hk hN hv hm he
  have henv : Reached.childValues (a := a) (W := W) (fractionBits k) s y +
      ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k) := by
    rw [childValues_eq_lane hl]
    have hb := inverse_axisBudget ha
    have hsmall : 1 / (2:ℝ)^(67*k) ≤ (2:ℝ)^(16*k) :=
      ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))).trans (one_le_pow₀ (by norm_num))
    have hh : (2:ℝ)^(16*k) * 2 ≤ (2:ℝ)^(17*k) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hh := (walshReachedInverse_coord hw parent hacc hpos hd hdepth hvol width y V henv henc
    g hg t z (fun u => V (rowPos a s g u t)) (fun _ => rfl)).trans (inverse_axisBudget ha)
  have hscale (n : ℕ) : (2:ℂ)^(9*k) * V n = (hermiteFractionValue (q n) : ℂ) := by
    dsimp [V, Q]
    rw [walshInverseScaledFraction_value]
    push_cast
    field_simp
  have ht := mul_le_mul_of_nonneg_left hh (show 0 ≤ (2:ℝ)^(9*k) by positivity)
  have hnormPow : ‖(2:ℂ)^(9*k)‖ = (2:ℝ)^(9*k) := by simp [norm_pow]
  rw [← hnormPow, ← norm_mul, mul_sub, Finset.mul_sum] at ht
  simp_rw [mul_left_comm ((2:ℂ)^(9*k)), hscale] at ht
  have hnum : (2:ℝ)^(9*k) * (1 / (2:ℝ)^(67*k)) = 1 / (2:ℝ)^(58*k) := by
    rw [show 67*k = 9*k + 58*k by omega, pow_add]
    field_simp
  rwa [hnormPow, hnum] at ht

#print axioms walshReachedInverse_compensated
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshReachedInverse
import AdaptiveWalshRecordEncode

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open private fromRecord record_roundtrip from AdaptiveWalshMomentPacket

/-- Encode one real-component correction degree at a time, using the actual
fraction-to-record encoder and preserving the parent's stored width. -/
def walshInverseEncodeRow {k : ℕ} {s : Shape} (width : s.w = componentBits k)
    (q : ℕ → HermiteFraction) : Data s :=
  fun n => fromRecord width (walshRecordAt k (q n))

/-- Rounding on the inverse input lane costs at most one grid unit per cell. -/
theorem walshInverseEncodeRow_coord {k : ℕ} {s : Shape} (width : s.w = componentBits k)
    (q : ℕ → HermiteFraction) (n : ℕ)
    (hv : hermiteFractionValid (q n)) (hf : WalshRecordFitsAt k (q n)) :
    ‖meaningRow (fractionBits k) (walshInverseEncodeRow width q) n -
      (hermiteFractionValue (q n) : ℂ)‖ < 1 / 2 ^ fractionBits k := by
  rw [meaningRow, walshInverseEncodeRow, ← value_asRecord width, record_roundtrip]
  exact walshRecordAt_value_error (q n) hv hf

/-- The unscaled inverse encoder fits whenever each solved fraction lies in
 the child-envelope magnitude range. The stronger lane-norm condition for
 running the recursive axes is accounted for separately. -/
theorem walshInverseFractionFits {k : ℕ} (q : HermiteFraction)
    (hv : hermiteFractionValid q) (hm : |hermiteFractionValue q| ≤ (2:ℚ)^(17*k)) :
    WalshRecordFitsAt k q := by
  apply walshRecordFitsAt_of_mag q hv _ hm
  rw [← pow_add]
  have h1 : (1:ℚ) ≤ 2^(17*k + fractionBits k) := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (2:ℚ)^(17*k + fractionBits k + 1) := by rw [pow_succ]; linarith
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      unfold fractionBits componentBits
      omega

/-- The actual encoded inverse row incurs at most `2^(-69k)` in lane norm
at production volume, including rounding at every live cell. -/
theorem walshInverseEncodeRow_lane {k N : ℕ} {s : Shape} (width : s.w = componentBits k)
    (q : ℕ → HermiteFraction) (hN : N ≤ 2^(2*k))
    (hv : ∀ n < N, hermiteFractionValid (q n)) (hf : ∀ n < N, WalshRecordFitsAt k (q n)) :
    ‖atWidth N (meaningRow (fractionBits k) (walshInverseEncodeRow width q)) -
      atWidth N (fun n => (hermiteFractionValue (q n) : ℂ))‖ ≤ 1 / (2:ℝ)^(69*k) := by
  let v := atWidth N (meaningRow (fractionBits k) (walshInverseEncodeRow width q)) -
    atWidth N (fun n => (hermiteFractionValue (q n) : ℂ))
  have hcell (i : Fin N) : ‖v i‖ ≤ 1 / (2:ℝ)^(70*k) := by
    have h := walshInverseEncodeRow_coord width q i.val (hv _ i.isLt) (hf _ i.isLt)
    have hden : (2:ℝ)^(70*k) ≤ 2^fractionBits k :=
      pow_le_pow_right₀ (by norm_num) (by unfold fractionBits; omega)
    exact h.le.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
  have hs := sum_norm_sq_le_of_bound (fun i => v i) (1 / (2:ℝ)^(70*k)) (by positivity) hcell
  rw [Fintype.card_fin] at hs
  have hn : (N : ℝ) ≤ (2:ℝ)^(2*k) := by exact_mod_cast hN
  have hb : ‖v‖^2 ≤ (1 / (2:ℝ)^(69*k))^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine hs.trans ((mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans_eq ?_)
    rw [show 70*k = k + 69*k by omega, pow_add, Nat.mul_comm 2 k, pow_mul (2:ℝ) k 2]
    field_simp
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hb

#print axioms walshInverseEncodeRow_lane
#print axioms walshInverseEncodeRow_coord
#print axioms walshInverseFractionFits
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

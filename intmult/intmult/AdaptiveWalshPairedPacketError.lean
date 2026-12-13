/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRealPacket

/-! # Pointwise error of the actual paired check data before conversion -/
namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open private asRecord from AdaptiveWalshMomentPacket

/-- The actual payload field has separate one-grid-unit bounds against the weighted
moments, at the same check ordinal and address used by the packet producer. -/
theorem walshPairedPacket_entry_error {a W k : ℕ} {s : Shape}
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (i : Fin (walshRepairChecks k))
    (hdenR : ∀ c : Fin (walshMomentLaneLength a W s), hermiteFractionValid
      (walshLiveEncodeInput sign (walshAddressBank width x c) (walshScaledScale k i.val) i.val).2.2)
    (hfitR : ∀ c : Fin (walshMomentLaneLength a W s), WalshRecordFitsAt k
      (walshLiveEncodeInput sign (walshAddressBank width x c) (walshScaledScale k i.val) i.val).2.2)
    (hdenI : ∀ c : Fin (walshMomentLaneLength a W s), hermiteFractionValid
      (walshLiveEncodeInput sign (walshAddressBankIm width x c) (walshScaledScale k i.val) i.val).2.2)
    (hfitI : ∀ c : Fin (walshMomentLaneLength a W s), WalshRecordFitsAt k
      (walshLiveEncodeInput sign (walshAddressBankIm width x c) (walshScaledScale k i.val) i.val).2.2)
    (c : Fin (walshMomentLaneLength a W s)) :
    let d := walshScaledScale k i.val
    let y := value k (asRecord width (walshPairedRowField a W s width x sign d i.val c.val))
    ‖y.re - (walshAddressMoment width x sign d i.val c : ℝ)‖ < 1 / 2 ^ fractionBits k ∧
    ‖y.im - (walshAddressMomentIm a W s width x sign d i.val c : ℝ)‖ < 1 / 2 ^ fractionBits k := by
  dsimp only
  unfold walshPairedRowField
  rw [dite_eq_left c.isLt, walshPairedRowData_record]
  exact walshPairedRow_component_error width x sign _ _ hdenR hfitR hdenI hfitI c

/-- Both component errors contribute to the compensated complex error. Under
`d ≤ k`, compensation spends at most `k` bits of the original fractional grid. -/
theorem walsh_compensated_component_error {k d : ℕ} (hd : d ≤ k)
    (z : ℂ) (r i : ℝ)
    (hr : ‖z.re - r‖ < 1 / 2 ^ fractionBits k)
    (hi : ‖z.im - i‖ < 1 / 2 ^ fractionBits k) :
    ‖((2 : ℝ) ^ d) • (z - (⟨r, i⟩ : ℂ))‖ < 1 / 2 ^ (69 * k) := by
  have hcell : ‖z - (⟨r, i⟩ : ℂ)‖ < 2 / (2 : ℝ) ^ fractionBits k := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    change |z.re - r| + |z.im - i| < 2 / (2 : ℝ) ^ fractionBits k
    simpa only [← Real.norm_eq_abs, ← add_div, one_add_one_eq_two] using add_lt_add hr hi
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_lt_mul_of_pos_left hcell (by positivity)).trans_le ?_
  calc
    (2 : ℝ) ^ d * (2 / 2 ^ fractionBits k) ≤ 2 ^ k * (2 / 2 ^ fractionBits k) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) (by positivity)
    _ = 1 / 2 ^ (69 * k) := by
      rw [show fractionBits k = (k + 1) + 69 * k by unfold fractionBits; omega,
        pow_add, pow_succ (2 : ℝ) k]
      field_simp

#print axioms walshPairedPacket_entry_error
#print axioms walsh_compensated_component_error
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

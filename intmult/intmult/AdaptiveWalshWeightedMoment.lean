/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPairedPacketNorm

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open private asRecord from AdaptiveWalshMomentPacket

/-- The exact complex weighted sum of input lane values represented by an addressed packet
cell.  Its coefficient is precisely the emitted signed predictor, degree monomial, and scale. -/
noncomputable def walshAddressWeightedInput {a W k : ℕ} {s : Shape}
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (c : Fin (walshMomentLaneLength a W s)) : ℂ :=
  ((1 / 2 ^ d : ℚ) : ℝ) • ∑ j : Fin (walshShiftCount k),
    (((j.val : ℚ) ^ l * generatedWalshRepairPredictorValue k sign j : ℚ) : ℝ) •
      value k (asRecord width (x j c.val))

/-- The rational live moment and its imaginary companion are exactly the real and imaginary
parts of the weighted complex sum on the actual stored input values. -/
theorem walshAddressMoment_weightedInput {a W k : ℕ} {s : Shape}
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (c : Fin (walshMomentLaneLength a W s)) :
    (⟨(walshAddressMoment width x sign d l c : ℚ),
       (walshAddressMomentIm a W s width x sign d l c : ℚ)⟩ : ℂ) =
      walshAddressWeightedInput width x sign d l c := by
  apply Complex.ext
  · simp only [walshAddressWeightedInput, walshAddressMoment, Complex.smul_re,
      Complex.re_sum, Rat.cast_mul, Rat.cast_sum]
    simp_rw [walshAddressSample_meaning, smul_eq_mul, mul_assoc]
  · simp only [walshAddressWeightedInput, walshAddressMomentIm, Complex.smul_im,
      Complex.im_sum, Rat.cast_mul, Rat.cast_sum]
    simp_rw [walshAddressSampleIm_meaning, smul_eq_mul, mul_assoc]

/-- The compensated paired packet error bound, now stated directly against the semantic
weighted input sum (rather than only the pair of rational moment definitions). -/
theorem walshPairedPacket_compensated_sq_le_weightedInput {a W k : ℕ} {s : Shape}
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
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (hvol : walshMomentLaneLength a W s ≤ 2 ^ (2 * k)) :
    let d := walshScaledScale k i.val
    ∑ c : Fin (walshMomentLaneLength a W s),
      ‖((2 : ℝ) ^ d) • (value k (asRecord width
        (walshPairedRowField a W s width x sign d i.val c.val)) -
        walshAddressWeightedInput width x sign d i.val c)‖ ^ 2 ≤ 1 / 2 ^ (136 * k) := by
  simpa only [walshAddressMoment_weightedInput] using
    walshPairedPacket_compensated_sq_le width x sign i hdenR hfitR hdenI hfitI hcrit hvol

#print axioms walshAddressMoment_weightedInput
#print axioms walshPairedPacket_compensated_sq_le_weightedInput
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

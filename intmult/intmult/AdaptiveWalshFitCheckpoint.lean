/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFitArithmetic
import AdaptiveWalshPairedEmission

/-! Explicit-denominator live fit checkpoint. -/
namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Code
open TapeDeck

/-- The live encoder denominator is the positive generated centered-fold denominator. -/
theorem walshLiveEncodeInput_valid {k : ℕ}
    (sign : Fin (walshQueryCount k) → ZMod 2) (bank : WalshSampleBank) (d l : ℕ) :
    hermiteFractionValid (walshLiveEncodeInput sign bank d l).2.2 := by
  change 0 < Bits.value (walshCenteredFoldDen
    ((tally d, tally l), (tally (walshWindowDegree k), tally (fractionBits k))))
  rw [walshCenteredFoldDen_value]
  positivity

/-- Exact scalar fit at the reached ordinary-space scale, under true root-sample
and emitted-predictor magnitude bounds. The denominator validity is proved above
independently, and the post-conversion rounding error is not used as input size. -/
theorem walshLiveFit_of_envelopes {k : ℕ}
    (sign : Fin (walshQueryCount k) → ZMod 2) (bank : WalshSampleBank)
    (hb : bank.length = walshShiftCount k)
    (hsmp : ∀ q ∈ bank, q.2 = walshLiveSampleDenominator (tally (fractionBits k)))
    (l : ℕ)
    (hpred : ∀ j : Fin (walshShiftCount k),
      |generatedWalshRepairPredictorValue k sign j| ≤ (2 : ℚ)^k)
    (hsample : ∀ j : Fin (walshShiftCount k),
      |hermiteFractionValue (bank.get ⟨j.val, by rw [hb]; exact j.isLt⟩)| ≤ (2 : ℚ)^(17*k)) :
    WalshRecordFitsAt k (walshLiveEncodeInput sign bank
      (walshScaledScale k l) l).2.2 := by
  have hval := walshLiveValue_abs_le sign bank hb l (2^k) (2^(17*k))
    (by positivity) (by positivity) hpred hsample
  have hactual := walshLiveProgram_value sign bank hb hsmp (walshScaledScale k l) l
  rw [walshRecordFits_iff _ (walshLiveEncodeInput_valid sign bank _ _)]
  change |hermiteFractionValue (walshLiveProgram (((tally k, walshSignWord sign),
    (((tally (walshScaledScale k l), tally l),
      (tally (walshWindowDegree k), tally (fractionBits k))),
      (walshCenteringBit (walshSignWord sign), bank)))))| * 2^fractionBits k + 1
      ≤ 2^componentBits k
  rw [hactual]
  have hsum : (2:ℚ)^k * (2:ℚ)^(17*k) / 2 ≤ (2:ℚ)^(18*k) := by
    rw [show (2:ℚ)^k * (2:ℚ)^(17*k) = (2:ℚ)^(18*k) by rw [← pow_add]; congr 1; omega]
    have hp : (0:ℚ) ≤ (2:ℚ)^(18*k) := by positivity
    have h2 : (0:ℚ) < 2 := by norm_num
    rw [div_le_iff₀ h2]
    nlinarith
  have hnonneg : (0:ℚ) ≤ (2:ℚ)^fractionBits k := by positivity
  have hm := mul_le_mul_of_nonneg_right (hval.trans hsum) hnonneg
  have hgate := walshFitMargin_of_pow18 k
  nlinarith

/-- Two actual address banks inherit the scalar fit theorem once their individual
samples satisfy the reached magnitude bounds. The shared generated denominators
are supplied by the bank lemmas, and validity follows from the separate theorem. -/
theorem walshPairCheckFit_of_envelopes {a W k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (i : Fin (walshRepairChecks k))
    (hpred : ∀ j : Fin (walshShiftCount k),
      |generatedWalshRepairPredictorValue k sign j| ≤ (2 : ℚ)^k)
    (hr : ∀ (c : Fin (walshMomentLaneLength a W s)) (j : Fin (walshShiftCount k)),
      |hermiteFractionValue ((walshAddressBank width x c).get
        ⟨j.val, by rw [walshAddressBank_length]; exact j.isLt⟩)| ≤ (2 : ℚ)^(17*k))
    (hi : ∀ (c : Fin (walshMomentLaneLength a W s)) (j : Fin (walshShiftCount k)),
      |hermiteFractionValue ((walshAddressBankIm width x c).get
        ⟨j.val, by rw [walshAddressBankIm_length]; exact j.isLt⟩)| ≤ (2 : ℚ)^(17*k)) :
    (∀ c : Fin (walshMomentLaneLength a W s), WalshRecordFitsAt k
      (walshLiveEncodeInput sign (walshAddressBank width x c)
        (walshScaledScale k i.val) i.val).2.2) ∧
    (∀ c : Fin (walshMomentLaneLength a W s), WalshRecordFitsAt k
      (walshLiveEncodeInput sign (walshAddressBankIm width x c)
        (walshScaledScale k i.val) i.val).2.2) := by
  constructor
  · intro c
    apply walshLiveFit_of_envelopes sign (walshAddressBank width x c)
      (walshAddressBank_length width x c) (walshAddressBank_den width x c) i.val hpred (hr c)
  · intro c
    apply walshLiveFit_of_envelopes sign (walshAddressBankIm width x c)
      (walshAddressBankIm_length width x c) (walshAddressBankIm_den width x c) i.val hpred (hi c)

#print axioms walshLiveEncodeInput_valid
#print axioms walshLiveFit_of_envelopes
#print axioms walshPairCheckFit_of_envelopes
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPacketAdapter
import AdaptiveWalshPairedConversionTarget

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open private asRecord from AdaptiveWalshMomentPacket

/-- Both components of the solver's packet input inherit a compensated lane
bound, with no rounding step in the readback and no substitution of a plain row. -/
theorem walshPacketCheckEntry_error_of_lane {a W k : ℕ} {s : Shape}
    (width : s.w = componentBits k) (y : Fin (walshRepairChecks k) → Data s)
    (i : Fin (walshRepairChecks k)) (v : IdealRow) (m : Fin (laneCount a W s))
    (hd : walshScaledScale k i.val ≤ fractionBits k) {E : ℝ}
    (hbound : ‖((2 : ℝ) ^ walshScaledScale k i.val) •
      (atWidth (laneCount a W s) (meaningRow (fractionBits k) (y i)) -
        atWidth (laneCount a W s) v)‖ ≤ E) :
    let r := (2 : ℝ) ^ walshScaledScale k i.val
    (‖(hermiteFractionValue (walshPacketCheckEntry (a := a) (W := W) true s width y i m) : ℝ)
      - r * (v m.val).re‖ ≤ E) ∧
    (‖(hermiteFractionValue (walshPacketCheckEntry (a := a) (W := W) false s width y i m) : ℝ)
      - r * (v m.val).im‖ ≤ E) := by
  dsimp only
  have he := (PiLp.norm_apply_le _ m).trans hbound
  rw [atWidth_smul_sub_apply] at he
  let z := value k (asRecord width (y i m.val))
  let r := (2 : ℝ) ^ walshScaledScale k i.val
  have hz : ‖(r : ℂ) * z - (r : ℂ) * v m.val‖ ≤ E := by
    simpa only [mul_sub, z, r, value_asRecord width, meaningRow] using he
  constructor
  · simp only [walshPacketCheckEntry, walshRowOfData, List.getElem_ofFn,
      walshLiveSampleWord, Bool.cond_true, walshCompensatedSampleRecord_re hd]
    have hh := (Complex.abs_re_le_norm ((r : ℂ) * z - (r : ℂ) * v m.val)).trans hz
    simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Real.norm_eq_abs, r, z] using hh
  · simp only [walshPacketCheckEntry, walshRowOfData, List.getElem_ofFn,
      walshLiveSampleWord, Bool.cond_false, walshCompensatedSampleRecord_im hd]
    have hh := (Complex.abs_im_le_norm ((r : ℂ) * z - (r : ℂ) * v m.val)).trans hz
    simpa only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Real.norm_eq_abs, r, z] using hh

#print axioms walshPacketCheckEntry_error_of_lane
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

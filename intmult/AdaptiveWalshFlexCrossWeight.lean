/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCross
import AdaptiveWalshFlexChargeFits

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Cross
open OAI.Computability.IntegerMultiplication Code Bits Strip
open OAI.Computability.NearSquareRoot Space
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice
open private beta queryWeight queries_eq from AdaptiveWalshSharedPencil
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
open private width_le from AdaptiveWalshChargedPrecision
noncomputable section
set_option maxHeartbeats 420000
variable {k d : ℕ}

def factor (u : Rect k) (z : Cross k) := hermiteFractionMul
  (Lookup.half (beta k z.shift (z.1.cast (queries_eq k)) == 1),walshRectangleAtCoefficientWord k (.inr u))

theorem factor_mac {w : ℕ} (u : Rect k) (z : Cross k) (x a : Dusk.Grain w) :
    walshGrainMulAdd (factor u z) x a = walshGrainMulAdd (exactFraction
      (queryWeight k z.shift (z.1.cast (queries_eq k)) * hermiteFractionValue (walshRectangleAtCoefficientWord k (.inr u)))) x a := by
  have t := Lookup.half_correct z.shift (z.1.cast (queries_eq k))
  apply Mac.substitute
  · exact hermiteFractionMul_valid _ _ t.1 (walshRectangleAtCoefficientWord_spec _ _).2
  · rw [factor,hermiteFractionMul_value,t.2]

theorem factor_fits (u : Rect k) (z : Cross k) (hd : 3 ≤ d) : coeffWidth (factor u z) ≤ W k^d := by
  let v := walshRectangleAtCoefficientWord k (.inr u)
  have w : v.1.2.length + v.2.length + 1 = 2 * walshRectangleWordWidth (walshHalfLabels k) + 1 :=
    walshFreeCoefficientWord_width _ (bitCutDistance u.val.1)
  have mul (a : HermiteFraction) : coeffWidth (hermiteFractionMul (a,v)) =
      (a.1.2.length + v.1.2.length) + (a.2.length + v.2.length) + 1 := by
    exact congrArg (· + 1) (congrArg₂ Nat.add (Carry.tm_length a.1.2 v.1.2) (Carry.tm_length a.2 v.2))
  unfold factor
  rw [mul]
  change (1 + v.1.2.length) + (2 + v.2.length) + 1 ≤ _
  have := width_le k
  have := charge_room k hd
  omega

#print axioms factor_mac
#print axioms factor_fits
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Cross
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshLiveSolveAccuracy

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.FlatWalshNode
open private asRecord from AdaptiveWalshMomentPacket

/-- The exact rational weighted checks of the same live source records and
frequency, computed separately for the two stored components. -/
noncomputable def walshRationalWeightedCheck {a k : ℕ} {s : Shape} (part : Bool)
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (i : Fin (walshRepairChecks k))
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) : ℚ :=
  ∑ j : Fin (walshShiftCount k),
    ((j.val : ℚ)^i.val * generatedWalshRepairPredictorValue k sign j) *
      ∑ u : NodeAddress a s,
        KernelPass.Plan.walshMatrix (a+1) ((a+1)^(s.level-1)) z u *
          (if part then walshOrdinalBankRe width x g t j u else walshOrdinalBankIm width x g t j u)

/-- The concrete rational check discharges the real-representation premise of
`walshLivePacketSolve_accuracy` without choosing or assuming a check vector. -/
theorem walshRationalWeightedCheck_cast {a k : ℕ} {s : Shape} (part : Bool)
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (i : Fin (walshRepairChecks k))
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) :
    (walshRationalWeightedCheck part width x sign i g t z : ℝ) =
      if part then (walshExactWeightedCheck width x sign i g t z).re
      else (walshExactWeightedCheck width x sign i g t z).im := by
  unfold walshRationalWeightedCheck walshExactWeightedCheck
  simp only [Rat.cast_sum]
  push_cast
  have hp (j : Fin (walshShiftCount k)) : (j.val : ℂ)^i.val =
      (((j.val : ℝ)^i.val : ℝ) : ℂ) := by push_cast; rfl
  simp only [hp]
  cases part
  · simp only [Bool.false_eq_true, ite_false, Complex.im_sum, Complex.mul_im,
      Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, mul_zero, zero_mul, sub_zero, add_zero]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [walshOrdinalValue_eq width x g t j u]
    simp [Complex.mul_im]
  · simp only [ite_true, Complex.re_sum, Complex.mul_re,
      Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, mul_zero, zero_mul, zero_add, sub_zero]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [walshOrdinalValue_eq width x g t j u]
    simp [Complex.mul_re]

open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.KernelPass

/-- The live packet accuracy certificate with both reference vectors fixed by
 the same source records, rather than supplied as additional premises. -/
def walshLivePacketSolve_accuracy_rational {a W k : ℕ} (part : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (16*k))
    (g : ℕ) (hg : g < groups W s) (t : Fin s.suff) (z : NodeAddress a s) :=
  walshLivePacketSolve_accuracy part hw parent hacc hpos hd hdepth hvol width x sign hx hsrc
    g hg t z (fun i => walshRationalWeightedCheck part width x sign i g t z)
    (fun i => walshRationalWeightedCheck_cast part width x sign i g t z)

#print axioms walshRationalWeightedCheck_cast
#print axioms walshLivePacketSolve_accuracy_rational
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

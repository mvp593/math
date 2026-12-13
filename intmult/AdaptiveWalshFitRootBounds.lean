/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFitCheckpoint
import AdaptiveWalshMomentScale

/-! Read the true root node norm back to the two live ordinary-space sample banks. -/
namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open TapeDeck
open private asRecord from AdaptiveWalshMomentPacket

/-- Every packet cell reached in the lane extent inherits the node's actual norm bound. -/
theorem walshReachedCell_norm_le {a W k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (hcount : walshMomentLaneLength a W s ≤ count (a+1) s)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2:ℝ)^(17*k)) :
    ∀ (j : Fin (walshShiftCount k)) (c : Fin (walshMomentLaneLength a W s)),
      ‖FixedPoint.value k (asRecord width (x j c.val))‖ ≤ (2:ℝ)^(17*k) := by
  intro j c
  rw [value_asRecord]
  exact (nodeValues_entry_le (x j) (c.isLt.trans_le hcount)).trans (hsrc j)

/-- Real component sample bound in rational units from the same root node norm. -/
theorem walshAddressSample_bound_of_nodeNorm {a W k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (hcount : walshMomentLaneLength a W s ≤ count (a+1) s)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2:ℝ)^(17*k)) :
    ∀ (c : Fin (walshMomentLaneLength a W s)) (j : Fin (walshShiftCount k)),
      |hermiteFractionValue ((walshAddressBank width x c).get
        ⟨j.val, by rw [walshAddressBank_length]; exact j.isLt⟩)| ≤ (2:ℚ)^(17*k) := by
  intro c j
  rw [show (walshAddressBank width x c).get ⟨j.val, by rw [walshAddressBank_length]; exact j.isLt⟩ =
    walshAddressSample width x j c by
      simp [walshAddressBank, List.get_eq_getElem, List.getElem_ofFn]]
  have hm := walshAddressSample_meaning width x j c
  have hn := walshReachedCell_norm_le width x hcount hsrc j c
  have hre : |(hermiteFractionValue (walshAddressSample width x j c) : ℚ)| ≤ (2:ℚ)^(17*k) := by
    have ha : |(((hermiteFractionValue (walshAddressSample width x j c) : ℚ) : ℝ))| ≤ (2:ℝ)^(17*k) := by
      rw [hm]
      exact (Complex.abs_re_le_norm _).trans hn
    exact_mod_cast ha
  exact hre

/-- Imaginary component sample bound, using the `.2` readback rather than assuming
that the imaginary sample is zero or supplied independently. -/
theorem walshAddressSampleIm_bound_of_nodeNorm {a W k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (hcount : walshMomentLaneLength a W s ≤ count (a+1) s)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2:ℝ)^(17*k)) :
    ∀ (c : Fin (walshMomentLaneLength a W s)) (j : Fin (walshShiftCount k)),
      |hermiteFractionValue ((walshAddressBankIm width x c).get
        ⟨j.val, by rw [walshAddressBankIm_length]; exact j.isLt⟩)| ≤ (2:ℚ)^(17*k) := by
  intro c j
  rw [show (walshAddressBankIm width x c).get ⟨j.val, by rw [walshAddressBankIm_length]; exact j.isLt⟩ =
    walshAddressSampleIm width x j c by
      simp [walshAddressBankIm, List.get_eq_getElem, List.getElem_ofFn]]
  have hm := walshAddressSampleIm_meaning width x j c
  have hn := walshReachedCell_norm_le width x hcount hsrc j c
  have hi : |(hermiteFractionValue (walshAddressSampleIm width x j c) : ℚ)| ≤ (2:ℚ)^(17*k) := by
    have ha : |(((hermiteFractionValue (walshAddressSampleIm width x j c) : ℚ) : ℝ))| ≤ (2:ℝ)^(17*k) := by
      rw [hm]
      exact (Complex.abs_im_le_norm _).trans hn
    exact_mod_cast ha
  exact hi

#print axioms walshReachedCell_norm_le
#print axioms walshAddressSample_bound_of_nodeNorm
#print axioms walshAddressSampleIm_bound_of_nodeNorm
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

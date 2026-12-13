/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeResidual
import AdaptiveWalshStrokeBoosted
import AdaptiveWalshStrokeBoost

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot FixedPoint
open WalshGeneratedPhysical VisitSplice StrokeKernel Lift
noncomputable section
set_option maxHeartbeats 350000
variable {p : Parent}

def aim (a : Place p) (right : Bool) (i : Check p.k) (x y : Bool → Check p.k → ℚ) (part : Bool) :=
  read (nodeSigns p a) right i (x part) (y part)

theorem solved_gap (hk : 2 ≤ p.k) (width : p.s.w = componentBits p.k) (u v : p.Bank) (a : Place p)
    (right : Bool) (i : Check p.k) (x y : Bool → Check p.k → ℚ) {d e : ℝ}
    (hu : ∀ part j, ‖(hermiteFractionValue (sample part u a j) : ℝ) - x part j‖ ≤ d)
    (hv : ∀ part j, ‖(hermiteFractionValue (sample part v a j) : ℝ) - y part j‖ ≤ e)
    (head : ∀ part, responseGain p.k * (d+e) + |(aim a right i x y part : ℝ)| ≤ (2:ℝ)^(23*p.k)) :
    ‖value p.k (raised (inverseInput p (results u v) right) (checkSlot a i)) -
      (⟨(aim a right i x y true : ℝ), (aim a right i x y false : ℝ)⟩ : ℂ)‖ ≤
      spike (60*p.k) + 2 * (responseGain p.k * (d+e)) := by
  let q := fun part => pick (results u v) part right (placeRank p a) i
  have gap (part : Bool) : ‖(hermiteFractionValue (q part) : ℝ) - aim a right i x y part‖ ≤
      responseGain p.k * (d+e) := pick_gap width u v a part right i _ _ (hu part) (hv part)
  have safe (part : Bool) : Safe p.k (q part) := by
    refine ⟨picked_valid width u v a part right i,?_⟩
    have m := (norm_le_norm_sub_add _ _).trans (add_le_add (gap part) le_rfl)
    simp only [Real.norm_eq_abs] at m
    exact_mod_cast m.trans (head part)
  rw [raised,Function.comp_apply,inverse_slot]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (boosted_gap hk _ _ (safe true) (safe false)) ?_)
  rw [two_mul]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simpa only [Complex.sub_re,Complex.sub_im,pairValue,Real.norm_eq_abs] using add_le_add (gap true) (gap false)

#print axioms solved_gap
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

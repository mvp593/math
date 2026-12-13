/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeReadout
import AdaptiveWalshStrokeMagnitude

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
open OAI.Computability.NearSquareRoot FixedPoint
open WalshGeneratedPhysical VisitSplice
open private querySign from AdaptiveWalshHermite
noncomputable section
set_option maxHeartbeats 360000
variable {k : ℕ} {p : Parent}

def responseGain (k : ℕ) := (walshRepairChecks k : ℝ) * 2^weightBits k

theorem read_gap (s : Fin (walshQueryCount k) → ZMod 2) (r : Bool) (i : Index k)
    (x y u v : Index k → ℚ) {d e : ℝ}
    (hx : ∀ j, ‖(x j : ℝ) - u j‖ ≤ d) (hy : ∀ j, ‖(y j : ℝ) - v j‖ ≤ e) :
    ‖(read s r i x y : ℝ) - read s r i u v‖ ≤ responseGain k * (d+e) := by
  have hs : ‖((querySign s : ℚ) : ℝ)‖ = 1 := by simp [querySign,norm_pow]
  rw [row,row,Rat.cast_sum,Rat.cast_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Index k, (2:ℝ)^weightBits k * (d+e) := by
      apply Finset.sum_le_sum; intro j _
      simp only [Rat.cast_mul,Rat.cast_sub]
      rw [← mul_sub,norm_mul,sub_sub_sub_comm,← mul_sub]
      have hw : ‖(hermiteFractionValue (weight s r i j) : ℝ)‖ ≤ (2:ℝ)^weightBits k := by
        rw [Real.norm_eq_abs]; exact_mod_cast weight_bound s r i j
      refine mul_le_mul hw ((norm_sub_le ..).trans (add_le_add (hx j) ?_)) (norm_nonneg _) (by positivity)
      rw [norm_mul,hs,one_mul]; exact hy j
    _ = _ := by simp [Index,responseGain,mul_assoc]

theorem pick_gap (width : p.s.w = componentBits p.k) (u v : p.Bank) (a : Place p)
    (part right : Bool) (i : Check p.k) (x y : Check p.k → ℚ) {d e : ℝ}
    (hu : ∀ j, ‖(hermiteFractionValue (sample part u a j) : ℝ) - x j‖ ≤ d)
    (hv : ∀ j, ‖(hermiteFractionValue (sample part v a j) : ℝ) - y j‖ ≤ e) :
    ‖(hermiteFractionValue (pick (results u v) part right (placeRank p a) i) : ℝ) -
      read (nodeSigns p a) right i x y‖ ≤ responseGain p.k * (d+e) := by
  rw [pick_solve]
  have h := solve_correct width part (nodeSigns p a) u v a
  have eq : hermiteFractionValue (walshInverseSolverPick right i (solve part (nodeSigns p a) u v a)) =
      read (nodeSigns p a) right i (hermiteFractionValue ∘ sample part u a)
        (hermiteFractionValue ∘ sample part v a) := walshInverseSolverPick_value right i _ _ _ h.2.2
  rw [eq]
  exact read_gap _ _ _ _ _ _ _ hu hv

#print axioms pick_gap
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

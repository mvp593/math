/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshInverseSolverRun

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass

/-- A complex-valued shift lift has the same error amplification as its
rational counterpart, even if the reached inverse has a nonzero imaginary
rounding error in a real-component lane. -/
theorem walshSolvedLift_norm {k : ℕ} (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (j : Fin (walshShiftCount k)) (u v : Fin (walshRepairChecks k) → ℂ)
    (h : ∀ i, ‖u i - v i‖ ≤ 1 / (2:ℝ)^(58*k)) :
    ‖(∑ i, (j.val : ℂ)^i.val * u i) - (∑ i, (j.val : ℂ)^i.val * v i)‖ ≤
      1 / (2:ℝ)^(57*k) := by
  have hsum : (∑ i : Fin (walshRepairChecks k), (j.val : ℝ)^i.val) ≤ (2:ℝ)^k := by
    exact_mod_cast walshRepairLift_weight_le k hx j
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin (walshRepairChecks k), ‖(j.val : ℂ)^i.val * u i - (j.val : ℂ)^i.val * v i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Fin (walshRepairChecks k), (j.val : ℝ)^i.val * (1 / (2:ℝ)^(58*k)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub, norm_mul, norm_pow, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (h i) (by positivity)
    _ = (∑ i : Fin (walshRepairChecks k), (j.val : ℝ)^i.val) * (1 / (2:ℝ)^(58*k)) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ (2:ℝ)^k * (1 / (2:ℝ)^(58*k)) := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by rw [show 58*k = k + 57*k by omega, pow_add]; field_simp

set_option maxHeartbeats 1200000 in
/-- Lifting the compensated reached inverse from degrees to a shift costs
at most `2^(-57k)` relative to the lifted exact inverse of the solver
fractions. The same actual degree rows serve every original shift. -/
theorem walshInverseSolvedLift_accuracy {a W k : ℕ} (part second : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ)^(16*k))
    (g : ℕ) (hg : g < groups W s) (t : Fin s.suff) (z : NodeAddress a s)
    (j : Fin (walshShiftCount k)) :
    let q := fun i n => walshInverseSolverPick second i (walshInverseSolverOutput part hw parent width x sign n)
    let actual := fun i => (2:ℂ)^(9*k) * meaningRow (fractionBits k)
      (walshInverseSolvedDegree part second hw parent width x sign i) (rowPos a s g z t)
    let expected := fun i => ∑ u : NodeAddress a s,
        ((Plan.walshMatrix (a+1) ((a+1)^(s.level-1)) z u : ℚ) : ℂ) *
          (hermiteFractionValue (q i (rowPos a s g u t)) : ℂ)
    ‖(∑ i : Fin (walshRepairChecks k), (j.val : ℂ)^i.val * actual i) -
      (∑ i : Fin (walshRepairChecks k), (j.val : ℂ)^i.val * expected i)‖ ≤ 1 / (2:ℝ)^(57*k) := by
  intro q actual expected
  exact walshSolvedLift_norm hx j actual expected (fun i =>
    walshInverseSolvedDegree_accuracy part second hw parent hacc hpos hd hdepth hvol
      width x sign hx hsrc i g hg t z)

#print axioms walshInverseSolvedLift_accuracy
#print axioms walshSolvedLift_norm
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

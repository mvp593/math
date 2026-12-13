/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshInverseSolverRows

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass

/-- The reached inverse on one solver degree, with the common pre-scale
inserted before encoding. Neither the lane width nor the axes are enlarged. -/
noncomputable def walshInverseSolvedDegree {a W k : ℕ} {s : Shape} (part second : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2)
    (i : Fin (walshRepairChecks k)) : Data s :=
  Reached.applyAxes hw parent s (List.finRange (a+1)) (walshInverseEncodeRow width (fun n =>
    walshInverseScaledFraction k (walshInverseSolverPick second i
      (walshInverseSolverOutput part hw parent width x sign n))))

set_option maxHeartbeats 1500000 in
/-- The inverse encoding and reached-axis error on a solver degree has no
independent fit or error premises. The reference is the exact inverse of the
actual decoded solver output, prior to transport through the shift lift. -/
theorem walshInverseSolvedDegree_accuracy {a W k : ℕ} (part second : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ)^(16*k))
    (i : Fin (walshRepairChecks k)) (g : ℕ) (hg : g < groups W s)
    (t : Fin s.suff) (z : NodeAddress a s) :
    let q := fun n => walshInverseSolverPick second i (walshInverseSolverOutput part hw parent width x sign n)
    ‖(2:ℂ)^(9*k) * meaningRow (fractionBits k)
      (walshInverseSolvedDegree part second hw parent width x sign i) (rowPos a s g z t) -
      ∑ u : NodeAddress a s,
        ((Plan.walshMatrix (a+1) ((a+1)^(s.level-1)) z u : ℚ) : ℂ) *
          (hermiteFractionValue (q (rowPos a s g u t)) : ℂ)‖ ≤ 1 / (2:ℝ)^(58*k) := by
  intro q
  let v (n : ℕ) :=
    let d := walshInverseOrdinalDecode a s n
    let e := walshInverseExactOutput part width x sign d.1 d.2.2 d.2.1
    if second then e.2 i else e.1 i
  have h n hn := walshInverseSolverRows_lane part second hw parent hacc hpos hd hdepth hvol
    width x sign hx hsrc i n hn
  exact walshReachedInverse_compensated hw parent hacc hpos hd hdepth hvol width q v
    (fun n hn => (h n hn).1) (fun n hn => (h n hn).2.1) (fun n hn => (h n hn).2.2)
    g hg t z

#print axioms walshInverseSolvedDegree_accuracy
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

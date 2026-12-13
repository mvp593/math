/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshActualSolveStream

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.KernelPass

/-- Both actual correction lists are rectangular across the live lane. -/
theorem walshActualSolver_shape {a W k : ℕ} {s : Shape} (part : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (pos : 0 < s.level) (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2)
    (n : Fin (laneCount a W s)) :
    let out := walshInverseSolverOutput part hw parent width x sign n.val
    out.1.length = walshRepairChecks k ∧ out.2.length = walshRepairChecks k := by
  let yPx := fun l : Fin (walshRepairChecks k) =>
    Reached.applyAxes hw parent s (List.finRange (a+1))
      (walshPairedRowField a W s width x sign (walshScaledScale k l.val) l.val)
  let yX := perDegreeConvertedRow hw (parent := parent) width x
  have h := walshCheckSolveOfPackets_correct (a := a) (W := W) (k := k)
    part sign s pos width yPx yX n
  obtain ⟨_,_,he⟩ := h
  exact ⟨by simpa [walshInverseSolverOutput, yPx, yX] using congrArg (fun p : List ℚ × List ℚ => p.1.length) he,
    by simpa [walshInverseSolverOutput, yPx, yX] using congrArg (fun p : List ℚ × List ℚ => p.2.length) he⟩

/-- At a live degree, the inverse selector reads a real cell, never the
fallback value. -/
theorem walshActualSolver_pick_eq_get {a W k : ℕ} {s : Shape} (part second : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (pos : 0 < s.level) (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2)
    (n : Fin (laneCount a W s)) (i : Fin (walshRepairChecks k)) :
    let out := walshInverseSolverOutput part hw parent width x sign n.val
    let leg := if second then out.2 else out.1
    ∃ h : i.val < leg.length, walshInverseSolverPick second i out = leg[i.val] := by
  intro out leg
  have shape := walshActualSolver_shape part hw parent pos width x sign n
  have hl : leg.length = walshRepairChecks k := by cases second <;> simp [leg,out,shape.1,shape.2]
  have hi : i.val < leg.length := hl.symm ▸ i.isLt
  exact ⟨hi,by change leg.getD i.val hermiteFractionZero = _; simp [hi]⟩

#print axioms walshActualSolver_shape
#print axioms walshActualSolver_pick_eq_get
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

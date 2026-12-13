/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPhysicalCore
import AdaptiveWalshFitWeightedSolverInput

/-! Solver readback at the compact `visitChart` coordinate.

The visit chart sends `(g, z, t)` to a compact child ordinal
`j = visitChart hl axis (g, z, t)` in `Fin (count (A k) (descend …))`.
By `child_count`, that count is `groups (W k) s * inner (A k) s`, which is
exactly the solver's `laneCount (A k - 1) (W k) s`.  Hence `j.val` is a
solver ordinal of the returned weighted row.  The theorems below identify
the actual solver component fraction at that ordinal with the fraction read
from the `List.ofFn` marked child reply at the same compact coordinate,
transport the placement statement between the `childLaneEmb` and
`projectionSlot` forms, and attach the three-quarter accuracy bound of
`walshPairedWeightedSolverInput_accuracy` at that ordinal.  No execution is
assumed: the placement of the child reply into the returned row at the
compact coordinate is an explicit hypothesis. -/
namespace AdaptiveTape.SharedExecution
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical LevelRecursion
open private arity_pos from AdaptiveWalshGeneratedPhysicalProjection

noncomputable section
variable {k : ℕ} {s : Shape}

/-- The compact visit coordinate is a solver ordinal, and also an index of
the marked child reply list (whose length is the child count). -/
theorem visitChart_laneCount_index (hl : 0 < s.level) (axis : Fin (A k))
    (g : Fin (groups (W k) s)) (t : Fin s.suff) (z : Addr (A k) (H k s)) :
    (∃ m : Fin (laneCount (A k - 1) (W k) s),
      m.val = (visitChart hl axis (g, z, t)).val) ∧
    (∃ c : Fin (laneCount (A k - 1) 1 (descend (A k) (W k) axis s)),
      c.val = (visitChart hl axis (g, z, t)).val) := by
  constructor
  · refine ⟨⟨(visitChart hl axis (g, z, t)).val, ?_⟩, rfl⟩
    unfold laneCount
    rw [Nat.sub_add_cancel (arity_pos k), ← child_count s axis hl]
    exact (visitChart hl axis (g, z, t)).isLt
  · refine ⟨⟨(visitChart hl axis (g, z, t)).val, ?_⟩, rfl⟩
    unfold laneCount
    rw [Nat.sub_add_cancel (arity_pos k)]
    have hg : groups 1 (descend (A k) (W k) axis s) =
        (descend (A k) (W k) axis s).pref := by
      unfold PhysicalWalshNode.groups
      simp only [Nat.div_one]
      exact max_eq_right (descend (A k) (W k) axis s).pref_pos
    rw [hg]
    change (visitChart hl axis (g, z, t)).val <
      count (A k) (descend (A k) (W k) axis s)
    exact (visitChart hl axis (g, z, t)).isLt

/-- Placement transport: the child-lane embedding of the visit coordinate is
the projection slot, by `visitChart_read`. -/
theorem visitChart_placement_emb (hl : 0 < s.level)
    (hd : W k ^ s.level ∣ s.pref) (axis : Fin (A k))
    (g : Fin (groups (W k) s)) (t : Fin s.suff)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (z : Addr (A k) (H k s)) (Y : Data s)
    (child : Data (descend (A k) (W k) axis s)) :
    Y (childLaneEmb s hl hd axis (role w b) (visitChart hl axis (g, z, t))).val =
        child (visitChart hl axis (g, z, t)).val ↔
      Y (projectionSlot hl hd g t w b z).val =
        child (visitChart hl axis (g, z, t)).val := by
  rw [visitChart_read hl hd axis g t w b z]

/-- The solver's component fraction at the compact visit ordinal is the
fraction read from the `List.ofFn` marked child reply at that coordinate,
whenever the returned row carries the child record there. -/
theorem visitChart_solverRead (hl : 0 < s.level) (axis : Fin (A k))
    (g : Fin (groups (W k) s)) (t : Fin s.suff)
    (z : Addr (A k) (H k s)) (part : Bool)
    (width : s.w = componentBits k)
    (Y : Fin (walshRepairChecks k) → Data s)
    (child : Data (descend (A k) (W k) axis s))
    (l : Fin (walshRepairChecks k))
    (m : Fin (laneCount (A k - 1) (W k) s))
    (childIdx : Fin (laneCount (A k - 1) 1 (descend (A k) (W k) axis s)))
    (hm : m.val = (visitChart hl axis (g, z, t)).val)
    (hc : childIdx.val = (visitChart hl axis (g, z, t)).val)
    (hplace : Y l m.val = child (visitChart hl axis (g, z, t)).val) :
    walshPacketCheckEntry (a := A k - 1) (W := W k) part s width Y l m =
      walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
        (walshLiveSampleWord part
          ((walshRowOfData (a := A k - 1) (W := 1)
              (s := descend (A k) (W k) axis s) (k := k) width child)[childIdx.val]'
            (by have h := walshRowOfData_length (a := A k - 1) (W := 1) (s := descend (A k) (W k) axis s) (k := k) width child; rw [h]; exact childIdx.isLt))) := by
  have hY : Y l m.val = child childIdx.val := by rw [hplace, ← hc]
  simp only [walshPacketCheckEntry, walshRowOfData, List.getElem_ofFn, hY]; rfl

/-- The identification together with the three-quarter accuracy bound, for
the actual returned weighted row of `walshPairedWeightedSolverInput_accuracy`
read at the compact visit ordinal. -/
theorem visitChart_weightedSolverRead (hw : 0 < W k)
    (parent : Plan ((A k - 1) + 1) (W k) (W k))
    (hacc : RunAccurateAt hw parent k)
    (hpos : 2 ≤ s.level) (hd : W k ^ s.level ∣ s.pref)
    (hdepth : 2 ^ s.level ≤ k) (hvol : count ((A k - 1) + 1) s ≤ 2 ^ (2 * k))
    (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (i : Fin (walshRepairChecks k))
    (hx : 4076863488 ≤ Nat.clog 2 (2 + k))
    (hsrc : ∀ j, ‖nodeValues ((A k - 1) + 1) (fractionBits k) s (x j)‖ ≤
      (2 : ℝ) ^ (16 * k))
    (axis : Fin (A k)) (g : Fin (groups (W k) s)) (t : Fin s.suff)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (z : Addr (A k) (H k s))
    (child : Data (descend (A k) (W k) axis s))
    (m : Fin (laneCount (A k - 1) (W k) s))
    (childIdx : Fin (laneCount (A k - 1) 1 (descend (A k) (W k) axis s)))
    (hm : m.val = (visitChart (by omega : 0 < s.level) axis (g, z, t)).val)
    (hc : childIdx.val = (visitChart (by omega : 0 < s.level) axis (g, z, t)).val)
    (hplace : (Reached.applyAxes hw parent s (List.finRange ((A k - 1) + 1))
        (walshPairedRowField (A k - 1) (W k) s width x sign
          (walshScaledScale k i.val) i.val)) m.val =
      child (visitChart (by omega : 0 < s.level) axis (g, z, t)).val) :
    let y := fun l : Fin (walshRepairChecks k) =>
      Reached.applyAxes hw parent s (List.finRange ((A k - 1) + 1))
        (walshPairedRowField (A k - 1) (W k) s width x sign
          (walshScaledScale k l.val) l.val)
    let v := idealChain (a := A k - 1) (W := W k) s
      (List.finRange ((A k - 1) + 1))
      (walshPairedWeightedLane (a := A k - 1) (W := W k) width x sign i)
    let r := (2 : ℝ) ^ walshScaledScale k i.val
    walshPacketCheckEntry (a := A k - 1) (W := W k) true s width y i m =
        walshLiveSampleFraction (walshCompensatedSampleDenominator k i.val)
          (walshLiveSampleWord true
            ((walshRowOfData (a := A k - 1) (W := 1)
                (s := descend (A k) (W k) axis s) (k := k) width child)[childIdx.val]'
              (by have h := walshRowOfData_length (a := A k - 1) (W := 1) (s := descend (A k) (W k) axis s) (k := k) width child; rw [h]; exact childIdx.isLt))) ∧
    walshPacketCheckEntry (a := A k - 1) (W := W k) false s width y i m =
        walshLiveSampleFraction (walshCompensatedSampleDenominator k i.val)
          (walshLiveSampleWord false
            ((walshRowOfData (a := A k - 1) (W := 1)
                (s := descend (A k) (W k) axis s) (k := k) width child)[childIdx.val]'
              (by have h := walshRowOfData_length (a := A k - 1) (W := 1) (s := descend (A k) (W k) axis s) (k := k) width child; rw [h]; exact childIdx.isLt))) ∧
    (‖(hermiteFractionValue
        (walshPacketCheckEntry (a := A k - 1) (W := W k) true s width y i m) : ℝ)
      - r * (v m.val).re‖ ≤ (3 / 4) * walshPinnedTarget k) ∧
    (‖(hermiteFractionValue
        (walshPacketCheckEntry (a := A k - 1) (W := W k) false s width y i m) : ℝ)
      - r * (v m.val).im‖ ≤ (3 / 4) * walshPinnedTarget k) := by
  intro y v r
  have hl : 0 < s.level := by omega
  have hacc' := walshPairedWeightedSolverInput_accuracy (a := A k - 1) (W := W k)
    hw parent hacc hpos hd hdepth hvol width x sign i hx hsrc m
  have hidT := visitChart_solverRead (k := k) (s := s) hl axis g t z true width
    y child i m childIdx hm hc hplace
  have hidF := visitChart_solverRead (k := k) (s := s) hl axis g t z false width
    y child i m childIdx hm hc hplace
  exact ⟨hidT, hidF, hacc'.1, hacc'.2⟩

#print axioms visitChart_laneCount_index
#print axioms visitChart_placement_emb
#print axioms visitChart_solverRead
#print axioms visitChart_weightedSolverRead
end
end AdaptiveTape.SharedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

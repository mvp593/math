/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSpatialRational

/-! # Signed spatial-lift numerator

The integer expression below is the concrete arithmetic substage before final
rounding: it consumes the actual solved degree-grid values, extracts their
signed integer components, and folds the ordinal weights and `9*k` scale. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass

/-- Signed integer content selected from one stored degree-grid value. -/
def walshLiftSignedContent {w : ℕ} (coord : Bool) (x : Dusk.Grain w) : ℤ :=
  if coord then (Grid.aspect x).re else (Grid.aspect x).im

/-- Exact signed numerator of the rational lift. Each degree cell is read as
an integer; no rational tape or bank reread is involved. -/
noncomputable def walshSpatialLiftNumerator {a W k : ℕ} {s : Shape}
    (part second coord : Bool) (hw : 0 < W) (parent : Plan (a+1) W W)
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (n : ℕ) (j : Fin (walshShiftCount k)) : ℤ :=
  ∑ i : Fin (walshRepairChecks k),
    (j.val : ℤ) ^ i.val * (2 : ℤ) ^ (9*k) *
      walshLiftSignedContent coord
        (walshInverseSolvedDegree part second hw parent width x sign i n)

/-- There is exactly one numerator term for each degree-grid cell. -/
theorem walshSpatialLiftNumerator_card {a W k : ℕ} {s : Shape}
    (part second coord : Bool) (hw : 0 < W) (parent : Plan (a+1) W W)
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (n : ℕ) (j : Fin (walshShiftCount k)) :
    Fintype.card (Fin (walshRepairChecks k)) = walshRepairChecks k := by
  simp

theorem walshSpatialLiftNumerator_readback {a W k : ℕ} {s : Shape}
    (part second coord : Bool) (hw : 0 < W) (parent : Plan (a+1) W W)
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (n : ℕ) (j : Fin (walshShiftCount k)) :
    (walshSpatialLiftNumerator part second coord hw parent width x sign n j : ℚ) /
      2^(fractionBits k) = walshSpatialLiftRat part second coord hw parent width x sign n j := by
  unfold walshSpatialLiftNumerator walshSpatialLiftRat
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold walshGridRational walshLiftSignedContent
  cases coord <;> simp <;> ring

#print axioms walshSpatialLiftNumerator_readback
#print axioms walshSpatialLiftNumerator_card

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootClamped
import AdaptiveWalshVisitRootTrajectory
import AdaptiveWalshVisitRootSchedule

/-! # Exact-schedule occurrences: node words match `WalshPieceStepContract.runs`

For `k σ`, an arbitrary state stream `state : ℕ → ℕ → Record k`, and
`j : Fin (exactSchedule k σ).length`, let

`o := ⟨k, σ, state, posOfExact k σ j⟩ : Occurrence`.

The `runs` field of `WalshPieceStepContract` (at the singleton index with
parameters `k, σ`, cf. `AdaptiveWalshEmittedSweep`) uses, at `j`, the input
`send (Header.wire (walshArity k) ((exactSchedule k σ).get j),
  words (extent (walshArity k) (walshBatchWidth k) k σ) (state j.val))`
and the output with `state (j.val + 1)` in place of `state j.val`.
This file proves `o.node.input` / `o.node.output` equal those exact
expressions, together with the level equality
`o.shape.level = ((exactSchedule k σ).get j).level`.  The only ingredients
are `Occurrence.input`/`Occurrence.output` (Root ABI) and
`shape_posOfExact` (Root Schedule). -/

namespace AdaptiveTape.SharedExecution.VisitSplice.Root

open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open PhysicalWalsh PhysicalWalsh.Pieces PhysicalWalsh.GroupedCommand
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0

noncomputable section

/-- The occurrence at exact-schedule index `j` with ambient state stream
`state`: `⟨k, σ, state, posOfExact k σ j⟩`. -/
def exactOccurrence (k σ : ℕ) (state : ℕ → ℕ → Record k)
    (j : Fin (exactSchedule k σ).length) : Occurrence :=
  ⟨k, σ, state, posOfExact k σ j⟩

/-- Its shape is the exact-schedule shape at `j`. -/
theorem exactOccurrence_shape (k σ : ℕ) (state : ℕ → ℕ → Record k)
    (j : Fin (exactSchedule k σ).length) :
    (exactOccurrence k σ state j).shape = (exactSchedule k σ).get j :=
  shape_posOfExact k σ j

/-- **Level equality** at the exact index. -/
theorem exactOccurrence_level (k σ : ℕ) (state : ℕ → ℕ → Record k)
    (j : Fin (exactSchedule k σ).length) :
    (exactOccurrence k σ state j).shape.level =
      ((exactSchedule k σ).get j).level := by
  rw [exactOccurrence_shape]

/-- **Input words:** `o.node.input` is the exact `runs` input expression at
`j`: header from `(exactSchedule k σ).get j`, words over `span k σ =
extent (walshArity k) (walshBatchWidth k) k σ` of `state j.val`. -/
theorem exactOccurrence_input (k σ : ℕ) (state : ℕ → ℕ → Record k)
    (j : Fin (exactSchedule k σ).length) :
    (exactOccurrence k σ state j).node.input =
      send (Header.wire (walshArity k) ((exactSchedule k σ).get j),
        words (extent (walshArity k) (walshBatchWidth k) k σ) (state j.val)) := by
  rw [Occurrence.input]
  show send (Header.wire (walshArity k)
        ((agenda k σ).get (posOfExact k σ j)),
      words (span k σ) (state j.val)) = _
  rw [shape_posOfExact]

/-- **Output words:** `o.node.output` is the exact `runs` output expression
at `j`, with `state (j.val + 1)`. -/
theorem exactOccurrence_output (k σ : ℕ) (state : ℕ → ℕ → Record k)
    (j : Fin (exactSchedule k σ).length) :
    (exactOccurrence k σ state j).node.output =
      send (Header.wire (walshArity k) ((exactSchedule k σ).get j),
        words (extent (walshArity k) (walshBatchWidth k) k σ)
          (state (j.val + 1))) := by
  rw [Occurrence.output]
  show send (Header.wire (walshArity k)
        ((agenda k σ).get (posOfExact k σ j)),
      words (span k σ) (state (j.val + 1))) = _
  rw [shape_posOfExact]

/-- The input, output and level identifications at `j`, bundled. -/
theorem exactOccurrence_input_output_level (k σ : ℕ)
    (state : ℕ → ℕ → Record k) (j : Fin (exactSchedule k σ).length) :
    (exactOccurrence k σ state j).node.input =
        send (Header.wire (walshArity k) ((exactSchedule k σ).get j),
          words (extent (walshArity k) (walshBatchWidth k) k σ) (state j.val)) ∧
      (exactOccurrence k σ state j).node.output =
        send (Header.wire (walshArity k) ((exactSchedule k σ).get j),
          words (extent (walshArity k) (walshBatchWidth k) k σ)
            (state (j.val + 1))) ∧
      (exactOccurrence k σ state j).shape.level =
        ((exactSchedule k σ).get j).level :=
  ⟨exactOccurrence_input k σ state j, exactOccurrence_output k σ state j,
    exactOccurrence_level k σ state j⟩

#print axioms exactOccurrence_shape
#print axioms exactOccurrence_level
#print axioms exactOccurrence_input
#print axioms exactOccurrence_output
#print axioms exactOccurrence_input_output_level

end

end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

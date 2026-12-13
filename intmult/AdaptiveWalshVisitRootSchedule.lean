/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootABI

namespace AdaptiveTape.SharedExecution.VisitSplice.Root
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open PhysicalWalsh PhysicalWalsh.Pieces PhysicalWalsh.GroupedCommand
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
noncomputable section

/-- The exact piece schedule appearing in `WalshPieceStepContract.runs`
(`AdaptiveWalshEmittedSweep`), at parameters `k, σ`. -/
abbrev exactSchedule (k σ : ℕ) : List Shape :=
  PhysicalWalsh.Pieces.schedule (walshArity k) (walshBatchWidth k)
    (walshBatchWidth_pos k) k σ (componentBits k)

/-- The agenda used at the root is exactly the contract schedule:
`agenda k σ = schedule (A k) (W k) _ k σ (componentBits k)` by definition,
`W k` is definitionally `walshBatchWidth k`, and `A_eq_walshArity` rewrites
`A k` to `walshArity k`; the positivity proofs agree by proof irrelevance. -/
theorem agenda_eq_exactSchedule (k σ : ℕ) :
    agenda k σ = exactSchedule k σ := by
  show PhysicalWalsh.Pieces.schedule (A k) (W k) _ k σ (componentBits k) = _
  rw [A_eq_walshArity]

theorem agenda_length_eq_exactSchedule_length (k σ : ℕ) :
    (agenda k σ).length = (exactSchedule k σ).length :=
  congrArg List.length (agenda_eq_exactSchedule k σ)

/-- Reindex a contract-schedule index to the identical agenda position.
This is the index map used to transport `WalshPieceStepContract.runs`
runs (indexed by `Fin (exactSchedule k σ).length`) to agenda positions. -/
def posOfExact (k σ : ℕ) (j : Fin (exactSchedule k σ).length) :
    Fin (agenda k σ).length :=
  ⟨j.val, by rw [agenda_length_eq_exactSchedule_length]; exact j.isLt⟩

theorem posOfExact_val (k σ : ℕ) (j : Fin (exactSchedule k σ).length) :
    (posOfExact k σ j).val = j.val :=
  rfl

/-- The shape at the reindexed agenda position is the contract shape. -/
theorem shape_posOfExact (k σ : ℕ) (j : Fin (exactSchedule k σ).length) :
    (agenda k σ).get (posOfExact k σ j) = (exactSchedule k σ).get j := by
  have aux : ∀ {l l' : List Shape}, l = l' → ∀ (i : Fin l.length) (j' : Fin l'.length),
      i.val = j'.val → l.get i = l'.get j' := by
    intro l l' h i j' hij
    subst h
    have : i = j' := Fin.ext hij
    subst this
    rfl
  exact aux (agenda_eq_exactSchedule k σ) (posOfExact k σ j) j rfl

/-- For each index in the exact contract schedule there is an agenda
position with the same value, the same shape level, and the same header
`Header.wire (walshArity k) ·` as used in `WalshPieceStepContract.runs`. -/
theorem exists_pos_val_level_header (k σ : ℕ)
    (j : Fin (exactSchedule k σ).length) :
    ∃ pos : Fin (agenda k σ).length,
      pos.val = j.val ∧
      ((agenda k σ).get pos).level = ((exactSchedule k σ).get j).level ∧
      Header.wire (walshArity k) ((agenda k σ).get pos) =
        Header.wire (walshArity k) ((exactSchedule k σ).get j) ∧
      (agenda k σ).get pos = (exactSchedule k σ).get j := by
  refine ⟨posOfExact k σ j, rfl, ?_, ?_, shape_posOfExact k σ j⟩
  · rw [shape_posOfExact]
  · rw [shape_posOfExact]

#print axioms agenda_eq_exactSchedule
#print axioms agenda_length_eq_exactSchedule_length
#print axioms posOfExact_val
#print axioms shape_posOfExact
#print axioms exists_pos_val_level_header

end
end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

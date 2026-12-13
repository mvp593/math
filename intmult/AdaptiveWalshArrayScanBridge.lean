/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshArrayExecution
import AdaptiveWalshPackedScan
import AdaptivePrecisionSchedule

/-! # One emitted array instruction stage

The generic array precision development defines its record trajectory by
`walshArrayRecords`. This file connects the packed tape scan to one complete
coordinatewise multiply-add stage of that trajectory. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space

def walshArrayMulAddPlan {n : ℕ} (q : Fin n → HermiteFraction)
    (source destination : Fin n → Fin n) : Fin n → WalshArrayEntry (Fin n) :=
  fun i => .mulAdd (q i) (source i) (destination i)

theorem walshArrayMulAddPlan_records_one {n k : ℕ}
    (q : Fin n → HermiteFraction) (source destination : Fin n → Fin n)
    (state : Fin n → FixedPoint.Record k) :
    walshArrayRecords (fun _ => walshArrayMulAddPlan q source destination) state 1 =
      fun i => walshGrainMulAdd (q i) (state (source i)) (state (destination i)) := by
  funext i
  rfl

/-- The packed rational scan emits exactly the represented-record state
`walshArrayRecords` after one complete all-coordinate multiply-add stage.
Its bounds are inherited unchanged from `walshFixedPointScan_bounded`. -/
theorem walshArrayMulAddStage_bounded {I : Type} (n k b : I → ℕ)
    (q : (i : I) → Fin (n i) → HermiteFraction)
    (source destination : (i : I) → Fin (n i) → Fin (n i))
    (state : (i : I) → Fin (n i) → FixedPoint.Record (k i))
    (coeffWidth : ∀ i j,
      (q i j).1.2.length + (q i j).2.length + 1 ≤ b i) :
    let packed i := List.ofFn fun j =>
      (q i j, Dusk.mark (state i (source i j)), Dusk.mark (state i (destination i j)))
    let rows i : List Dusk.Pair := List.ofFn fun j : Fin (n i) =>
      Dusk.mark ((walshArrayMulAddPlan (q i) (source i) (destination i) j).rounded
        (state i) : FixedPoint.Record (k i))
    let width i := 768 * k i + 2 * b i + 52
    let volume i := n i * (384 * k i + 24) + 1
    BoundedTask
      (fun i => size (packed i) + volume i +
        n i * (16384 * (width i * b i)))
      (fun i => size (packed i) + volume i + 16384 * width i)
      (fun i => send (packed i))
      (fun i => send (rows i)) := by
  intro packed rows width volume
  have base := walshFixedPointScan_bounded k n b q
    (fun i j => state i (source i j)) (fun i j => state i (destination i j)) coeffWidth
  have output (i : I) : rows i =
      List.ofFn (fun j => Dusk.mark (walshGrainMulAdd (q i j)
        (state i (source i j)) (state i (destination i j)))) := by
    apply congrArg List.ofFn
    funext j
    rfl
  exact base.conform
    (fun _ => rfl) (fun i => rfl) (fun _ => rfl)
    (fun i => congrArg send (output i))

theorem walshArrayMulAddStage_records {n k : ℕ}
    (q : Fin n → HermiteFraction)
    (source destination : Fin n → Fin n)
    (state : Fin n → FixedPoint.Record k) :
    (fun i => walshGrainMulAdd (q i) (state (source i)) (state (destination i))) =
      walshArrayRecords (fun _ => walshArrayMulAddPlan q source destination)
        state 1 := by
  exact (walshArrayMulAddPlan_records_one q source destination state).symm

private theorem walshArraySingletonBlocks {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (op : ℕ → E →L[ℝ] E) (A : ℝ) (s n : ℕ)
    (boundAt : ∀ t < n, ‖op (s+t)‖ ≤ A) :
    IntervalBlocks (fun i l => l = 1 ∧ ‖op i‖ ≤ A) s n n := by
  induction n generalizing s with
  | zero => exact .nil s
  | succ n ih =>
    have hblocks : IntervalBlocks (fun i l => l = 1 ∧ ‖op i‖ ≤ A)
        s (1+n) (n+1) := by
      refine @IntervalBlocks.cons _ s 1 n n ?_ ?_
      · constructor
        · rfl
        · simpa using boundAt 0 (by omega)
      · apply ih (s + 1)
        intro t ht
        have h := boundAt (t+1) (by omega)
        have eq : s + (t+1) = s + (1+t) := by omega
        rw [eq] at h
        have eq' : s + (1+t) = s + 1 + t := by omega
        rw [eq'] at h
        exact h
    simpa [Nat.add_comm] using hblocks

/-- A concrete norm bound for every emitted one-stage operator gives the
rank-zero nested certificate for that contiguous stage list. This is the
base case needed before grouping contracting child intervals at higher rank. -/
theorem walshArrayNestedInterval_rankZero {ι : Type*} [Fintype ι]
    (plan : ℕ → ι → WalshArrayEntry ι) (A : ℝ) (B start count : ℕ)
    (fits : count ≤ B)
    (stageNorm : ∀ t < count,
      ‖walshArrayOperator (plan (start+t))‖ ≤ A) :
    NestedInterval (fun t => walshArrayOperator (plan t)) A B 0 start count := by
  refine ⟨count, fits, ?_⟩
  exact walshArraySingletonBlocks (fun t => walshArrayOperator (plan t)) A
    start count stageNorm

#print axioms walshArrayMulAddPlan_records_one
#print axioms walshArrayMulAddStage_bounded
#print axioms walshArrayMulAddStage_records
#print axioms walshArrayNestedInterval_rankZero

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

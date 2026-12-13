/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPairedRowDyn
import AdaptiveWalshPairedChecks

/-! # Dynamic all-check map on a prepared transposed input -/
open private asRecord from AdaptiveWalshMomentPacket
open private walshPackedRowWidth from AdaptiveWalshTapeRepairRows
namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.IntegerMultiplication.Grid
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshContext
open TapeDeck
open scoped BigOperators

/-- Input-forest work, with one runtime row task per scheduled degree. -/
def walshPreparedBankWork (k C e : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2)
    (p : List WalshMomentSlice × List (Tally × Tally)) : ℕ :=
  costSum (fun d => walshPairDynRowMapWork k C e sign (walshAddressDenominator k) (d, p.1)) p.2
    + (Task.forest (fun d => walshPairDynColumnForest sign (walshAddressDenominator k) d p.1) p.2).count

/-- All scheduled rows from one already prepared column bank. -/
def walshPreparedBankOut (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2)
    (p : List WalshMomentSlice × List (Tally × Tally)) : List (List Dusk.Pair) :=
  p.2.map (fun d => p.1.map (fun col => walshPairDynOut sign (walshAddressDenominator k)
    (d.1, (d.2, (col, (walshPairDynPark sign (walshAddressDenominator k) d, []))))))

/-- Run the row map for all entries of an arbitrary provided schedule, sharing the prepared columns. -/
theorem walshPreparedBank_task (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) :
    ∃ C e : ℕ, Code.Task (walshPreparedBankWork k C e sign)
      (fun p : List WalshMomentSlice × List (Tally × Tally) =>
        Task.forest (fun d => walshPairDynColumnForest sign (walshAddressDenominator k) d p.1) p.2)
      (fun p => send (walshPreparedBankOut k sign p)) := by
  obtain ⟨C, e, row⟩ := walshPairDynRowMap_task k sign (walshAddressDenominator k)
  refine ⟨C, e, ?_⟩
  have mapped := Task.mapTask (X := Tally × Tally) (List WalshMomentSlice)
    (fun p d => walshPairDynColumnForest sign (walshAddressDenominator k) d p)
    (fun p d => send (p.map (fun col => walshPairDynOut sign (walshAddressDenominator k)
      (d.1, (d.2, (col, (walshPairDynPark sign (walshAddressDenominator k) d, [])))))))
    (a := fun p d => walshPairDynRowMapWork k C e sign (walshAddressDenominator k) (d, p))
    (B := fun _ _ => True)
    (row.on (fun i : {q : List WalshMomentSlice × (Tally × Tally) // True} =>
      (i.val.2, i.val.1)))
  have h := mapped.on (fun p : List WalshMomentSlice × List (Tally × Tally) =>
    (⟨(p.1, p.2), by intro i hi; trivial⟩ :
      {q : List WalshMomentSlice × List (Tally × Tally) // ∀ i ∈ q.2, True}))
  exact h.conform (fun p => rfl) (fun p => rfl) (fun p => by
    change Task.forest (fun d => send (p.1.map fun col => walshPairDynOut sign
      (walshAddressDenominator k) (d.1, (d.2, (col,
        (walshPairDynPark sign (walshAddressDenominator k) d, [])))))) p.2 =
      send (walshPreparedBankOut k sign p)
    rw [← Task.forest_map send, Task.forest_send]
    rfl)

/-! ## Generated schedule and exact check-bank row order -/

/-- Actual check schedule, with both dynamically computed unary tallies. -/
def walshPreparedGeneratedSchedule (k : ℕ) : List (Tally × Tally) :=
  (walshDegreeScales (tally (walshPackedRowWidth k)) (tally (walshRepairChecks k))).zip
    (Iter.lineup (tally (walshRepairChecks k)))

theorem walshPreparedGeneratedSchedule_eq (k : ℕ) :
    walshPreparedGeneratedSchedule k = List.ofFn (fun i : Fin (walshRepairChecks k) =>
      (walshScaleAt (tally (walshPackedRowWidth k)) (tally i.val), tally i.val)) := by
  unfold walshPreparedGeneratedSchedule
  rw [walshDegreeScales_eq, Iter.lined]
  apply List.ext_getElem
  · simp
  · intro n hn1 hn2
    simp only [List.getElem_zip, List.getElem_ofFn]

set_option maxHeartbeats 1000000 in
theorem walshPreparedBankOut_eq_checkBank (a W : ℕ) {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) :
    walshPreparedBankOut k sign
      (walshRowBank a W width x, walshPreparedGeneratedSchedule k) =
      walshPairCheckBank a W width x sign := by
  unfold walshPreparedBankOut
  rw [walshPreparedGeneratedSchedule_eq]
  change List.map (fun d => (walshRowBank a W width x).map
      (fun col => walshPairDynOut sign (walshAddressDenominator k)
        (d.1, (d.2, (col, (walshPairDynPark sign (walshAddressDenominator k) d, []))))))
      (List.ofFn _) = _
  rw [List.map_ofFn, walshPairCheckBank_def]
  apply congrArg List.ofFn
  funext i
  have ht : walshScaleAt (tally (walshPackedRowWidth k)) (tally i.val) =
      tally (walshScaledScale k i.val) := by
    apply List.ext_getElem
    · rw [walshPairCheckScale, tally_length]
    · intro n hn₁ hn₂
      exact Subsingleton.elim _ _
  simp only [Function.comp_apply, ht]
  exact walshPairDynRowMap_bank a W width x sign i

/-- Under the actual two-leg validity and fit guards, the bank output is the check-order marks. -/
theorem walshPreparedBankOut_marks (a W : ℕ) {k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (hdenR : ∀ (i : Fin (walshRepairChecks k)) (c : Fin (walshMomentLaneLength a W s)),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBank width x c)
        (walshScaledScale k i.val) i.val).2.2)
    (hfitR : ∀ (i : Fin (walshRepairChecks k)) (c : Fin (walshMomentLaneLength a W s)),
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBank width x c)
        (walshScaledScale k i.val) i.val).2.2)
    (hdenI : ∀ (i : Fin (walshRepairChecks k)) (c : Fin (walshMomentLaneLength a W s)),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBankIm width x c)
        (walshScaledScale k i.val) i.val).2.2)
    (hfitI : ∀ (i : Fin (walshRepairChecks k)) (c : Fin (walshMomentLaneLength a W s)),
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBankIm width x c)
        (walshScaledScale k i.val) i.val).2.2) :
    walshPreparedBankOut k sign
      (walshRowBank a W width x, walshPreparedGeneratedSchedule k) =
      List.ofFn (fun i : Fin (walshRepairChecks k) =>
        walshPairedRowMarks a W s width x sign (walshScaledScale k i.val) i.val) := by
  rw [walshPreparedBankOut_eq_checkBank]
  rw [walshPairCheckBank_def]
  apply congrArg List.ofFn
  funext i
  exact walshPairCheckRow_marks a W s width x sign hdenR hfitR hdenI hfitI i

#print axioms walshPreparedBankWork
#print axioms walshPreparedBankOut
#print axioms walshPreparedBank_task
#print axioms walshPreparedGeneratedSchedule
#print axioms walshPreparedGeneratedSchedule_eq
#print axioms walshPreparedBankOut_eq_checkBank
#print axioms walshPreparedBankOut_marks

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

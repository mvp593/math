/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPairedCheckBankDyn
import OAI.Computability.NearSquareRoot.PrecisionCartesian

/-! # Charged runtime construction of the all-degree column forest -/
namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.IntegerMultiplication.Grid
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space

abbrev WalshSetupDegree := List WalshMomentSlice × (Tally × Tally)
abbrev WalshSetupBank := List WalshMomentSlice × List (Tally × Tally)

/-- The actual input of one paired record command. -/
def walshSetupTag (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2)
    (q : WalshMomentSlice × (Tally × Tally)) : WalshPairDyn :=
  (q.2.1, q.2.2, q.1, walshPairDynPark sign (walshAddressDenominator k) q.2, [])

theorem walshSetupTag_easy (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) :
    Easy (walshSetupTag k sign) := by
  have deg : Easy (fun q : WalshMomentSlice × (Tally × Tally) => q.2) := Easy.snd
  have tail := deg.compose (walshPairDynPark_easy k sign (walshAddressDenominator k))
  have head : Easy (fun _ : WalshMomentSlice × (Tally × Tally) => (tally k, walshSignWord sign)) :=
    Easy.const _
  have park : Easy (fun q : WalshMomentSlice × (Tally × Tally) =>
      walshPairDynPark sign (walshAddressDenominator k) q.2) := head.pair tail
  unfold walshSetupTag
  exact (deg.compose Easy.fst).pair ((deg.compose Easy.snd).pair
    (Easy.fst.pair (park.pair (Easy.const ([] : WalshMomentSlice)))))

/-- Work of copying the degree to all columns, then tagging the copies. -/
def walshSetupDegreeWork (p : WalshSetupDegree) : ℕ :=
  (size p.1 + (p.1.length + 1) * size p.2) +
    (size (p.1.map fun col => (col, p.2)) + costSum size (p.1.map fun col => (col, p.2)))

theorem walshSetupOneDegree_task (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) :
    Code.Task walshSetupDegreeWork (fun p => send p)
      (fun p => walshPairDynColumnForest sign (walshAddressDenominator k) p.2 p.1) := by
  have broadcast := Cartesian.broadcastRight (X := WalshMomentSlice) (Y := Tally × Tally)
  have tag := (Computes.mapping (walshSetupTag_easy k sign)).on
    (fun p : WalshSetupDegree => p.1.map fun col => (col, p.2))
  refine (broadcast.compose tag).conform (fun _ => rfl) (fun _ => rfl) (fun p => ?_)
  rw [walshPairDynColumnForest_eq, List.map_map]
  rfl

/-- Copy the columns once for every runtime degree, then prepare each resulting row. -/
def walshSetupBankWork (p : WalshSetupBank) : ℕ :=
  ((p.2.length + 1) * size p.1 + size p.2) +
    (costSum (fun d => walshSetupDegreeWork (p.1,d)) p.2 +
      (Task.forest (fun d => send (p.1,d)) p.2).count)

def walshSetupBankForest (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2)
    (p : WalshSetupBank) : Tree :=
  Task.forest (fun d => walshPairDynColumnForest sign (walshAddressDenominator k) d p.1) p.2

theorem walshSetupBank_task (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) :
    Code.Task walshSetupBankWork (fun p => send p) (walshSetupBankForest k sign) := by
  have first := Cartesian.broadcastLeft (X := List WalshMomentSlice) (Y := Tally × Tally)
  have mapped := Task.mapTask (X := Tally × Tally) (List WalshMomentSlice)
    (fun cols d => send (cols,d))
    (fun cols d => walshPairDynColumnForest sign (walshAddressDenominator k) d cols)
    (a := fun cols d => walshSetupDegreeWork (cols,d)) (B := fun _ _ => True)
    ((walshSetupOneDegree_task k sign).on
      (fun p : {q : WalshSetupDegree // True} => p.val))
  have hm := mapped.on (fun p : WalshSetupBank =>
    (⟨p, by simp⟩ : {q : WalshSetupBank // ∀ d ∈ q.2, True}))
  have next := hm.conform (fun _ => rfl) (fun p => by
    change Task.forest (fun d => send (p.1,d)) p.2 = send (p.2.map fun d => (p.1,d))
    rw [← Task.forest_map send, Task.forest_send]) (fun _ => rfl)
  exact first.compose next

/-- The runtime bank, from a column list and a schedule, with every setup copy charged. -/
theorem walshSetupPreparedBank_bounded (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) :
    ∃ C e : ℕ, BoundedTask
      (fun p => walshSetupBankWork p + walshPreparedBankWork k C e sign p)
      (fun p => size p + (walshSetupBankWork p + walshPreparedBankWork k C e sign p))
      (fun p => send p) (fun p => send (walshPreparedBankOut k sign p)) := by
  obtain ⟨C, e, bank⟩ := walshPreparedBank_task k sign
  exact ⟨C, e, Space.BoundedTask.of_time ((walshSetupBank_task k sign).compose bank)⟩

#print axioms walshSetupTag_easy
#print axioms walshSetupOneDegree_task
#print axioms walshSetupBank_task
#print axioms walshSetupPreparedBank_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

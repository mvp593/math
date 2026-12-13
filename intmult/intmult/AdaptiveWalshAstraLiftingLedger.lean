/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraLiftingColumns

/-! Direct discharge at the `site_volume`, `routePrice` invoice. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted.Lift
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space FixedPoint
noncomputable section
set_option maxHeartbeats 420000

theorem funded (k m : ℕ) (hm : 0 < m) :
    (m+1)*((walshShiftCount k+1)*(k+1)) ≤ walshShiftCount k*(m*(384*k+24))+1 := by
  have hr : 0 < walshShiftCount k := by unfold walshShiftCount; positivity
  calc
    _ ≤ (2*m)*((2*walshShiftCount k)*(k+1)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
    _ = walshShiftCount k*(m*(4*(k+1))) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))).trans (Nat.le_succ _)

theorem physical_columns {I : Type} (k m V : I → ℕ)
    (small : ∀ i, walshShiftCount (k i) ≤ k i) (pos : ∀ i, 0 < m i)
    (volume : ∀ i, walshShiftCount (k i)*(m i*(384*k i+24))+1 = V i)
    (f : (i : I) → Fin (m i) → Fin (walshRepairChecks (k i)) → Record (k i)) :
    BoundedTask (fun i => (walshShiftCount (k i)+1)*V i) V
      (fun i => send ((tally (bits (k i)),tally (k i)),
        List.ofFn fun j => List.ofFn fun l => Dusk.mark (f i j l)))
      (fun i => send (List.ofFn fun j : Fin (m i) => List.ofFn fun b : Fin (walshShiftCount (k i)) =>
        Dusk.mark (realLeg b.val (f i j)))) := by
  have h (i : I) := (funded (k i) (m i) (pos i)).trans (volume i).le
  exact (Rack.concrete k m small f).mono (fun i => Nat.mul_le_mul_left _ (h i)) h

#print axioms funded
#print axioms physical_columns
end
end AdaptiveTape.SharedExecution.AstraWeighted.Lift
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

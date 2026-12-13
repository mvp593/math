/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankPower
import AdaptiveWalshStrokeFreeSafe
import AdaptiveWalshAstraPredictBudget

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
open OAI.Computability.NearSquareRoot PhysicalWalshNode WalshGeneratedPhysical
open AstraPredict AstraPredict.Pencil.Film
open private visit_count from AdaptiveWalshChargedPrecision
open private p queries_eq from AdaptiveWalshSharedPencil
open private halfCount from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 350000

theorem labels_W (k : ℕ) : (Gather.labels k).length ≤ W k := by
  rw [Gather.labels,List.length_map,List.length_finRange]
  exact Nat.le_mul_of_pos_left _ (by unfold walshShiftCount; positivity : 0 < walshShiftCount k)

theorem pairs_W (k : ℕ) : (pairs k).length ≤ W k ^ 2 := by
  have aux (l : List (Fin (p k+1))) :
      (l.flatMap fun j => (Gather.labels k).map (j,·)).length = l.length * (Gather.labels k).length := by
    induction l with
    | nil => simp
    | cons j l ih => simp [ih, Nat.add_mul, Nat.add_comm]
  rw [pairs,aux,List.length_finRange,queries_eq,pow_two]
  exact Nat.mul_le_mul (query_W k) (labels_W k)

theorem mass_reserve (k : ℕ) : massBound k ≤ reserve k := by
  apply into_reserve (n := 2) _ (by decide)
  rw [pow_two]
  exact Nat.mul_le_mul_right _ (W_two k)

theorem axis_reserve (k : ℕ) : axisBound k ≤ reserve k := by
  simpa [axisBound] using cast_reserve (factor (k := k) (m := 2) (c := 8) (n := 3) (by decide)) (by decide)

theorem common_reserve (k : ℕ) : 32 * (W k:ℝ) ≤ reserve k := by
  simpa using cast_reserve (factor (k := k) (m := 1) (c := 32) (n := 5) (by decide)) (by decide)

theorem entries_reserve (k : ℕ) : ((scheduledChargedEntries k).length:ℝ) ≤ reserve k :=
  cast_reserve (visit_count k) (by decide)

theorem rect_reserve (k : ℕ) : (chargedRectCount k:ℝ) + (freeList k).length ≤ reserve k := by
  have h := rect_total k
  have a : 2 * W k ≤ W k ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (W_two k)
  simpa using cast_reserve (h.trans a) (by decide)

theorem half_reserve (k : ℕ) : ‖(halfCount k:ℂ)‖ ≤ reserve k := by
  have h := cast_reserve (k := k) (n := 1) (x := walshQueryCount k) (by simpa using query_W k) (by decide)
  simp only [halfCount,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,norm_div,Complex.norm_natCast,
    Complex.norm_ofNat]
  exact (div_le_self (by positivity) (by norm_num)).trans h

#print axioms pairs_W
#print axioms mass_reserve
#print axioms axis_reserve
#print axioms common_reserve
#print axioms entries_reserve
#print axioms rect_reserve
#print axioms half_reserve
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

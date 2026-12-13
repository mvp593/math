/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeShifts
import AdaptiveWalshChosenCircuit
import AdaptiveWalshAstraWeightedLedger
import AdaptiveWalshAstraPredictTariff

namespace AdaptiveTape.SharedExecution.AstraWeighted.Wiring
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space FixedPoint
open VisitSplice WalshGeneratedPhysical Filter AstraPredict
open NativeSite.AstraMint.StrokeCols
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem lastPair_length {p : Parent} (w : Wiring p) (x : p.Bank) :
    (w.lastPair x).length = 2 * quota p.k := by
  unfold lastPair serialJobs
  rw [List.length_append, jobs_length, jobs_length, quota_length, quota_length, two_mul]

theorem leg_eq_shifted {p : Parent} (x : p.Bank) : leg x = shifted x := rfl

/-- The last ordinary command in the chosen circuit. Restrict the task
family before obtaining the command, so its program is independent of
both the outer clock and the particular occurrence. -/
theorem shifts {I : Type} (P : I → Parent) (W : (i : I) → Wiring (P i))
    (X : (i : I) → (P i).Bank) :
    Local P (fun i => post ((W i).z (X i)) ((W i).fz (X i)))
      (fun i => lifted ((W i).z (X i)) ((W i).fz (X i))) (fun i => (W i).lastPair (X i)) := by
  obtain ⟨cut,build⟩ := wireShifts
  let J := { i : I // cut ≤ (P i).k ∧ walshShiftCount (P i).k ≤ (P i).k ∧ Route.Good (P i) (P i).k }
  obtain ⟨cmd,C,run⟩ := build (fun j : J => P j.1)
    (fun j => (W j.1).z (X j.1)) (fun j => (W j.1).fz (X j.1))
    (fun j => j.2.1) (fun j => j.2.2.1) (fun j => j.2.2.2.width)
    (fun j => j.2.2.2.low) (fun j => j.2.2.2.high)
  refine ⟨cmd,2*C,?_⟩
  filter_upwards [eventually_ge_atTop cut, Horner.shifts_eventual] with k hk hs
  intro i h env r b hr
  have he := h.eq
  subst k
  let j : J := ⟨i,hk,hs,h⟩
  have hv : 1 ≤ (P i).volume := AdaptiveWalshVisitSpace.volume_pos (P i)
  have ht : t (P i) ≤ (((W i).lastPair (X i)).length + 1) * (P i).volume := by
    rw [lastPair_length]
    exact route_limit (P i)
  have ht' : 1 ≤ t (P i) := Nat.mul_pos (Nat.succ_pos _) hv
  have space : C * ((P i).volume + 1) ≤ 2*C*(P i).volume := by
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  refine (run j env r b hr).mono ?_ (Nat.add_le_add_left space b) space
  change C * (t (P i) + 1) ≤ _
  rw [mul_comm 2, mul_assoc C, mul_assoc C, mul_assoc 2]
  exact Nat.mul_le_mul_left _ (by omega)

#print axioms lastPair_length
#print axioms leg_eq_shifted
#print axioms shifts
end
end AdaptiveTape.SharedExecution.AstraWeighted.Wiring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

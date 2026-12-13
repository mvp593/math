/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeBoost
import AdaptiveWalshStrokeCommand

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space FixedPoint
open VisitSplice WalshGeneratedPhysical Filter AstraPredict Route
open NativeSite.AstraMint.StrokeCols
noncomputable section
set_option maxHeartbeats 770000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
variable {p : Parent} (w : Wiring p) (x : p.Bank)

def left := lowered (converted w.d.z .inverseZ (raised (w.solve x false)))
def right := lowered (converted w.d.fz .inverseFZ (raised (w.solve x true)))
def back := serialJobs .inverseZ .inverseFZ w.d.z w.d.fz (raised (w.solve x false)) (raised (w.solve x true))

def circuit : Lookup.Circuit p where
  first := w.first
  second := w.second
  third := w.third
  fourth := w.fourth
  z := leg (left w x)
  fz := leg (right w x)
  middle := w.firstPair x ++ back w x
  order := by simp only [Wiring.firstPair,pairJobs,back,serialJobs,Route.checks,List.map_append,
    Parent.jobs_visits,List.append_assoc]

theorem back_length : (back w x).length = 2 * quota p.k := by
  unfold back serialJobs
  rw [List.length_append,jobs_length,jobs_length,quota_length,quota_length,two_mul]

variable {I : Type} (P : I → Parent) (W : (i : I) → Wiring (P i)) (X : (i : I) → (P i).Bank)

theorem finish : Local P (fun i => post (left (W i) (X i)) (right (W i) (X i)))
    (fun i => lifted (left (W i) (X i)) (right (W i) (X i))) (fun i => back (W i) (X i)) := by
  obtain ⟨cut,build⟩ := wireShifts
  let J := { i : I // cut ≤ (P i).k ∧ walshShiftCount (P i).k ≤ (P i).k ∧ Good (P i) (P i).k }
  obtain ⟨cmd,C,run⟩ := build (fun j : J => P j.1)
    (fun j => left (W j.1) (X j.1)) (fun j => right (W j.1) (X j.1))
    (fun j => j.2.1) (fun j => j.2.2.1) (fun j => j.2.2.2.width)
    (fun j => j.2.2.2.low) (fun j => j.2.2.2.high)
  refine ⟨cmd,2*C,?_⟩
  filter_upwards [eventually_ge_atTop cut,Horner.shifts_eventual] with k hk hs
  intro i h env r b hr
  have he := h.eq
  subst k
  let j : J := ⟨i,hk,hs,h⟩
  have hv : 1 ≤ (P i).volume := AdaptiveWalshVisitSpace.volume_pos (P i)
  have ht : t (P i) ≤ ((back (W i) (X i)).length + 1) * (P i).volume := by
    rw [back_length]; exact route_limit (P i)
  have ht' : 1 ≤ t (P i) := Nat.mul_pos (Nat.succ_pos _) hv
  have space : C * ((P i).volume + 1) ≤ 2*C*(P i).volume := by
    rw [mul_comm 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  refine (run j env r b hr).mono ?_ (Nat.add_le_add_left space b) space
  change C * (t (P i) + 1) ≤ _
  rw [mul_comm 2,mul_assoc C,mul_assoc C,mul_assoc 2]
  exact Nat.mul_le_mul_left _ (by omega)

#print axioms AdaptiveTape.SharedExecution.AstraWeighted.Recenter.finish
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

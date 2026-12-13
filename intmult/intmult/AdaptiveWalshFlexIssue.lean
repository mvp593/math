/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexDock

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Dock
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape AdaptiveWalshVisitSpace
noncomputable section
set_option maxHeartbeats 390000
set_option synthInstance.maxSize 1024

variable {I : Type} (d : Dock) (v : I → Frame) (z : (i : I) → (v i).p.Bank)
    {T U : Parent → ℕ}

def task (T U : Parent → ℕ) := BoundedTask (fun i => T (v i).p) (fun i => U (v i).p)
  (fun i => Tree.fork (send (Routes.ready (v i).p (v i).b)) (input d (v i)))
  (fun i => bank (z i))

theorem issue (ht : ∀ p, p.volume ≤ T p) (hu : ∀ p, p.volume ≤ U p)
    (run : task d v z T U) : ∃ cmd : Cmd, ∃ K : ℕ, ∀ i,
    SplitCost.Ticket (v i).p cmd (K*T (v i).p) (K*U (v i).p) (mark (v i).p (v i).b)
      (packed (v i).p (fromState d (v i))) (packed (v i).p (toState d (v i) (z i))) := by
  unfold task at run
  obtain ⟨cmd,A,exec⟩ := ((openTask d).on v).compose (run.left (fun i => park d (v i)))
  refine ⟨cmd,A*7,?_⟩
  intro i env r b hr
  let p := (v i).p
  have pos := volume_pos p
  have a := ht p
  have s := hu p
  have pt : A*(p.volume+T p+1) ≤ (A*7)*T p := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  have pu : A*(max p.volume (U p + (park d (v i)).count)+1) ≤ (A*7)*U p := by
    have h : (park d (v i)).count ≤ 5*p.volume := park_le d _
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  exact (exec i env r b hr).mono (pt.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    (Nat.add_le_add_left pu b) pu

#print axioms issue
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Dock
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

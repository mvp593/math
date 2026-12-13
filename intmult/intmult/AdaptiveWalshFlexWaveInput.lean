/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexWaveRun

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot Space
open WalshGeneratedPhysical VisitSplice MultiplierWorkDraft
open private pair_size from AdaptiveWalshFlexEdgesRun
noncomputable section
set_option maxHeartbeats 470000
variable {X : Type} {A : X → Type} {r : Regime (Sigma A)} {P : X → Parent} {s : Regime X}

/-- Compile the instruction forest from the original descriptor, parking both banks. -/
theorem waveInput (p : InterchangeProgram) (base : Environment s P)
    (b : Environment r (fun z => P z.1))
    (w : (i : X) → A i → Wave (P i).k) (l : (i : X) → List (A i))
    (gen : Generated r (k:=fun z => (P z.1).k) (fun z => (w z.1 z.2).1))
    (ls : r.Has (fun z => ticketsOf (P z.1) (w z.1 z.2).2))
    (plan : s.Has (fun i => (l i).map (fun e => r.header ⟨i,e⟩))) :
    ∃ n : ℕ, ∀ {I : Type} (j : I → X) (_ : ∀ i, n ≤ (P (j i)).k) (m : I → ℕ)
      (_ : ∀ i, m i ≤ (P (j i)).k+1)
      (_ : ∀ i, ∀ e ∈ l (j i), (w (j i) e).2.length ≤ m i ∧ ∀ f ∈ (w (j i) e).2, coeffWidth f.1 ≤ m i)
      (x a : (i : I) → (P (j i)).Bank),
      BoundedTask (fun i => ((l (j i)).length+1)*sweepTime p (P (j i)) (m i))
        (fun i => stepRoom (P (j i)))
        (fun i => .fork (s.header (j i)) (send (bank (x i),bank (a i))))
        (fun i => bank (waves (w (j i)) (l (j i)) (x i) (a i))) := by
  obtain ⟨n,run⟩ := waveRun p b w l gen ls
  obtain ⟨h,build⟩ := base.small plan
  refine ⟨n+h,?_⟩
  intro I j big m small limit x a
  obtain ⟨make,fit⟩ := build j (fun i => by have := big i; omega)
  have forest i : Task.forest (fun e => r.header ⟨j i,e⟩) (l (j i)) =
      send ((l (j i)).map (fun e => r.header ⟨j i,e⟩)) := by
    rw [← Task.forest_send,Task.forest_map]; rfl
  have step := run j (fun i => by have := big i; omega) m small limit
    (fun i => by rw [forest]; exact fit i) x a
  simp only [forest] at step
  refine BoundedTask.pipe ?_ step
  apply (make.left (fun i => send (bank (x i),bank (a i)))).bound 1 4
  · intro i
    have ht : (P (j i)).volume ≤ sweepTime p (P (j i)) (m i) :=
      (show (P (j i)).volume ≤ stepRoom (P (j i)) from Nat.le_add_left ..).trans
        ((show stepRoom (P (j i)) ≤ routeTime p (P (j i)) from Nat.le_add_left ..).trans (Nat.le_add_right ..))
    rw [one_mul]
    exact Nat.succ_le_succ (ht.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  · intro i
    have ha : (send (bank (x i),bank (a i))).count ≤ 3*(P (j i)).volume := pair_size _ _
    have hu : (P (j i)).volume ≤ stepRoom (P (j i)) := Nat.le_add_left ..
    omega

#print axioms waveInput
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

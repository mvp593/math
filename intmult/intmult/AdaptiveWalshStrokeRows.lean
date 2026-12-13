/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeFormation

namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space FixedPoint
open VisitSplice WalshGeneratedPhysical Filter AstraPredict
noncomputable section
set_option maxHeartbeats 700000
variable {I X Y : Type} [Codec X] [Codec Y] (P : I → Parent)

/-- Fixed nonrecursive work, with the sweep allowance in time only. -/
def StrokeLocal (x : I → X) (y : I → Y) :=
  ∃ cmd : Cmd, ∃ B : ℕ, ∀ᶠ k : ℕ in atTop, ∀ i, Route.Good (P i) k → ∀ env,
    Executes env cmd (send (x i)) (send (y i)) (B*forwardTime (P i)) (B*(P i).volume)

theorem strokeLocal_of_task (x : I → X) (y : I → Y) (k₀ : ℕ)
    (run : ∀ {J : Type} (f : J → I), (∀ j, k₀ ≤ (P (f j)).k) →
      (∀ j, Route.Good (P (f j)) (P (f j)).k) →
      BoundedTask (fun j => forwardTime (P (f j))) (fun j => (P (f j)).volume)
        (fun j => send (x (f j))) (fun j => send (y (f j)))) : StrokeLocal P x y := by
  let J := {i : I // k₀ ≤ (P i).k ∧ Route.Good (P i) (P i).k}
  obtain ⟨cmd,C,h⟩ := run (fun j : J => j.val) (fun j => j.2.1) (fun j => j.2.2)
  refine ⟨cmd,C*2,?_⟩
  filter_upwards [eventually_ge_atTop k₀] with k hk i hi env r b hr
  have he := hi.eq
  subst k
  have hv : 1 ≤ (P i).volume := AdaptiveWalshVisitSpace.volume_pos (P i)
  have ht : 1 ≤ forwardTime (P i) := Nat.mul_pos (by positivity) hv
  have dbl (n : ℕ) (hn : 1 ≤ n) : C*(n+1) ≤ C*2*n := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C (by omega)
  exact (h ⟨i,hk,hi⟩ env r b hr).mono (dbl _ ht) (Nat.add_le_add_left (dbl _ hv) b) (dbl _ hv)

theorem Wiring.strokeRows (W : (i : I) → Wiring (P i)) (x : (i : I) → (P i).Bank) :
    StrokeLocal P (fun i => ((W i).circuit (x i)).ask (x i))
      (fun i => packTwo (formed ((W i).forecast (x i))) (formed (x i))) := by
  obtain ⟨cut,m⟩ := minted_exists
  obtain ⟨K,h⟩ := strokeAsk
  apply strokeLocal_of_task P _ _ (max cut K)
  intro J f large good
  exact h m (P ∘ f) (fun j => ⟨(max_le_iff.mp (large j)).1,(good j).width,(good j).low,(good j).high⟩)
    (fun j => (max_le_iff.mp (large j)).2) (fun j => W (f j)) (fun j => x (f j))

#print axioms Wiring.strokeRows
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPipe

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical Filter AdaptiveWalshVisitSpace AstraPredict Route
open private keep keep_fit from AdaptiveWalshAstraPredictDispatch
noncomputable section
set_option maxHeartbeats 420000
variable {I X Y Z : Type} [Codec X] [Codec Y] [Codec Z]
variable {P : I → Parent} {x : I → X} {y : I → Y} {w : I → Z} {f : I → List Job} {a : Budget}

theorem Pipe.keepRight (h : a.Pipe P x y f) (u : Light P w) :
    a.Pipe P (fun i => (x i,w i)) (fun i => (y i,w i)) f := by
  obtain ⟨c,B,h⟩ := h; obtain ⟨C,u⟩ := u
  refine ⟨keep c,B+C+7,?_⟩
  filter_upwards [h,u] with k p q i hi body env time S child r base hr
  have hv := (volume_pos (P i)).trans (a.store_le _)
  have ht := (volume_pos (P i)).trans (a.scan_le _)
  have hz : (send (w i)).count ≤ C*a.store (P i) := (q i hi).trans (Nat.mul_le_mul_left C (a.store_le _))
  have g := keep_fit (p i hi body env time S child _ _ (hr.pile 0 (send (w i))))
  refine g.mono ?_ (by simp only [Nat.add_mul]; omega) (by simp only [Nat.add_mul]; omega)
  generalize (W (P i).k+1)^9 = m
  ring_nf; omega

theorem Pipe.before (h : a.Pipe P x y f) (u : a.Pipe P w x (fun _ => [])) : a.Pipe P w y f := u.join h

theorem Pipe.after (h : a.Pipe P x y f) (u : a.Pipe P y w (fun _ => [])) : a.Pipe P x w f := by
  simpa only [List.append_nil] using h.join u

theorem Pipe.map {J : Type} (h : a.Pipe P x y f) (j : J → I) :
    a.Pipe (P ∘ j) (x ∘ j) (y ∘ j) (f ∘ j) := by
  obtain ⟨cmd,B,h⟩ := h; refine ⟨cmd,B,?_⟩
  filter_upwards [h] with k r i hi
  exact r _ hi

theorem easy (a : Budget) (h : Light P x) {φ : X → Y} (e : Easy φ) :
    a.Pipe P x (fun i => φ (x i)) (fun _ => []) := a.stroke (Route.Pipe.easy h e).stroke

#print axioms Pipe.keepRight
#print axioms Pipe.before
#print axioms Pipe.after
#print axioms Pipe.map
#print axioms easy
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

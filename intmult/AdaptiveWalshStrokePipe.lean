/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeRows

namespace AdaptiveTape.SharedExecution.AstraPredict.Route
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical VisitSplice Filter AdaptiveWalshVisitSpace AstraWeighted
open private keep keep_fit from AdaptiveWalshAstraPredictDispatch
noncomputable section
set_option maxHeartbeats 720000

def StrokeRuns (p : Parent) (cmd : Cmd) (K : ℕ) (a b : Tree) (qs : List Job) :=
  ∀ (body : Cmd) (env : Env) (time : Projected → ℕ) (S : ℕ), Permit body env time S qs →
    ∀ r base, DeckCap base r → BoundedFits (body :: env) cmd
      (pile 0 a r) (pile 0 b r)
      (K*(qs.length+1+(W p.k+1)^9)*p.volume + (qs.map (time ∘ reached)).sum)
      (base+(S+K*p.volume)) (S+K*p.volume)

variable {I X Y Z : Type} [Codec X] [Codec Y] [Codec Z]
variable {P : I → Parent} {x : I → X} {y : I → Y} {w : I → Z} {f g : I → List Job}

def StrokePipe (P : I → Parent) (x : I → X) (y : I → Y) (f : I → List Job) :=
  ∃ cmd : Cmd, ∃ B : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ i, Good (P i) k → StrokeRuns (P i) cmd B (send (x i)) (send (y i)) (f i)

theorem Pipe.stroke (h : Pipe P x y f) : StrokePipe P x y f := by
  obtain ⟨cmd,B,h⟩ := h
  refine ⟨cmd,B,?_⟩
  filter_upwards [h] with k run i hi body env time S child r base hr
  exact (run i hi body env time S child r base hr).mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B (Nat.le_add_right ..))) _) le_rfl le_rfl

theorem StrokePipe.localRun (h : StrokeLocal P x y) : StrokePipe P x y (fun _ => []) := by
  obtain ⟨a,B,h⟩ := h
  refine ⟨a,B,?_⟩
  filter_upwards [h] with k run i hi body env time S child r base hr
  have le : B*(P i).volume ≤ S+B*(P i).volume := Nat.le_add_left ..
  refine (run i hi _ r base hr).mono ?_ (Nat.add_le_add_left le base) le
  unfold forwardTime
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B (Nat.le_add_left ..))).trans (Nat.le_add_right ..)

theorem StrokePipe.join (h : StrokePipe P x y f) (u : StrokePipe P y w g) :
    StrokePipe P x w (fun i => f i ++ g i) := by
  obtain ⟨c,B,h⟩ := h; obtain ⟨d,C,u⟩ := u
  refine ⟨c.join d,B+C+2,?_⟩
  filter_upwards [h,u] with k p q i hi body env time S child r base hr
  have hv := volume_pos (P i)
  let cap := S+(B+C+2)*(P i).volume
  have a := p i hi body env time S (fun j hj => child j (List.mem_append_left _ hj)) r base hr
  have b := q i hi body env time S (fun j hj => child j (List.mem_append_right _ hj)) r base hr
  have h : S+B*(P i).volume+1 ≤ cap := by unfold cap; simp only [Nat.add_mul]; omega
  have l : S+C*(P i).volume ≤ cap := by unfold cap; simp only [Nat.add_mul]; omega
  have t := (a.mono le_rfl (Nat.add_le_add_left (Nat.le_of_succ_le h) base) le_rfl).join
    (b.mono le_rfl (Nat.add_le_add_left l base) l) h
  refine t.mono ?_ le_rfl le_rfl
  simp only [List.length_append,List.map_append,List.sum_append]
  generalize (W (P i).k+1)^9 = m
  ring_nf; omega

theorem StrokePipe.keepRight (h : StrokePipe P x y f) (u : Light P w) :
    StrokePipe P (fun i => (x i,w i)) (fun i => (y i,w i)) f := by
  obtain ⟨a,B,h⟩ := h; obtain ⟨C,u⟩ := u
  refine ⟨keep a,B+C+7,?_⟩
  filter_upwards [h,u] with k p q i hi body env time S child r base hr
  have hv := volume_pos (P i)
  have hz : (send (w i)).count ≤ C*(P i).volume := q i hi
  have g := keep_fit (p i hi body env time S child _ _ (hr.pile 0 (send (w i))))
  refine g.mono ?_ (by simp only [Nat.add_mul]; omega) (by simp only [Nat.add_mul]; omega)
  generalize (W (P i).k+1)^9 = m
  ring_nf; omega

theorem StrokePipe.map {J : Type} (h : StrokePipe P x y f) (j : J → I) :
    StrokePipe (P ∘ j) (x ∘ j) (y ∘ j) (f ∘ j) := by
  obtain ⟨cmd,B,h⟩ := h; refine ⟨cmd,B,?_⟩
  filter_upwards [h] with k a i hi
  exact a _ hi

theorem StrokePipe.after (h : StrokePipe P x y f) (u : StrokePipe P y w (fun _ => [])) :
    StrokePipe P x w f := by
  simpa only [List.append_nil] using h.join u

#print axioms StrokePipe.keepRight
#print axioms StrokePipe.join
#print axioms Pipe.stroke
#print axioms StrokePipe.localRun
end
end AdaptiveTape.SharedExecution.AstraPredict.Route
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

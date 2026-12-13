/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexLocal
import AdaptiveWalshStrokePipe

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical Filter AdaptiveWalshVisitSpace AstraPredict Route
open private keep keep_fit from AdaptiveWalshAstraPredictDispatch
noncomputable section
set_option maxHeartbeats 420000

def Runs (d : Budget) (p : Parent) (cmd : Cmd) (K : ℕ) (a b : Tree) (qs : List Job) :=
  ∀ (body : Cmd) (env : Env) (time : Projected → ℕ) (S : ℕ), Permit body env time S qs →
    ∀ r base, DeckCap base r → BoundedFits (body :: env) cmd
      (pile 0 a r) (pile 0 b r)
      (K*(qs.length+1+(W p.k+1)^9)*d.scan p + (qs.map (time ∘ reached)).sum)
      (base+(S+K*d.store p)) (S+K*d.store p)

variable {I X Y Z : Type} [Codec X] [Codec Y] [Codec Z]
variable {P : I → Parent} {x : I → X} {y : I → Y} {w : I → Z} {f g : I → List Job}

def Pipe (d : Budget) (P : I → Parent) (x : I → X) (y : I → Y) (f : I → List Job) :=
  ∃ cmd : Cmd, ∃ B : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ i, Good (P i) k → d.Runs (P i) cmd B (send (x i)) (send (y i)) (f i)

theorem scan_le (d : Budget) (p : Parent) : p.volume ≤ d.scan p :=
  Nat.le_mul_of_pos_right _ (d.factor_pos _)

theorem store_le (d : Budget) (p : Parent) : p.volume ≤ d.store p :=
  Nat.le_mul_of_pos_right _ (d.hs _)

theorem stroke (d : Budget) (h : StrokePipe P x y f) : d.Pipe P x y f := by
  obtain ⟨cmd,B,h⟩ := h
  refine ⟨cmd,B,?_⟩
  filter_upwards [h] with k run i hi body env time S child r base hr
  have hs := Nat.add_le_add_left (Nat.mul_le_mul_left B (d.store_le (P i))) S
  exact (run i hi body env time S child r base hr).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (d.scan_le _)) _) (Nat.add_le_add_left hs base) hs

variable {d : Budget}
theorem Pipe.join (h : d.Pipe P x y f) (u : d.Pipe P y w g) :
    d.Pipe P x w (fun i => f i ++ g i) := by
  obtain ⟨c,B,h⟩ := h; obtain ⟨e,C,u⟩ := u
  refine ⟨c.join e,B+C+2,?_⟩
  filter_upwards [h,u] with k p q i hi body env time S child r base hr
  have hv := (volume_pos (P i)).trans (d.store_le _)
  have ht := (volume_pos (P i)).trans (d.scan_le _)
  let cap := S+(B+C+2)*d.store (P i)
  have a := p i hi body env time S (fun j hj => child j (List.mem_append_left _ hj)) r base hr
  have b := q i hi body env time S (fun j hj => child j (List.mem_append_right _ hj)) r base hr
  have h : S+B*d.store (P i)+1 ≤ cap := by unfold cap; simp only [Nat.add_mul]; omega
  have l : S+C*d.store (P i) ≤ cap := by unfold cap; simp only [Nat.add_mul]; omega
  have t := (a.mono le_rfl (Nat.add_le_add_left (Nat.le_of_succ_le h) base) le_rfl).join
    (b.mono le_rfl (Nat.add_le_add_left l base) l) h
  refine t.mono ?_ le_rfl le_rfl
  simp only [List.length_append,List.map_append,List.sum_append]
  generalize (W (P i).k+1)^9 = m
  ring_nf; omega

#print axioms stroke
#print axioms Pipe.join
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictOpen

/-! Small open-run composition calculus for a *fixed finite* number of
large passes. A pass pays for its actual jobs and linear work only. The
child peak is never multiplied. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Route
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical VisitSplice Filter AdaptiveWalshVisitSpace
open private keep keep_fit from AdaptiveWalshAstraPredictDispatch
noncomputable section
set_option maxHeartbeats 1200000

structure Good (p : Parent) (k : ℕ) : Prop where
  eq : p.k = k
  width : p.s.w = componentBits p.k
  low : 2^(p.k/2) ≤ count (A p.k) p.s
  high : count (A p.k) p.s ≤ 2^(2*p.k)

def Permit (body : Cmd) (env : Env) (time : Projected → ℕ) (S : ℕ) (qs : List Job) :=
  ∀ j ∈ qs, Port.Permit body env time S (reached j)

def Runs (p : Parent) (cmd : Cmd) (K : ℕ) (a b : Tree) (qs : List Job) :=
  ∀ (body : Cmd) (env : Env) (time : Projected → ℕ) (S : ℕ), Permit body env time S qs →
    ∀ r base, DeckCap base r → BoundedFits (body :: env) cmd
      (pile 0 a r) (pile 0 b r)
      (K*(qs.length+1)*p.volume + (qs.map (time ∘ reached)).sum)
      (base+(S+K*p.volume)) (S+K*p.volume)

variable {p : Parent} {c d : Cmd} {B C : ℕ} {a b z : Tree} {qs rs : List Job}

theorem Runs.join (u : Runs p c B a b qs) (v : Runs p d C b z rs) :
    Runs p (c.join d) (B+C+2) a z (qs++rs) := by
  intro body env time S child r base hr
  have hv := volume_pos p
  let cap := S+(B+C+2)*p.volume
  have a := u body env time S (fun j hj => child j (List.mem_append_left _ hj)) r base hr
  have b := v body env time S (fun j hj => child j (List.mem_append_right _ hj)) r base hr
  have h : S+B*p.volume+1 ≤ cap := by unfold cap; simp only [Nat.add_mul]; omega
  have g : S+C*p.volume ≤ cap := by unfold cap; simp only [Nat.add_mul]; omega
  have f := (a.mono le_rfl (Nat.add_le_add_left (Nat.le_of_succ_le h) base) le_rfl).join
    (b.mono le_rfl (Nat.add_le_add_left g base) g) h
  refine f.mono ?_ le_rfl le_rfl
  simp only [List.length_append,List.map_append,List.sum_append]
  ring_nf; omega

private def framed := keep

theorem Runs.keep (u : Runs p c B a b qs) (h : z.count ≤ C*p.volume) :
    Runs p (framed c) (B+C+7) (.fork a z) (.fork b z) qs := by
  intro body env time S child r base hr
  have hv := volume_pos p
  have g := keep_fit (u body env time S child _ _ (hr.pile 0 z))
  exact g.mono (by ring_nf; omega) (by simp only [Nat.add_mul]; omega) (by simp only [Nat.add_mul]; omega)

variable {I X Y Z : Type} [Codec X] [Codec Y] [Codec Z]
variable {P : I → Parent} {x : I → X} {y : I → Y} {w : I → Z} {f g : I → List Job}

def Light (P : I → Parent) (x : I → X) := ∃ B : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ i, Good (P i) k → size (x i) ≤ B*(P i).volume

def Pipe (P : I → Parent) (x : I → X) (y : I → Y) (f : I → List Job) :=
  ∃ cmd : Cmd, ∃ B : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ i, Good (P i) k → Runs (P i) cmd B (send (x i)) (send (y i)) (f i)

theorem Light.pair (hx : Light P x) (hy : Light P y) : Light P (fun i => (x i,y i)) := by
  obtain ⟨A,h⟩ := hx; obtain ⟨B,g⟩ := hy
  refine ⟨A+B+1,?_⟩
  filter_upwards [h,g] with k a b i hi
  have := volume_pos (P i)
  have u := a i hi; have v := b i hi
  simp only [size_prod,Nat.add_mul,Nat.one_mul]; omega

theorem Light.map {J : Type} (h : Light P x) (j : J → I) : Light (P ∘ j) (x ∘ j) := by
  obtain ⟨B,h⟩ := h; refine ⟨B,?_⟩
  filter_upwards [h] with k a i hi
  exact a _ hi

theorem Pipe.join (h : Pipe P x y f) (u : Pipe P y w g) : Pipe P x w (fun i => f i ++ g i) := by
  obtain ⟨a,A,h⟩ := h; obtain ⟨b,B,u⟩ := u
  refine ⟨a.join b,A+B+2,?_⟩
  filter_upwards [h,u] with k p q i hi
  exact (p i hi).join (q i hi)

theorem Pipe.keep (h : Pipe P x y f) (u : Light P w) :
    Pipe P (fun i => (x i,w i)) (fun i => (y i,w i)) f := by
  obtain ⟨a,A,h⟩ := h; obtain ⟨B,u⟩ := u
  refine ⟨framed a,A+B+7,?_⟩
  filter_upwards [h,u] with k p q i hi
  exact (p i hi).keep (q i hi)

theorem Pipe.map {J : Type} (h : Pipe P x y f) (j : J → I) : Pipe (P ∘ j) (x ∘ j) (y ∘ j) (f ∘ j) := by
  obtain ⟨cmd,B,h⟩ := h; refine ⟨cmd,B,?_⟩
  filter_upwards [h] with k a i hi
  exact a _ hi

theorem Pipe.task (h : BoundedTask (fun i => (P i).volume) (fun i => (P i).volume)
    (fun i => send (x i)) (fun i => send (y i))) : Pipe P x y (fun _ => []) := by
  obtain ⟨cmd,B,h⟩ := h
  refine ⟨cmd,2*B,Eventually.of_forall ?_⟩
  intro k i _ body env time S _ r base hr
  have a : B*((P i).volume+1) ≤ 2*B*(P i).volume := by
    have hv := volume_pos (P i)
    have := Nat.mul_le_mul_left B (show (P i).volume+1 ≤ 2*(P i).volume by omega)
    ring_nf at this ⊢; exact this
  exact (h i _ _ base hr).mono (by simpa using a) (Nat.add_le_add_left (a.trans (Nat.le_add_left ..)) _) (a.trans (Nat.le_add_left ..))

theorem Pipe.easy (h : Light P x) {φ : X → Y} (e : Easy φ) : Pipe P x (fun i => φ (x i)) (fun _ => []) := by
  obtain ⟨A,h⟩ := h
  obtain ⟨cmd,B,step⟩ := BoundedTask.of_time (e.on x)
  refine ⟨cmd,B*(2*A+1),?_⟩
  filter_upwards [h] with k a i hi body env time S _ r base hr
  have hv := volume_pos (P i)
  have hs := a i hi
  have v : B*(size (x i)+size (x i)+1) ≤ B*(2*A+1)*(P i).volume := by
    rw [Nat.mul_assoc B]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul,Nat.mul_assoc,one_mul]; omega
  have t := (Nat.mul_le_mul_left B (show size (x i)+1 ≤ size (x i)+size (x i)+1 by omega)).trans v
  exact (step i _ _ base hr).mono (by simpa using t)
    (Nat.add_le_add_left (v.trans (Nat.le_add_left ..)) _) (v.trans (Nat.le_add_left ..))

theorem Pipe.before (h : Pipe P x y f) (u : Pipe P w x (fun _ => [])) : Pipe P w y f := u.join h

theorem Pipe.after (h : Pipe P x y f) (u : Pipe P y w (fun _ => [])) : Pipe P x w f := by
  simpa only [List.append_nil] using h.join u

#print axioms Runs.join
#print axioms Runs.keep
#print axioms Pipe.easy
#print axioms Pipe.task
end
end AdaptiveTape.SharedExecution.AstraPredict.Route
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

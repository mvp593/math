/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexEdge
import AdaptiveWalshFlexReplay

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode Space
open WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 470000
set_option synthInstance.maxSize 1024

def ticketsOf (P : Parent) (l : List (Edge P.k)) := l.map (ticket P)

def edges {P : Parent} (x a : P.Bank) (l : List (Edge P.k)) := l.foldl (sendEdge x) a

def edgeTime (P : Parent) (l : List (Edge P.k)) (b : ℕ) := (l.length+1)*((b+1)*P.volume)

private theorem along {P : Parent} (l : List (Edge P.k)) (x a : P.Bank) :
    l.foldl (fun z : P.Bank × P.Bank => fun e => (z.1,sendEdge z.1 z.2 e)) (x,a) = (x,edges x a l) := by
  induction l generalizing a with
  | nil => rfl
  | cons e l ih => exact ih (sendEdge x a e)

private theorem pair_size {P : Parent} (x a : P.Bank) : size (bank x,bank a) ≤ 3*P.volume := by
  rw [size_prod]
  dsimp only
  have u : size (bank x) ≤ P.volume := P.words_le _
  have v : size (bank a) ≤ P.volume := P.words_le _
  have : 1 ≤ P.volume := Nat.succ_pos _
  omega

theorem edgeLoop : ∃ n : ℕ, ∀ {I : Type} (P : I → Parent) (l : (i : I) → List (Edge (P i).k))
    (b : I → ℕ) (_ : ∀ i, Route.Good (P i) (P i).k) (_ : ∀ i, n ≤ (P i).k)
    (_ : ∀ i, size (ticketsOf (P i) (l i)) ≤ (P i).volume)
    (_ : ∀ i, ∀ e ∈ l i, coeffWidth e.1 ≤ b i) (_ : ∀ i, b i ≤ (P i).k+1)
    (x a : (i : I) → (P i).Bank),
    BoundedTask (fun i => edgeTime (P i) (l i) (b i)) (fun i => (P i).volume)
      (fun i => send (ticketsOf (P i) (l i),bank (x i),bank (a i)))
      (fun i => bank (edges (x i) (a i) (l i))) := by
  obtain ⟨n,run⟩ := edgeTask
  refine ⟨n,?_⟩
  intro I P l b good big cap short small x a
  let J := (i : I) × {e // e ∈ l i} × (P i).Bank × (P i).Bank
  let V i := (P i).volume
  let T i := (b i+1)*V i
  let U i := 3*V i
  let box (i : I) (z : (P i).Bank × (P i).Bank) := send (bank z.1,bank z.2)
  let key (i : I) (e : Edge (P i).k) := send (ticket (P i) e)
  have flag (z : J) : size (ticket (P z.1) z.2.1.val) ≤ V z.1 :=
    (size_bel (List.mem_map_of_mem (f:=ticket (P z.1)) z.2.1.property)).le.trans (cap _)
  have val (z : J) := short z.1 _ z.2.1.property
  have step := run (fun z : J => P z.1) (fun z => z.2.1.val) (fun z => good z.1) (fun z => big z.1)
    flag (fun z => (val z).trans (small _)) (fun z => z.2.2.1) (fun z => z.2.2.2)
  have pair i z : (box i z).count ≤ U i := pair_size z.1 z.2
  have eq i : Task.forest (key i) (l i) = send (ticketsOf (P i) (l i)) := by
    rw [ticketsOf,← Task.forest_send,Task.forest_map]
  have vu i : V i ≤ U i := Nat.le_mul_of_pos_left _ (by decide)
  have bill i : (Task.forest (key i) (l i)).count ≤ U i := by rw [eq]; exact (cap i).trans (vu i)
  have full := replay (D:=fun i => (P i).Bank × (P i).Bank) l key box
    (fun _ z e => (z.1,sendEdge z.1 z.2 e)) (fun i => (x i,a i)) T U
    (step.mono (fun z => Nat.mul_le_mul_right _ (Nat.add_le_add_right (val z) 1)) (fun z => vu z.1)) bill pair
  simp only [eq,along,box] at full
  have vt i : V i ≤ T i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  apply (full.postEasy Easy.snd (fun i => Nat.le_add_left ..)).bound 3 3
  · intro i
    change (l i).length * T i + 3*V i + 1 ≤ 3*(((l i).length+1)*T i+1)
    rw [Nat.add_mul,one_mul]; have := vt i; omega
  · intro i; unfold U V; omega

#print axioms edgeLoop
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

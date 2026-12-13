/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexTransfer

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode Space PhysicalWalshGrid
open WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 470000
set_option synthInstance.maxSize 1024

abbrev Edge (k : ℕ) := HermiteFraction × Lane k × Lane k
abbrev LaneKey := (Tally × Tally) × Header.Wire
abbrev Ticket := HermiteFraction × LaneKey × LaneKey

def ticket (P : Parent) (e : Edge P.k) : Ticket :=
  (e.1,(laneSite P e.2.1).key,(laneSite P e.2.2).key)

def sendEdge {P : Parent} (x a : P.Bank) (e : Edge P.k) := accumulate e.1 e.2.1 e.2.2 x a

theorem edgeTask : ∃ n : ℕ, ∀ {I : Type} (P : I → Parent) (e : (i : I) → Edge (P i).k)
    (_ : ∀ i, Route.Good (P i) (P i).k) (_ : ∀ i, n ≤ (P i).k)
    (_ : ∀ i, size (ticket (P i) (e i)) ≤ (P i).volume)
    (_ : ∀ i, coeffWidth (e i).1 ≤ (P i).k + 1) (x a : (i : I) → (P i).Bank),
    BoundedTask (fun i => (coeffWidth (e i).1+1)*(P i).volume) (fun i => (P i).volume)
      (fun i => send (ticket (P i) (e i),bank (x i),bank (a i)))
      (fun i => send (bank (x i),bank (sendEdge (x i) (a i) (e i)))) := by
  obtain ⟨n,splitLane⟩ := Film.detach
  refine ⟨n,?_⟩
  intro I P e good big cap short x a
  let r i := (e i).2.1
  let s i := (e i).2.2
  let q i := (e i).1
  let V i := (P i).volume
  let T i := (coeffWidth (q i)+1)*V i
  have fit : ∀ i, V i ≤ T i := fun i => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  let input i := (ticket (P i) (e i),bank (x i),bank (a i))
  have bound i : size (input i) ≤ 3*(V i+1) := by
    have u : size (bank (x i)) ≤ V i := (P i).words_le _
    have v : size (bank (a i)) ≤ V i := (P i).words_le _
    have w : size (ticket (P i) (e i)) ≤ V i := cap i
    rw [show size (input i) = size (ticket (P i) (e i)) + size (bank (x i),bank (a i)) + 1 from size_prod _,
      size_prod (bank (x i),bank (a i))]
    dsimp only; omega
  have get {Y : Type} [Codec Y] {f : Ticket × Tree × Tree → Y} (hf : Easy f) :
      BoundedTask T V (send ∘ input) (fun i => send (f (input i))) :=
    (easyWithin V hf input 3 bound).mono fit (fun _ => le_rfl)
  have cut (l : (i : I) → Lane (P i).k) (z : (i : I) → (P i).Bank) :
      BoundedTask T V (fun i => send ((laneSite (P i) (l i)).key,bank (z i)))
        (fun i => send (parked (laneSite (P i) (l i)) (z i),live (laneSite (P i) (l i)) (z i))) :=
    (splitLane (fun i => laneSite (P i) (l i)) (fun i => (good i).width) (fun i => (good i).high)
      (fun i => (good i).low) big z).mono fit (fun _ => le_rfl)
  have src := (get (f:=fun z => (z.1.2.1,z.2.1)) (by fun_prop)).pipe (cut r x)
  have dst := (get (f:=fun z => (z.1.2.2,z.2.2)) (by fun_prop)).pipe (cut s a)
  have pair := (src.postEasy Easy.snd fit).fan (dst.postEasy Easy.snd fit) fit
  have work := ((get (f:=fun z => z.1.1) (by fun_prop)).fan pair fit).pipe (laneScan P r s q x a short)
  have put := ((dst.postEasy Easy.fst fit).fan work fit).pipe
    ((laneInstall P r s q x a).mono fit (fun _ => le_rfl))
  exact (get (f:=fun z => z.2.1) (by fun_prop)).fan put fit

#print axioms edgeTask
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

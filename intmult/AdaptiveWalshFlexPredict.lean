/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexExecute
import AdaptiveWalshFlexKeep

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical Filter AdaptiveWalshVisitSpace AstraPredict Tape Route
open private attach attach_easy out out_count out_send from AdaptiveWalshAstraPredictPredictor
noncomputable section
set_option maxHeartbeats 410000
variable {I X Y : Type} [Codec X] [Codec Y] {P : I → Parent} {x : I → X} {a : Budget}

theorem release {L : ℕ} (h : ∀ᶠ k : ℕ in atTop, ∀ i, Good (P i) k → size (x i) ≤ L*a.scratch (P i))
    {φ : X → Y} (e : Easy φ) : a.Pipe P x (fun i => φ (x i)) (fun _ => []) := by
  obtain ⟨cmd,B,step⟩ := BoundedTask.of_time (e.on x)
  refine ⟨cmd,B*(2*L+1),?_⟩
  filter_upwards [h] with k m i hi body env time S _ r base hr
  have hv := (volume_pos (P i)).trans (a.scratch_le _)
  have hs := m i hi
  let C := B*(2*L+1)
  have v : B*(size (x i)+size (x i)+1) ≤ C*a.scratch (P i) := by
    unfold C
    rw [Nat.mul_assoc B]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul,Nat.mul_assoc,one_mul]; omega
  have t := (Nat.mul_le_mul_left B (show size (x i)+1 ≤ size (x i)+size (x i)+1 by omega)).trans v
  have room := (v.trans (Nat.mul_le_mul_left C (min_le_right ..))).trans (Nat.le_add_left _ S)
  refine (step i _ _ base hr).mono ?_ (Nat.add_le_add_left room _) room
  exact t.trans ((Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.add_pos_left (Nat.succ_pos _) _))
    (min_le_left ..)).trans (Nat.le_add_right ..))

theorem predict (a : Budget) (P : I → Parent) (op : Cmd) (L : ℕ) (d : (i : I) → Driver (P i))
    (src : CoreSource) (u v : (i : I) → (P i).Bank)
    (ok : ∀ᶠ k : ℕ in atTop, ∀ i, Good (P i) k → a.Markers op L (P i) (d i) src (empty (P i) (u i)))
    (e : ∀ i, image (P i) (d i) src (u i) = v i) :
    a.Pipe P (fun i => request (P i) (u i)) (fun i => (P i).words (v i))
      (fun i => jobs (P i) (d i) src (u i)) := by
  let ends i := result (P i) (d i) src (empty (P i) (u i))
  have payload : a.Pipe P (fun i => (Mint.wire (P i),(P i).words (u i),Tree.atom false))
      (fun i => out (P i) (ends i)) (fun i => jobs (P i) (d i) src (u i)) := by
    obtain ⟨cmd,B,h⟩ := a.execute op L
    refine ⟨cmd,B,?_⟩
    filter_upwards [ok,h] with k inst run i g
    rw [out_send]
    exact run (P i) g (d i) src _ (inst i g)
  have h : ∀ᶠ k : ℕ in atTop, ∀ i, Good (P i) k → size (out (P i) (ends i)) ≤ L*a.scratch (P i) := by
    filter_upwards [ok] with k inst i g
    rw [out_count]
    exact (SplitCost.Locals.ends (inst i g)).2
  have put : Easy (fun q : Input => (q.1,q.2,Tree.atom false)) :=
    Easy.fst.pair (Easy.snd.pair (Easy.const (Tree.atom false)))
  have z := (payload.before (a.easy (request_light P u) put)).after
    (release (x := fun i => out (P i) (ends i)) h Easy.fst)
  have f (i : I) : (out (P i) (ends i)).1 = (P i).words (v i) := congrArg (P i).words (e i)
  simp only [f] at z
  exact z

#print axioms predict
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

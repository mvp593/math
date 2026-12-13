/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeStation

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Station
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space
noncomputable section
set_option maxHeartbeats 620000

private theorem member {D : Type} [Codec D] (l : List D) (d : D) (h : d ∈ l) : size d ≤ size l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [size_cons]
    rcases List.mem_cons.mp h with rfl|hl
    · omega
    · have := ih hl; omega

abbrev ticks (k : ℕ) := jobTime k (precision k)
def totalTime (k : ℕ) := (ticks k+1)*(walshRepairChecks k+1)
def input (s : Station) := (s.stub.input,s.shared)

theorem measured (s : Station) : jobSpace s.k ≤ totalTime s.k :=
  (headroom _).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega)))

variable {I : Type} (r : Bool) (s : I → Station)

theorem resident (hs : ∀ i, size (items r (s i)) ≤ (s i).k) :
    BoundedTask (fun i => totalTime (s i).k) (fun i => jobSpace (s i).k)
      (fun i => send (items r (s i),(s i).shared)) (fun i => send (output r (s i))) := by
  let ds i := items r (s i)
  let x i := (s i).shared
  let J := {q : I × Ticket.Slice // q.2 ∈ ds q.1}
  let arg (q : J) := (q.val.2,x q.val.1)
  have cap (i : I) : size (ds i)+size (x i)+size (Push.output ds x compute i)+2 ≤ jobSpace (s i).k := by
    change size (items r (s i))+size (s i).shared+size (Push.output (items r) shared compute (s i))+2 ≤ _
    rw [compute_eq]
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (hs i) _) _) _) (storage _ _)
  have h (q : J) := meter r (s q.val.1) q.val.2 q.property
  have t := Channel.both (fun q : J => build (arg q)) (fun q => precision (s q.val.1).k) (fun q => (h q).1)
  have one : BoundedTask (fun q : J => ticks (s q.val.1).k) (fun q => jobSpace (s q.val.1).k)
      (fun q => send (arg q)) (fun q => send (compute (arg q))) := by
    refine (((BoundedTask.of_time build_easy).on arg).compose t).bound 3 3 ?_ ?_
    all_goals
      intro q
      have hd := member _ _ q.property
      have hi := cap q.val.1
      have hv := headroom (s q.val.1).k
      have ha : size (arg q) ≤ jobSpace (s q.val.1).k := by
        change size q.val.2 + size (x q.val.1) + 1 ≤ _; omega
      obtain ⟨hb,hc⟩ := (h q).2
      change size (build (arg q)) ≤ _ at hb
      change Channel.price (build (arg q)) (precision (s q.val.1).k) ≤ _ at hc
    · change size (arg q)+Channel.price (build (arg q)) (precision (s q.val.1).k)+1 ≤ _
      unfold ticks; omega
    · change max (size (arg q)+size (arg q)) (size (build (arg q)))+1 ≤ _; omega
  refine (Push.scan ds x compute (fun i => ticks (s i).k) (fun i => jobSpace (s i).k)
    (fun i => headroom _) cap one).conform ?_ (fun _ => rfl) (fun _ => rfl) ?_
  · intro i; simp only [ds,items,Stub.slices,List.length_ofFn,totalTime]
  · intro i; exact congrArg send (compute_eq r (s i))

theorem service (r : Bool) : ∃ n, ∀ {I : Type} (s : I → Station), (∀ i, n ≤ (s i).k) →
    BoundedTask (fun i => totalTime (s i).k) (fun i => jobSpace (s i).k)
      (fun i => send (input (s i))) (fun i => send (output r (s i))) := by
  obtain ⟨n,small,run⟩ := Stub.service r
  refine ⟨n,?_⟩
  intro I s hs
  have gen := (run (fun i => (s i).stub) hs).left (fun i => send (s i).shared)
  have scan := resident r s (fun i => (Nat.le_add_left ..).trans (small _ (hs i)))
  refine (gen.compose scan).bound 3 3 ?_ ?_ <;> intro i
  all_goals
    have hv := measured (s i)
    have ha := storage (s i) r
  · change (s i).k+totalTime (s i).k+1 ≤ _; omega
  · change max ((s i).k+size (s i).shared) (jobSpace (s i).k)+1 ≤ _; omega

#print axioms service
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Station
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

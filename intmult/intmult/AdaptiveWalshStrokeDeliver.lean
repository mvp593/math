/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeCopies
import AdaptiveWalshStrokeSignCost

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Station.Batch
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space FixedPoint PhysicalWalshNode
open VisitSplice WalshGeneratedPhysical Filter
noncomputable section
set_option maxHeartbeats 650000

abbrev ColIn := Tally × Tally × Tally × (Tally × Tally) × (Tally × Tally) × Marks
abbrev Prep := (Tally × Tally) × List Word × ColIn × ColIn

def source (b : Batch) := post b.u b.v
def args (b : Batch) := prepared b.u b.v

theorem allowance_le (p : Parent) : p.volume ≤ allowance p := Nat.le_mul_of_pos_left _ (by positivity)
theorem route_le (p : Parent) : routePrice p ≤ allowance p :=
  Nat.mul_le_mul_right _ ((Nat.succ_le_succ (small_axes p.k).1).trans (Nat.le_self_pow (by decide : 9 ≠ 0) _))

theorem signed {I : Type} {n : ℕ} (m : Minted n) (b : I → Batch) (ok : ∀ i, WireReady n (b i).p) :
    BoundedTask (fun i => (b i).p.volume) (fun i => (b i).p.volume)
      (fun i => send (b i).source) (fun i => send (b i).args) := by
  obtain ⟨z,t⟩ := post_setup m (fun i => (b i).p) ok (fun i => (b i).u) (fun i => (b i).v)
  obtain ⟨L,h⟩ := active_price_linear z.a z.d z.b
  refine t.bound (L+1) (L+1) ?_ ?_ <;> intro i
  all_goals
    have ht : z.budget (b i).p ≤ L*(b i).p.volume := h _ (ok i).hi
    rw [Nat.succ_mul,Nat.mul_succ]; omega

theorem load_task : ∃ N, ∀ {I : Type} (b : I → Batch), (∀ i, N ≤ (b i).p.k) →
    (∀ i, 2^((b i).p.k/2) ≤ extent (b i).p) →
    BoundedTask (fun i => allowance (b i).p) (fun i => (b i).p.volume)
      (fun i => send (b i).args) (fun i => send (b i).load) := by
  obtain ⟨n,run⟩ := duplicate
  obtain ⟨m,h⟩ := small_base
  refine ⟨max n m,?_⟩
  intro I b large low
  let P i := (b i).p
  have split : Easy (fun q : Prep => (((q.1.2,([] : Word)),q.1.1,q.2.2.1.2.2.1),q)) := by fun_prop
  have a := (BoundedTask.of_time split).on (fun i => (b i).args)
  have c := (run b (fun i => (max_le_iff.mp (large i)).1) low).left (fun i => send (b i).args)
  have d := (requests_task P (fun i => nodeSigns (P i)) (fun i => (b i).u) (fun i => (b i).v)).right
    (fun i => send (copies (P i)))
  have e := (BoundedTask.of_time weld_easy).on (fun i => (copies (P i),(b i).packets))
  refine ((((a.compose c).compose d).compose e).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => congrArg send (weld_eq (b i)))).bound 160 160 ?_ ?_ <;> intro i
  all_goals
    have ha : size (b i).args ≤ 72*(P i).volume := batch_input_size _ _ _
    have hc : size (copies (P i)) ≤ 3*(P i).volume := (copies_size _ (h (b i) (max_le_iff.mp (large i)).2)).2
    have hd : size (b i).packets ≤ 19*(P i).volume := packet_size _
    have he : size (copies (P i),(b i).packets) = size (copies (P i))+size (b i).packets+1 := size_prod _
    have hv := allowance_le (P i)
    have ht := route_le (P i)
  · change size (b i).args+(P i).volume+(size (copies (P i))+routePrice (P i))+
      size (copies (P i),(b i).packets)+1 ≤ 160*(allowance (P i)+1)
    omega
  · change max (max (max (size (b i).args+size (b i).args) ((P i).volume+size (b i).args))
      ((P i).volume+size (copies (P i)))) (size (copies (P i),(b i).packets)+size (copies (P i),(b i).packets))+1 ≤
      160*((P i).volume+1)
    omega

#print axioms signed
#print axioms load_task
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Station.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

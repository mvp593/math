/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeInverse

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Station.Batch
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space FixedPoint PhysicalWalshNode
open VisitSplice WalshGeneratedPhysical Filter
noncomputable section
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 1024

theorem pairSolve : ∃ N, ∀ {I : Type} {cut : ℕ} (m : Minted cut) (b : I → Batch),
    (∀ i, WireReady cut (b i).p) → (∀ i, N ≤ (b i).p.k) →
    BoundedTask (fun i => allowance (b i).p) (fun i => (b i).p.volume)
      (fun i => send (b i).source) (fun i => send (prepareInverse (b i).u (b i).v)) := by
  obtain ⟨n,l⟩ := direction false
  obtain ⟨j,r⟩ := direction true
  refine ⟨max n j,?_⟩
  intro I cut m b ok large
  let P i := (b i).p
  have dup : Easy (fun q : Post => (((q.2,q.2,q),(q.2,q.2,q)),q.2)) := by fun_prop
  have a := (BoundedTask.of_time dup).on (fun i => (b i).source)
  have c := (l m b ok (fun i => (max_le_iff.mp (large i)).1)).left (fun i => send (b i).fromWire)
  have d := (r m b ok (fun i => (max_le_iff.mp (large i)).2)).right (fun i => send (single (reply false (b i))))
  refine (a.compose ((c.compose d).left (fun i => send (wire (P i))))).bound 20 20 ?_ ?_ <;> intro i
  all_goals
    have hw : size (wire (P i)) ≤ (P i).volume := (m.sizes _ (ok i)).1
    have ht := allowance_le (P i)
    have hp := (vol_dims (P i)).2.1
    have hs : size (b i).source ≤ 5*(P i).volume := by
      have hu : size ((P i).words (b i).u) ≤ (P i).volume := (P i).words_le _
      have hv : size ((P i).words (b i).v) ≤ (P i).volume := (P i).words_le _
      change size ((P i).words (b i).u)+size ((P i).words (b i).v)+1+size (wire (P i))+1 ≤ _
      omega
    have hf : size (b i).fromWire ≤ 9*(P i).volume := by
      change size (wire (P i))+(size (wire (P i))+size (b i).source+1)+1 ≤ _; omega
    have ha : size (single (reply false (b i))) ≤ 3*(P i).volume := single_size m P ok (fun t => reply false (b t)) i
  · change size (b i).source+(allowance (P i)+(size (single (reply false (b i)))+allowance (P i)))+1 ≤ 20*(allowance (P i)+1)
    omega
  · change max (size (b i).source+size (b i).source)
      (max ((P i).volume+size (b i).fromWire) ((P i).volume+size (single (reply false (b i))))+size (wire (P i)))+1 ≤ 20*((P i).volume+1)
    omega

theorem uniform : ∃ N, ∀ {I : Type} (P : I → Parent) (u v : ∀ i, (P i).Bank),
    (∀ i, WireReady N (P i)) → BoundedTask (fun i => allowance (P i)) (fun i => (P i).volume)
      (fun i => send (post (u i) (v i))) (fun i => send (prepareInverse (u i) (v i))) := by
  obtain ⟨n,h⟩ := pairSolve
  obtain ⟨j,m⟩ := minted_exists
  obtain ⟨l,short⟩ := eventually_atTop.mp eventually_short
  refine ⟨max (max n j) l,?_⟩
  intro I P u v ok
  have big i := (ok i).large
  have sh i := short (P i).k (by have := big i; omega)
  let b (i : I) : Batch := ⟨P i,u i,v i,(ok i).width,(sh i).1,(sh i).2⟩
  exact h m b (fun i => ⟨by change j ≤ (P i).k; have := big i; omega,(ok i).width,(ok i).lo,(ok i).hi⟩)
    (fun i => by change n ≤ (P i).k; have := big i; omega)

#print axioms uniform
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Station.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

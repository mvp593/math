/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeMeter

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Station.Batch
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space FixedPoint PhysicalWalshNode
open VisitSplice WalshGeneratedPhysical
noncomputable section
set_option maxHeartbeats 620000

abbrev allowance (p : Parent) := (walshBatchWidth p.k + 1)^9*p.volume

theorem across (r : Bool) : ∃ n, ∀ {I : Type} (b : I → Batch), (∀ i, n ≤ (b i).p.k) →
    BoundedTask (fun i => allowance (b i).p) (fun i => (b i).p.volume)
      (fun i => send (b i).load) (fun i => send ((b i).result r)) := by
  obtain ⟨n,run⟩ := service r
  obtain ⟨m,small⟩ := poly_fits Stub.k Stub.gauge
  refine ⟨max n m,?_⟩
  intro I b large
  let l i := (b i).stops
  let J := (i : I) × Fin (l i).length
  let s (q : J) := (l q.1)[q.2.val]
  have he (q : J) : (s q).k = (b q.1).p.k := (b q.1).get (List.getElem_mem _)
  have task := boundedRowMapEncoded l input (output r) (fun s => totalTime s.k) (fun s => jobSpace s.k)
    (fun i => jobSpace (b i).p.k) (run s (fun q => (max_le_iff.mp (large q.1)).1.trans_eq (he q).symm))
    (by intro i a ha; rw [(b i).get ha])
  have done (i : I) : (l i).map (output r) = (b i).result r := (b i).read r
  refine (task.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => congrArg send (done i))).bound
    3400000 9000 ?_ ?_
  all_goals
    intro i
    have hs := (b i).size_load (fun a ha => small a.stub (by
      change m ≤ a.k
      rw [(b i).get ha]; exact (max_le_iff.mp (large i)).2))
    have ho : size ((b i).result r) ≤ 3*(b i).p.volume := columns_size _
    have hp := (vol_dims (b i).p).1
    have hv := (vol_dims (b i).p).2.1
  · have ht := cost (b i).p
    have hsum : (∑ j ∈ Finset.range (l i).length,
        ((l i)[j]?.map (fun a => totalTime a.k)).getD 0) ≤ sites (b i).p * totalTime (b i).p.k := by
      refine le_trans (b := ∑ _ ∈ Finset.range (l i).length, totalTime (b i).p.k) ?_ ?_
      · refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        simp only [List.getElem?_eq_getElem hj',Option.map_some,Option.getD_some]
        rw [(b i).get (List.getElem_mem hj')]
      · simp [l,stops]
    have hle : (b i).p.volume ≤ allowance (b i).p := Nat.le_mul_of_pos_left _ (by positivity)
    change size (b i).load + size ((l i).map (output r)) + _ + 1 ≤ _
    change _ ≤ 3317760 * allowance (b i).p at ht
    rw [done]; omega
  · have hr := (Nat.le_mul_of_pos_left (jobSpace (b i).p.k) hp).trans (room (b i).p)
    change size (b i).load + size ((l i).map (output r)) + jobSpace (b i).p.k + 1 ≤ _
    rw [done]; omega

#print axioms across
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Station.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

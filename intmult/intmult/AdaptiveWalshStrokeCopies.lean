/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeWeld

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Station.Batch
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space FixedPoint PhysicalWalshNode
open VisitSplice WalshGeneratedPhysical Filter
open private PackedRepairHeader from AdaptiveWalshTapeRepairSolve
noncomputable section
set_option maxHeartbeats 520000

def rest (p : Parent) := (tally (sites p),tally (walshShiftCount p.k))
def seed (p : Parent) := ((tally p.k,([] : Word)),rest p)
def half (p : Parent) := ((generatedWalshRepairHeader (p.k,[]),tally (walshRepairChecks p.k)),rest p)
def pairBase (p : Parent) := (tally (sites p),base p)

theorem sizes (p : Parent) (h : size (base p) ≤ p.k) : size (rest p) ≤ 7*p.volume ∧
    size (seed p) ≤ 14*p.volume ∧ size (half p) ≤ 7*p.volume ∧ size (pairBase p) ≤ 7*p.volume := by
  obtain ⟨_,hv,hm,hr,_⟩ := vol_dims p
  have hk := (seed_size p).2.2.2.2.1
  have hh : size (half p) = size (pairBase p) := by
    simp only [half,pairBase,base,rest,size_prod]; omega
  have hb : size (pairBase p) = size (tally (sites p)) + size (base p) + 1 := size_prod _
  have ht : size (tally (sites p)) = 2*sites p+1 := by rw [size_tally,tally_length]
  have hr' : size (rest p) ≤ 7*p.volume := by simp only [rest,size_prod,size_tally,tally_length]; omega
  have hs : size (seed p) ≤ 14*p.volume := by simp only [seed,rest,size_prod,size_tally,tally_length,size_word,List.length_nil]; omega
  omega

theorem duplicate : ∃ n, ∀ {I : Type} (b : I → Batch), (∀ i, n ≤ (b i).p.k) →
    (∀ i, 2^((b i).p.k/2) ≤ extent (b i).p) →
    BoundedTask (fun i => (b i).p.volume) (fun i => (b i).p.volume)
      (fun i => send (seed (b i).p)) (fun i => send (copies (b i).p)) := by
  obtain ⟨C,d,run⟩ := generatedWalshRepairHeader_setup
  obtain ⟨n,hn⟩ := small_base
  obtain ⟨m,hm⟩ := eventually_atTop.mp (eventually_poly_compactBound_le_pow_half C d)
  refine ⟨max n m,?_⟩
  intro I b large low
  let P i := (b i).p
  have reorder : Easy (fun q : (PackedRepairHeader × Tally) × Tally × Tally => (q.2.1,q.1,q.2.2)) := by fun_prop
  have init := (run.on (fun i => ((P i).k,([] : Word)))).left (fun i => send (rest (P i)))
  have mid := (BoundedTask.of_time reorder).on (fun i => half (P i))
  have gen := (BoundedTask.of_time generate).on (fun i => pairBase (P i))
  refine (((init.compose mid).compose gen).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_).bound 30 30 ?_ ?_
  · intro i; simp only [pairBase,copies,List.ofFn_const,tally_length,P]
  all_goals
    intro i
    obtain ⟨ha,hb⟩ := max_le_iff.mp (large i)
    have h := hn (b i) ha
    obtain ⟨he,_,hf,hg⟩ := sizes (P i) h
    have hp := (copies_size (P i) h).1
    have hw : walshWireScale (P i).k+1 ≤ compactBound (P i).k+1 := by
      have := walshBatchWidth_le (P i).k
      unfold compactBound walshWireScale; omega
    have ht : C*(walshWireScale (P i).k+1)^d ≤ (P i).volume :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw d)).trans ((hm _ hb).trans ((low i).trans
        ((Nat.le_mul_of_pos_right _ (show 0 < 384*(P i).k+24 by omega)).trans (Nat.le_succ _))))
    have hx : ((pairBase (P i)).1.length+1)*size (pairBase (P i)).2 ≤ 2*(P i).volume := by
      simpa only [pairBase,tally_length] using hp
    change _ ≤ 30*((P i).volume+1)
  · change C*(walshWireScale (P i).k+1)^d+1 + size (half (P i)) +
      ((pairBase (P i)).1.length+1)*size (pairBase (P i)).2+1 ≤ _
    omega
  · change max (max (C*(walshWireScale (P i).k+1)^d+1+size (rest (P i)))
      (size (half (P i))+size (half (P i)))) (size (pairBase (P i))+
        ((pairBase (P i)).1.length+1)*size (pairBase (P i)).2)+1 ≤ _
    omega

#print axioms duplicate
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Station.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

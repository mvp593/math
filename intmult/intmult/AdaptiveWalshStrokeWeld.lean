/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeAcross

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Station.Batch
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space FixedPoint PhysicalWalshNode
open VisitSplice WalshGeneratedPhysical
open private PackedRepairHeader from AdaptiveWalshTapeRepairSolve
open private repairScanPayload from AdaptiveWalshTapeRepairRows
open private zipFair_ofFn from AdaptiveWalshBlockReplaySolve
noncomputable section
set_option maxHeartbeats 580000

abbrev Base := (PackedRepairHeader × Tally) × Tally
def base (p : Parent) : Base := ((generatedWalshRepairHeader (p.k,[]),tally (walshRepairChecks p.k)),
  tally (walshShiftCount p.k))
def copies (p : Parent) := List.ofFn (fun _ : Fin (sites p) => base p)
def packets (b : Batch) := (requests (nodeSigns b.p) b.u b.v).map packet

def weld (q : Base × Packet) : Stub.Input × Shared :=
  (((q.1.1.1.1,q.1.1.1.2.1,q.2.1.2),q.1.2,q.1.1.2),
    tally (componentBits q.2.1.1.length),tally (9*q.2.1.1.length),q.2.2)

def weldAll (q : List Base × List Packet) := (zipFair default default q).map weld

private theorem multiple (m : ℕ) : Easy (fun u : Tally => tally (m*u.length)) := by
  induction m with
  | zero => simp only [Nat.zero_mul]; exact Easy.const _
  | succ m ih =>
    have z (u : Tally) : tally ((m+1)*u.length) = tally (m*u.length) ++ u := by
      rw [Nat.succ_mul,tally,List.replicate_add]; exact congrArg (List.replicate _ () ++ ·) (recover_tally u)
    simp only [z]; fun_prop

theorem weld_easy : Easy weldAll := by
  have h : Easy (fun u : Tally => tally (componentBits u.length)) := by
    have he (u : Tally) : tally (componentBits u.length) = tally (96*u.length) ++ tally 4 := by
      rw [componentBits,tally,List.replicate_add]; rfl
    simp only [he]; exact ((multiple 96).pair (Easy.const _)).compose Easy.append
  have a : Easy (fun q : Base × Packet => q.2.1.1) := by fun_prop
  have w : Easy weld := by
    unfold weld
    exact (show Easy (fun q : Base × Packet => ((q.1.1.1.1,q.1.1.1.2.1,q.2.1.2),q.1.2,q.1.1.2)) by fun_prop).pair
      ((a.compose h).pair ((a.compose (multiple 9)).pair Easy.snd.sndCompose))
  exact (easy_zip default default).compose w.mapping

theorem weld_eq (b : Batch) : weldAll (copies b.p,b.packets) = b.load := by
  simp only [weldAll,copies,packets,requests,List.map_ofFn,zipFair_ofFn,load,stops,Function.comp_def,
    weld,packet,request,tally_length]
  rfl

theorem base_size (p : Parent) (s : Stub) (e : s.k = p.k) : size (base p) ≤ size s.input := by
  simp only [base,Stub.input,Stub.src,generatedWalshRepairHeader,repairScanPayload,size_prod,size_word,
    List.length_nil,List.length_ofFn,e]
  omega

theorem small_base : ∃ n, ∀ b : Batch, n ≤ b.p.k → size (base b.p) ≤ b.p.k := by
  obtain ⟨n,h⟩ := poly_fits Stub.k Stub.gauge
  refine ⟨n,fun b hb => ?_⟩
  let j : Fin (sites b.p) := ⟨0,(vol_dims b.p).1⟩
  exact (base_size b.p (b.atSite j).stub rfl).trans (h _ hb)

theorem copies_size (p : Parent) (h : size (base p) ≤ p.k) :
    (sites p+1)*size (base p) ≤ 2*p.volume ∧ size (copies p) ≤ 3*p.volume := by
  have hk := (sites_limits p).2
  have hm := (vol_dims p).2.2.1
  have hv := (vol_dims p).2.1
  have he := Nat.mul_le_mul_left (sites p) h
  have hn := Nat.le_mul_of_pos_left p.k (vol_dims p).1
  rw [Nat.succ_mul,copies,size_ofFn_bank]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]; omega

theorem packet_size (b : Batch) : size b.packets ≤ 19*b.p.volume := by
  have h := pack_size (nodeSigns b.p) b.u b.v
  have e := feed_size (nodeSigns b.p) b.u b.v
  unfold packets; omega

#print axioms weld_eq
#print axioms weld_easy
#print axioms small_base
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Station.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

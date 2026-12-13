/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartUniform
import AdaptiveNativePassChain

/-! Positive query interface for the production `Stock.Acts`. The query
number on tape is `k.val + 1`; the first selected pair has offset `a`.
The order-zero coefficient needs no recursive dispatch and does not occur
in `Ticket`. -/
namespace AdaptiveTape.NativeAstraChart
open OAI.Computability.IntegerMultiplication Code Bits Strip.Dims
open NativeLabelWire NativeStrideGather NativeLiveFrame NativeMergeDims InterchangeFrameExec
open InterchangeStepLedger Layout NativeLiveFrame.Radices
noncomputable section
set_option maxHeartbeats 780000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} {D : Radices cutoff parameter}

/-- Returning from a typed reindexing changes no wire bytes. -/
theorem serialize_reindex {N M : ℕ} (h : N = M) (x : Fin M → Word) :
    serialize (fun i => x (Fin.cast h i)) = serialize x := by subst M; rfl

structure Ticket (j : StrideStage cutoff parameter) where
  k : Fin (m j)
  x : Fin (bits (strideLabels j)).length → Word
  hw : ∀ i, (x i).length ≤ wordCap (m j)

namespace Ticket
section
variable {j : StrideStage cutoff parameter} (t : Ticket j)

def selection : Selection j :=
  ⟨main j t.k,main j t.k,fun i => t.x (Fin.cast (length j).symm i),fun _ => t.hw _⟩

def response := serialize (t.x ∘ Q j t.k)

theorem selection_in : serialize t.selection.x = serialize t.x :=
  serialize_reindex (length j).symm t.x

theorem selection_out :
    serialize (t.selection.x ∘ extendPerm (query j t.k).perm (src j).w) = t.response := by
  unfold response
  rw [← serialize_reindex (length j).symm (t.x ∘ Q j t.k)]
  apply congrArg serialize
  funext i
  let h := finCongr (length j)
  let p : Equiv.Perm (Fin (live j * (src j).w)) := extendPerm (query j t.k).perm (src j).w
  change t.x (h.symm (p i)) = t.x (h.symm (p (h (h.symm i))))
  exact congrArg (fun z => t.x (h.symm (p z))) (h.apply_symm_apply i).symm
end

/-- Actual unary wire selector is positive, so zero cannot collide with
an exchange. Slot `0` in the *main list* has encoded query number `1`. -/
abbrev Request := Radices.Meta × Tally × TapeBuffer

def select (z : Request) : Visit.Wire :=
  let k := (cutLists (tally 1,z.2.1)).2
  let offset := z.1.1.1.2.2 ++ k
  ((z.1,offset,offset),z.2.2)

theorem select_easy : Easy select := by
  have h : Easy (fun z : Request => (cutLists (tally 1,z.2.1)).2) := by
    apply Easy.sndCompose; apply easy_cut; fun_prop
  have ho : Easy (fun z : Request => z.1.1.1.2.2 ++ (cutLists (tally 1,z.2.1)).2) := by fun_prop
  exact (Easy.fst.pair (ho.pair ho)).pair (Easy.snd.compose Easy.snd)

abbrev Family (D : Radices cutoff parameter) := (i : WidePacket cutoff) → Ticket (D.job i)
variable (T : Family D)

def pick (i : WidePacket cutoff) := (T i).selection

def entry (i : WidePacket cutoff) : Request :=
  (D.context i,tally ((T i).k.val+1),serialize (T i).selection.x)

private theorem select_aux {j : StrideStage cutoff parameter} (t : Ticket j) (ctx : Radices.Meta)
    (hh : ctx.1.1.2.2 = tally (a j)) :
    select (ctx,tally (t.k.val+1),serialize t.selection.x) =
      ((ctx,tally t.selection.l.val,tally t.selection.r.val),serialize t.selection.x) := by
  have h : (cutLists (tally 1,tally (t.k.val+1))).2 = tally t.k.val := by rw [tally_succ]; rfl
  unfold select; dsimp only
  rw [h,hh,mergeTally]; rfl

theorem select_entry (i : WidePacket cutoff) :
    select (entry T i) = Visit.wireAt (pick T) i :=
  select_aux (T i) (D.context i) rfl

private theorem entry_size : ∃ K, ∀ i, size (entry T i) ≤ K * Entry.scale parameter i 100000 := by
  obtain ⟨K,hK⟩ := D.metaStock.paid
  refine ⟨K+24,fun i => ?_⟩
  let v := Visit.visit (pick T) i
  have hn : (T i).k.val < v.p.n := by
    have hl : a (D.job i) + (T i).k.val < v.p.n := v.loc_le v.l
    omega
  have hn' := v.n_le.trans ((Nat.le_succ _).trans v.vol_paid)
  have hm : size (D.context i) ≤ K*v.E := hK _
  have he : 1 ≤ v.E := (Nat.succ_pos _).trans v.vol_paid
  have hb := v.buffer_paid
  change size (D.context i) + (size (tally ((T i).k.val + 1)) + size (serialize v.x) + 1) + 1 ≤
    (K+24)*v.E
  rw [size_tally,tally_length,Nat.add_mul]; omega

def input : Stock cutoff parameter Request := ⟨entry T,entry_size T⟩

def output : Stock cutoff parameter TapeBuffer where
  get := Visit.resultAt (pick T)
  paid := by
    refine ⟨14,fun i => ?_⟩
    let v := Visit.visit (pick T) i
    let w : Visit D := ⟨i,v.l,v.r,v.x ∘ extendPerm v.A.perm (src v.j).w,fun _ => v.bound _⟩
    exact w.buffer_paid

theorem input_eq (i : WidePacket cutoff) :
    (input T).get i = (D.context i,tally ((T i).k.val+1),serialize (T i).x) :=
  congrArg (fun b => (D.context i,tally ((T i).k.val+1),b)) (T i).selection_in

theorem output_eq (i : WidePacket cutoff) :
    (output T).get i = (T i).response := (T i).selection_out

def issued : Stock cutoff parameter Visit.Wire where
  get := Visit.wireAt (pick T)
  paid := by
    obtain ⟨C,hC⟩ := Visit.wire_paid (D := D)
    refine ⟨C*2,fun i => (hC (Visit.visit (pick T) i)).trans ?_⟩
    have hv := (Visit.visit (pick T) i).vol_paid
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (show (Visit.visit (pick T) i).E + 1 ≤
      2*(Visit.visit (pick T) i).E by omega)

theorem acts : (input T).Acts (output T) := by
  have hf := Stock.route (input T) (issued T) select select_easy (select_entry T)
  exact hf.thenDo ⟨Visit.atSelection (D := D) (pick T), Visit.metered (D := D) (pick T)⟩

#print axioms input_eq
#print axioms output_eq
#print axioms select_entry
#print axioms acts
end Ticket
end
end AdaptiveTape.NativeAstraChart
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartRow
import AdaptiveNativeAstraChartPacket

/-! Two *different labels of the same actual batch*. The ruler used to
split their physical streams is exactly the flattened compact row marks.
No data-dependent index searches or list of alignment witnesses. -/
namespace AdaptiveTape.NativeAstraChart.Slab
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLabelWire NativeTileInject NativeStrideGather NativeFieldZmod Layout
open NativeLiveFrame InterchangeFrameExec InterchangeNativeLabelHeader
noncomputable section
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter)

abbrev blockLen := cells j * (src j).w

theorem span : (bits (strideLabels j)).length = cols j * blockLen j :=
  (length j).trans (Nat.mul_assoc (cols j) (cells j) (src j).w)

theorem plenty : labels j ≤ cols j := by
  have h : 1 ≤ (src j).rows.count := (Rulers.bounds _ _ (Nat.le_refl (src j).n)).1
  have ht : 1 ≤ cols j * cells j := h.trans (live_bounds j).1
  have hp : 0 < cols j := Nat.pos_of_mul_pos_right ht
  exact Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right hp)

theorem many (D : Radices cutoff parameter) (i : WidePacket cutoff) : 2 ≤ N D i := by
  unfold N labels; rw [D.labels]; exact stageLabelCount_gt_one _ _

def label (e : Fin (cols j)) : Row j where
  x i := bitWord ((bits (strideLabels j)).get (global j e i))
  width _ := Nat.succ_pos _

theorem label_eq (e : Fin (cols j)) (p : ℕ) (i : Col j) :
    (label j e).atF p i = Signed.sourceBit j p (global j e i) :=
  congrArg (fun z : ℕ => (z : ZMod p)) (value_bitWord _)

private theorem region (b : List Bool) (o n : ℕ) (h : o+n ≤ b.length)
    (f : Fin n → Fin b.length) (hf : ∀ i, (f i).val = o+i.val) :
    ((inject b).drop o).take n = serialize (fun i => bitWord (b.get (f i))) := by
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,inject,List.length_map,Sweep.len]; omega
  intro i hi hi'
  have hi'' : i < n := hi'.trans_eq (Sweep.len _)
  have hh := hf ⟨i,hi''⟩
  simp only [List.getElem_take,List.getElem_drop,inject,List.getElem_map,
    serialize,List.getElem_ofFn,List.get_eq_getElem]
  have hpos : o+i < b.length := by omega
  congr 2; exact congrArg b.get (show (⟨o+i,hpos⟩ : Fin b.length) = f ⟨i,hi''⟩ from Fin.ext hh.symm)

theorem segment (e : Fin (cols j)) :
    ((inject (bits (strideLabels j))).drop (e.val * blockLen j)).take (blockLen j) = (label j e).code := by
  have h : e.val * blockLen j + blockLen j ≤ (bits (strideLabels j)).length := by
    rw [span,← Nat.succ_mul]; exact Nat.mul_le_mul_right _ e.isLt
  exact region _ _ _ h (global j e) (global_val _ _)

theorem ruler_length : (marksOne j).flatten.length = blockLen j := by
  unfold marksOne blockLen
  have aux (n w : ℕ) : (List.replicate n (tally w)).flatten.length = n*w := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ,List.flatten_cons,List.length_append,tally_length,ih,Nat.succ_mul]; omega
  exact aux _ _

def firstTwo (x : Compact × TapeBuffer) : TapeBuffer × TapeBuffer :=
  let n := x.1.2.2.2.2.flatten
  let z := cutLists (n,x.2)
  (z.1,(cutLists (n,z.2)).1)

theorem firstTwo_easy : Easy firstTwo := by
  have ht : Easy (fun x : Compact × TapeBuffer => x.1.2.2.2.2.flatten) :=
    Easy.compose (by fun_prop) Easy.flatten
  have hc : Easy (fun x : Compact × TapeBuffer => cutLists (x.1.2.2.2.2.flatten,x.2)) :=
    easy_cut (ht.pair Easy.snd)
  exact hc.fstCompose.pair (easy_cut (ht.pair hc.sndCompose)).fstCompose

def firstLabel (h : 2 ≤ labels j) : Fin (cols j) := ⟨0,by have := plenty j; omega⟩
def nextLabel (h : 2 ≤ labels j) : Fin (cols j) := ⟨1,by have := plenty j; omega⟩

theorem firstTwo_eq (h : 2 ≤ labels j) :
    firstTwo (compact j,inject (bits (strideLabels j))) =
    ((label j (firstLabel j h)).code,(label j (nextLabel j h)).code) := by
  have h₁ := segment j (firstLabel j h)
  have h₂ := segment j (nextLabel j h)
  simp only [firstLabel,nextLabel,Nat.zero_mul,Nat.one_mul,List.drop_zero] at h₁ h₂
  simp only [firstTwo,compact,cutLists,ruler_length]; exact congrArg₂ Prod.mk h₁ h₂

#print axioms segment
#print axioms firstTwo_easy
#print axioms firstTwo_eq
end
end AdaptiveTape.NativeAstraChart.Slab
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

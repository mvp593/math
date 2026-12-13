/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartLeafRun

/-! Mint the compact per-label header from the original production stock.
The only other controls to issue a call are two bounded slot numbers.
The row markers belong to one label; they are not chart addresses. -/
namespace AdaptiveTape.NativeAstraChart.Slab
open OAI.Computability.IntegerMultiplication Code Bits Carry Strip Strip.Dims Adic
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice AdaptivePacketNative
open NativeLabelWire NativeStrideGather NativeLiveFrame NativeLiveFragment NativeStrideSize
open NativeLabelControls NativePaddedRead NativeMergeDims NativeLiveFrame.Radices
open Layout InterchangeFrameExec InterchangePivotHeader InterchangeFrameExec.WideRectBridge
noncomputable section
set_option maxHeartbeats 780000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ}

def firstRows (ms : Marks) : List Tally := ((cutLists (tally 1,ms)).1.map Prod.snd).flatten

theorem firstRows_easy : Easy firstRows := by
  have hc : Easy (fun ms : Marks => (cutLists (tally 1,ms)).1) := by
    apply Easy.fstCompose; apply easy_cut; fun_prop
  exact hc.compose (Easy.snd.mapping.compose Easy.flatten)

theorem labels_pos (j : StrideStage cutoff parameter) : 0 < (strideLabels j).length := by
  have h₁ : 1 ≤ (src j).rows.count := (Rulers.bounds _ _ (Nat.le_refl (src j).n)).1
  have h : 1 ≤ cols j * cells j := h₁.trans (live_bounds j).1
  rw [strideLabels_length,labelFullControls_eq]; simp only [tally_length]
  exact Nat.pos_of_mul_pos_right h

theorem firstRows_eq (j : StrideStage cutoff parameter) :
    firstRows (marks (strideLabels j)) = marksOne j := by
  have h : ∀ l ∈ strideLabels j, l.2.length = cells j := by
    intro l hl
    have ht := strideLabels_label_length j l hl
    rw [labelFullControls_eq] at ht; simpa only [tally_length] using ht
  rw [marks_eq_of_uniform _ (strideLabels_record_length j) h]
  have hp : 0 < ((strideLabels j).map Prod.fst).length := by rw [List.length_map]; exact labels_pos j
  generalize (strideLabels j).map Prod.fst = ks at hp ⊢
  cases ks with
  | nil => simp at hp
  | cons a ks =>
    change List.replicate (cells j) (tally (src j).w) ++ [] = _
    exact List.append_nil _

/-- Read the exponent off a tally by constructing the shortest binary word. -/
def exponent (z : Tally) := tallySub (ruler (born z.length),tally 1)

theorem exponent_easy : Easy exponent :=
  ((Easy.ruler easy_chart).pair (Easy.const (tally 1))).compose tallySub_easy

theorem exponent_eq (k : ℕ) : exponent (tally k) = tally ((born k).length-1) := by
  have hr (l : Word) : ruler l = tally l.length := (recover_tally _).symm.trans (by simp)
  rw [exponent,tally_length,hr,tallySub_tally]

def resizeHeader (z : Header × Tally) : Header :=
  (tallySub (z.1.1,z.2),z.1.2.1,z.1.2.2.1 ++ z.2.map (fun _ => tally 2),z.1.2.2.2)

theorem resizeHeader_easy : Easy resizeHeader := by
  have hs : Easy (fun z : Header × Tally => tallySub (z.1.1,z.2)) :=
    Easy.compose (by fun_prop) tallySub_easy
  have hm : Easy (fun z : Header × Tally => z.2.map (fun _ => tally 2)) :=
    Easy.snd.compose (Easy.const _).mapping
  unfold resizeHeader; fun_prop

theorem resizeHeader_eq (j : StrideStage cutoff parameter) :
    resizeHeader (headerVal (src j),tally (moved j)) = headerVal (thin j) := by
  simp only [resizeHeader,headerVal,tallySub_tally]
  have hg : shape ((src j).G ++ field 2 (moved j)) =
      shape (src j).G ++ (tally (moved j)).map (fun _ => tally 2) := by
    change List.map tally (_ ++ _) = _
    rw [List.map_append]; exact congrArg (shape (src j).G ++ ·) (InterchangeROMAddress.shape_field 2 (moved j)).symm
  exact congrArg (fun z => (tally ((src j).n - moved j),shape (src j).P,z,shape (src j).B)) hg.symm

def build (z : Radices.Meta × Tally) : Compact :=
  let b := exponent z.2
  let r := tallySub (z.1.1.1.2.1,b)
  (resizeHeader (z.1.1.1.1,r),b,z.1.1.2.2.2.2.2.2.2.2.2,
    Visit.widthTally z.1.1.2.1,firstRows z.1.2)

theorem build_easy : Easy build := by
  have hb : Easy (fun z : Radices.Meta × Tally => exponent z.2) := Easy.snd.compose exponent_easy
  have hr : Easy (fun z : Radices.Meta × Tally => tallySub (z.1.1.1.2.1,exponent z.2)) :=
    Easy.compose (by fun_prop) tallySub_easy
  have hh : Easy (fun z : Radices.Meta × Tally => resizeHeader (z.1.1.1.1,
      tallySub (z.1.1.1.2.1,exponent z.2))) := Easy.compose (by fun_prop) resizeHeader_easy
  have hw : Easy (fun z : Radices.Meta × Tally => Visit.widthTally z.1.1.2.1) :=
    Easy.compose (by fun_prop) Visit.widthTally_easy
  have hx : Easy (fun z : Radices.Meta × Tally => firstRows z.1.2) := Easy.compose (by fun_prop) firstRows_easy
  exact hh.pair (hb.pair (Easy.pair (by fun_prop) (hw.pair hx)))

private theorem build_aux (j : StrideStage cutoff parameter) (H : StageHeader)
    (h : H.1.1 = headerVal (src j)) (hb : H.1.2.1 = tally (frag j))
    (hf : H.2.2.2.2.2.2.2.2.2 = tally (f j)) (hm : H.2.1 = tally (m j)) :
    build ((H,marks (strideLabels j)),tally (J j)) = compact j := by
  unfold build; dsimp only
  rw [h,hb,hf,hm,exponent_eq,tallySub_tally,Visit.widthTally_eq,firstRows_eq]
  exact congrArg (fun z => (z,tally (small j),tally (f j),tally (2*wordCap (m j)),marksOne j))
    (resizeHeader_eq j)

theorem build_eq (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    build (D.context i,tally (J (D.job i))) = compact (D.job i) :=
  build_aux (D.job i) (hdrVal D i) rfl rfl rfl rfl

#print axioms build_eq
#print axioms build_easy
end
end AdaptiveTape.NativeAstraChart.Slab
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

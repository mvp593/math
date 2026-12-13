/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBankRead
import AdaptiveNativeStrokeTwo
import AdaptiveNativeStrokeRejoin
import AdaptiveNativeAstraChartBanks
import AdaptiveNativeAstraChartStrips

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits Carry
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint StrokeTwo StrokeRejoin
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (t : Here H) (x : t.Data)
attribute [local instance] Slice.prime

private theorem region_ofFn {α : Type} {n o m : ℕ} (f : Fin n → α) (h : o + m ≤ n)
    (g : Fin m → Fin n) (hg : ∀ i, (g i).val = o + i.val) :
    ((List.ofFn f).drop o).take m = List.ofFn (fun i => f (g i)) := by
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,List.length_ofFn]; omega
  intro i hi hi'
  have hi'' : i < m := by simpa using hi'
  have hh := hg ⟨i,hi''⟩
  simp only [List.getElem_take,List.getElem_drop,List.getElem_ofFn]
  exact congrArg f (Fin.ext hh.symm)

theorem stockSize : (score H).n t.i = cols (Jb H t.i) * blockLen (Jb H t.i) :=
  (scoreLength H t).trans (Slab.span (Jb H t.i))

private theorem cutRow {n : ℕ} (j : StrideStage cutoff parameter) (e : Fin (cols j))
    (F : Fin n → Word) (g : Col j → Fin n) (r : Row j)
    (len : e.val * blockLen j + blockLen j ≤ n)
    (pos : ∀ i, (g i).val = e.val * blockLen j + i.val)
    (cell : r.x = F ∘ g) :
    ((serialize F).drop (e.val * blockLen j)).take (blockLen j) = r.code := by
  rw [Row.code,cell]
  exact region_ofFn (fun i => [F i]) len g pos

private theorem liveAddress_val (b : BatchIx H t.i) (v : Lab parameter t.i) (z : Col (Jb H t.i)) :
    (liveAddress H t b v z).val = (col H t.i b v).val * blockLen (Jb H t.i) + z.val := by
  rw [liveAddress,Fin.val_cast,global_val]

set_option maxHeartbeats 1400000 in
theorem sliceAt (b : BatchIx H t.i) (v : Lab parameter t.i) :
    ((residueBuffer x).drop ((col H t.i b v).val * blockLen (Jb H t.i))).take
        (blockLen (Jb H t.i)) = (liveCell H t b x v).code := by
  have len : (col H t.i b v).val * blockLen (Jb H t.i) + blockLen (Jb H t.i) ≤ (score H).n t.i := by
    rw [stockSize H t,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (col H t.i b v).isLt
  unfold residueBuffer
  exact cutRow (n := (score H).n t.i) (Jb H t.i) (col H t.i b v)
    (fun j => born (x j).val) (liveAddress H t b v) (liveCell H t b x v) len
    (liveAddress_val H t b v) rfl

/-- Physical order, with no `Finset.toList` enumeration assumed on tape. -/
def stock := List.ofFn fun i : Fin (cols (Jb H t.i)) =>
  let p := (colEquiv H t.i).symm i
  (liveCell H t p.1 x p.2).code

theorem stock_chunks : stock H t x = chunks (residueBuffer x) (cols (Jb H t.i)) (blockLen (Jb H t.i)) := by
  apply congrArg List.ofFn
  funext i
  obtain ⟨⟨b,v⟩,rfl⟩ := (colEquiv H t.i).surjective i
  simp only [Equiv.symm_apply_apply]
  exact (sliceAt H t x b v).symm

theorem flatten_stock : (stock H t x).flatten = residueBuffer x := by
  rw [stock_chunks]
  exact flatten_chunks ((residueBuffer_length x).trans (stockSize H t))

/-- The actual production context already contains the row marks. No
new length controls or data-dependent schedule are supplied. -/
def unpackStock (s : Score.SoloState) := (Slab.divide (s.1.2,s.2),s.1)

theorem unpackStock_easy : Easy unpackStock :=
  (((Easy.fst.sndCompose.pair Easy.snd).compose Slab.divide_easy).pair Easy.fst)

private theorem unpack_eq (s : Score.SoloState) (r : List TapeBuffer)
    (h : (Piecework.segment (s.1.2.map (fun l => l.2.flatten)) s.2).1 = r) :
    unpackStock s = (r,s.1) := congrArg (fun a => (a,s.1)) h

set_option maxHeartbeats 1600000 in
theorem unpack_stock : unpackStock ((score H).context t.i,residueBuffer x) =
    (stock H t x,(score H).context t.i) := by
  have len : (stock H t x).map (tally ∘ List.length) =
      List.replicate (cols (Jb H t.i)) (tally (blockLen (Jb H t.i))) := by
    simp only [stock,List.map_ofFn,Function.comp_def,Row.code,Sweep.len,List.ofFn_const]
  have cut := Piecework.prescribed (stock H t x)
  rw [flatten_stock,len] at cut
  refine unpack_eq _ _ ?_
  have marks : ((score H).context t.i).2.map (fun l => l.2.flatten) =
      List.replicate (cols (Jb H t.i)) (tally (blockLen (Jb H t.i))) := by
    simp only [score, NativeLiveFrame.Radices.context, Slab.marks_width]
    <;> rfl
  simp only [marks]
  exact congrArg Prod.fst cut

#print axioms unpackStock_easy
#print axioms unpack_stock
#print axioms sliceAt
#print axioms stock_chunks
#print axioms flatten_stock
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

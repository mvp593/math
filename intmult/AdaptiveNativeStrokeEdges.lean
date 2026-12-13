/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBatchRows

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeSite.AstraMint ReadyMint StrokeTwo Layout
noncomputable section
set_option maxHeartbeats 540000
set_option synthInstance.maxSize 512

def edges {A : Type} (q : Tally × List A) :=
  ((cutLists q).1,(cutLists (q.1,q.2.reverse)).1.reverse,Code.ruler q.2)

theorem edges_easy {A : Type} [Codec A] : Easy (edges (A := A)) := by
  have a : Easy (fun q : Tally × List A => cutLists q) := by fun_prop
  have b : Easy (fun q : Tally × List A => (q.1,q.2.reverse)) := Easy.fst.pair (Easy.snd.compose Easy.reverse)
  exact a.fstCompose.pair ((((b.compose a).fstCompose).compose Easy.reverse).pair (Easy.ruler Easy.snd))

def stitch {A : Type} (q : List A × List A × Tally) := (cutLists (q.2.2,q.1 ++ q.2.1)).1

theorem stitch_easy {A : Type} [Codec A] : Easy (stitch (A := A)) := by
  have a : Easy (fun q : Tally × List A => cutLists q) := by fun_prop
  have b : Easy (fun q : List A × List A × Tally => (q.2.2,q.1 ++ q.2.1)) := by fun_prop
  exact (b.compose a).fstCompose

private theorem splitOneTwo {A : Type} {n l : ℕ} (hn : 0 < n) (hu : n ≤ 2)
    (f : Fin n → List A) (h : ∀ j, (f j).length = l) :
    edges (tally l,(List.ofFn f).flatten) =
      (f ⟨0,hn⟩,f ⟨n-1,by omega⟩,tally (n*l)) := by
  interval_cases n
  · simp [edges,cutLists,List.ofFn_succ,Code.ruler,List.map_const',h,tally]
    rw [List.take_of_length_le (by rw [List.length_reverse,h]),List.reverse_reverse]
  · simp only [edges,cutLists,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,
      List.append_nil,List.reverse_append,tally_length]
    rw [List.take_append_of_le_length (h _).ge,
      List.take_append_of_le_length (by rw [List.length_reverse,h])]
    rw [List.take_of_length_le (h _).le,List.take_of_length_le (by rw [List.length_reverse,h]),
      List.reverse_reverse,← recover_tally (Code.ruler _),Code.ruler_length,List.length_append,h,h,two_mul]
    rfl

private theorem joinOneTwo {A : Type} {n l : ℕ} (hn : 0 < n) (hu : n ≤ 2)
    (f : Fin n → List A) (h : ∀ j, (f j).length = l) :
    stitch (f ⟨0,hn⟩,f ⟨n-1,by omega⟩,tally (n*l)) = (List.ofFn f).flatten := by
  interval_cases n
  · simp only [stitch,cutLists,tally_length,one_mul,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,
      List.flatten_nil,List.append_nil]
    rw [List.take_append_of_le_length (h _).ge,List.take_of_length_le (h _).le]
    rfl
  · simp only [stitch,cutLists,tally_length,two_mul,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,
      List.flatten_nil,List.append_nil]
    rw [List.take_of_length_le (by rw [List.length_append,h,h])]
    rfl

variable {c t : ℕ} (H : Ready c t) (s : Here H)

def firstIx : BatchIx H s.i := ⟨0,batches_pos H s.i⟩
def lastIx : BatchIx H s.i := ⟨(Jb H s.i).1.geometry.batches-1,by have := batches_pos H s.i; omega⟩
def totalMark := tally ((Jb H s.i).1.geometry.batches * Fintype.card (Lab t s.i))

theorem splitStock : edges (tally (Fintype.card (Lab t s.i)),stock H s s.x) =
    (batchRows H s s.x (firstIx H s),batchRows H s s.x (lastIx H s),totalMark H s) := by
  rw [stock_batches]
  exact splitOneTwo (batches_pos H s.i) (batches_le_two H s.i) (batchRows H s s.x) (fun _ => List.length_ofFn)

theorem joinStock : stitch (batchRows H s s.result (firstIx H s),batchRows H s s.result (lastIx H s),totalMark H s) =
    stock H s s.result := by
  rw [stock_batches]
  exact joinOneTwo (batches_pos H s.i) (batches_le_two H s.i) (batchRows H s s.result) (fun _ => List.length_ofFn)

#print axioms edges_easy
#print axioms splitStock
#print axioms joinStock
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

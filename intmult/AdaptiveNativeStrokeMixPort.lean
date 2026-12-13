/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeColumnMix
import AdaptiveNativeStrokeFanMix

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits Carry
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk NativeSite.AstraMint ReadyMint StrokeTwo
noncomputable section
set_option maxHeartbeats 760000
set_option synthInstance.maxSize 512
variable {c t : ℕ} (H : Ready c t) (s : Here H)
attribute [local instance] Slice.prime

def readFirst (z : Score.SoloState) := (unpackStock z).1.headD []

theorem readFirst_easy : Easy readFirst :=
  unpackStock_easy.compose (show Easy (fun z : List TapeBuffer × Radices.Meta => z.1.headD []) by fun_prop)

theorem columnCount : Code.ruler ((score H).context s.i).2 = tally (cols (Jb H s.i)) := by
  have marks : ((score H).context s.i).2.map (fun l => l.2.flatten) =
      List.replicate (cols (Jb H s.i)) (tally (blockLen (Jb H s.i))) := by
    simp only [score, NativeLiveFrame.Radices.context, Slab.marks_width] <;> rfl
  have h := congrArg List.length marks
  rw [List.length_map,List.length_replicate] at h
  rw [← recover_tally (Code.ruler _),Code.ruler_length,h]

theorem readFirst_fan (X : Column H s.i) :
    readFirst ((score H).context s.i,Fast.fan (cols (Jb H s.i)) (register H s.i X).code) =
      (register H s.i X).code := by
  rw [readFirst,Fast.fan,← broadcast_code H s X,unpack_stock H s,stock]
  have h : 0 < cols (Jb H s.i) := Nat.zero_lt_of_lt (col H s.i ⟨0,batches_pos H s.i⟩ (fun _ _ => 0)).isLt
  simp only [broadcast_live,List.ofFn_const]
  generalize cols (Jb H s.i) = n at h ⊢
  cases n with
  | zero => omega
  | succ n => rw [List.replicate_succ,List.headD_cons]

variable (X : Column H s.i) (Y : Fin (m (Jb H s.i)) → Column H s.i)

theorem mixWork_input : (mixWork H s X Y).input =
    (List.ofFn (fun j : Fin (m (Jb H s.i)) => (s.key j.succ,
      Fast.fan (cols (Jb H s.i)) (register H s.i (Y j)).code)),
      s.tickets,Fast.fan (cols (Jb H s.i)) (register H s.i X).code) := by
  change (List.ofFn (fun j : Fin (m (Jb H s.i)) => (s.key j.succ,residueBuffer (broadcast H s (Y j)))),
      s.tickets,residueBuffer (broadcast H s X)) = _
  simp only [broadcast_code,Fast.fan]

theorem mixWork_output : readFirst ((score H).context s.i,residueBuffer (mixWork H s X Y).output) =
    (register H s.i (columnMix H s X Y)).code := by
  rw [mixWork_code]
  exact readFirst_fan H s _

#print axioms columnCount
#print axioms mixWork_input
#print axioms mixWork_output
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

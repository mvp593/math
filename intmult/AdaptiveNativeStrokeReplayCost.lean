/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeReplay
import AdaptiveNativeStrokeSchedule
import AdaptiveNativeAstraTariffProgram

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint
open StrokeSchedule ReadyMint
noncomputable section
set_option maxHeartbeats 340000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)
attribute [local instance] Slice.prime
variable {A D : Type} (h : Handler H i (Fiber H i))

theorem replay_order (t : Script H i A D) (X : A → Cell H i) :
    (replay H i h t X).2.flatMap EntryRow.ops = scheduleBy (explicit H i) t := by
  induction t with
  | table => rfl
  | @route A D fa fd src op =>
    rw [replay,scheduleBy]; dsimp only
    exact List.flatMap_assoc.trans (List.flatMap_congr (fun d _ =>
      letters H i (X (src d)) (explicit H i (op d))))
  | seq t w ih ik =>
    exact List.flatMap_append.trans (congrArg₂ List.append (ih X) (ik (replay H i h t X).1))

/-- Every program consumes the actual prefix source saved in the corresponding row. -/
def singles (l : List (EntryRow H i)) : List (Program H) :=
  l.flatMap fun d => d.ops.map (one H i d.src)

theorem paid_singles (l : List (EntryRow H i)) :
    paidLetters i (singles H i l) = l.flatMap EntryRow.ops := by
  unfold paidLetters singles
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro d _
  rw [List.flatMap_map]
  change (d.ops.flatMap fun w => ((one H i d.src w).rows i).flatMap EntryRow.ops) = d.ops
  simp only [here,List.flatMap_singleton,entry]
  simp

def passes (t : Script H i A D) (X : A → Cell H i) := singles H i (replay H i h t X).2

theorem passes_paid (t : Script H i A D) (X : A → Cell H i) :
    paidLetters i (passes H i h t X) = scheduleBy (explicit H i) t :=
  (paid_singles H i _).trans (replay_order H i h t X)

theorem explicit_cap (v : Instr H i) : (AstraPivot.Gate.trace (explicit H i v)).length ≤
    AstraPivot.Compiles.cap (Mod (parameter := parameter) i) (k parameter i) * AstraPivot.quote v :=
  (StrokeScript.compile (modulus_spec parameter i).2 (f (Jb H i)) v).tariff

#print axioms replay_order
#print axioms passes_paid
#print axioms explicit_cap
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

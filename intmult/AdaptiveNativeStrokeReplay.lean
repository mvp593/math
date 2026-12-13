/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeWalk
import AdaptiveNativeStrokeEmit
import AdaptiveNativeAstraGatesMerged

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)
attribute [local instance] Slice.prime

def explicit (op : Instr H i) : List (Atom H i) :=
  (StrokeScript.compile (modulus_spec parameter i).2 (f (Jb H i)) op).code

variable (b : BatchIx H i) (v : Lab parameter i)

include b v in
theorem explicit_walk (x : Cell H i) (op : Instr H i) :
    walk H i x (explicit H i op) = walk H i x (emit H i op) := by
  apply replace_walk H i b v
  funext z
  exact (StrokeScript.read (modulus_spec parameter i).2 (f (Jb H i)) op z).trans
    (AstraPivot.Pin.run_undo (modulus_spec parameter i).2 (f (Jb H i)) op z).symm

variable {A D : Type} (h : Handler H i (Fiber H i))

/-- Execute the explicit gate lists and log each paid operation at its
actual input bank. This is not a replay of the existentially chosen log. -/
def replay : {A D : Type} → (t : Script H i A D) → (A → Cell H i) →
    (D → Cell H i) × List (EntryRow H i)
  | _, _, @StageScript.Program.table _ _ _ _ fa fd op, X => (@h _ _ fa fd op X, [])
  | _, _, @StageScript.Program.route _ _ _ _ _ fd src op, X =>
      (fun d => walk H i (X (src d)) (explicit H i (op d)),
       (@Finset.univ _ fd).toList.flatMap (fun d => entries H i (X (src d)) (explicit H i (op d))))
  | _, _, .seq t w, X =>
      let a := replay t X
      let z := replay w a.1
      (z.1,a.2 ++ z.2)

include b v in
theorem replay_eq (t : Script H i A D) (X : A → Cell H i) :
    (replay H i h t X).1 = (record H i h t X).1 := by
  induction t with
  | table => rfl
  | route src op => exact funext (fun d => explicit_walk H i b v (X (src d)) (op d))
  | seq t w ih ik => rw [replay,record]; dsimp only; rw [ih,ik]

variable (u : Fin (pre (Jb H i))) (r : Fin (B H i).R) (bias : Fiber H i →+ Fiber H i)
  (moves : Fin (m (Jb H i)) → Fiber H i →+ Fiber H i) (Y : Lab parameter i → Cell H i)

include b v in
theorem replay_merged (tables : AtTables H i u r h (stage H i bias moves) (books H i bias moves) Y) :
    deck H i u r (replay H i h (stage H i bias moves) Y).1 =
      AstraPivot.Recipe.merged (shape (reserve_eq H i)) (modulus_spec parameter i).2
        bias moves (deck H i u r Y) := by
  exact (congrArg (deck H i u r) (replay_eq H i b v h (stage H i bias moves) Y)).trans
    (merged H i b u v r bias moves h Y tables)

#print axioms explicit_walk
#print axioms replay_eq
#print axioms replay_merged
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

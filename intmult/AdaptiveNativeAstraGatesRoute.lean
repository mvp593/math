/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraGatesWalk
import AdaptiveNativeAstraPivotSchedule

/-! Every instruction in the live pivot program, in literal visit order. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)

local instance prime (parameter : ℕ) (i : WidePacket cutoff) : Fact (NativeFourier.Batch.modulus parameter i).Prime :=
  ⟨(modulus_spec parameter i).1⟩

abbrev Instr := AstraPivot.Op (Mod (parameter := parameter) i) (AstraPivot.Physical.k parameter i) (m (Jb H i))

def emit (op : Instr H i) : List (Atom H i) :=
  AstraPivot.Pin.emit (modulus_spec parameter i).2 (f (Jb H i)) op

variable (b : BatchIx H i) (u : Fin (pre (Jb H i))) (v : Lab parameter i)
  (r : Fin (B H i).R) (c : Fin (B H i).C) (g : Fin (G (Jb H i))) (s : Fin (S (Jb H i)))

include b v in
theorem route_read (x : Cell H i) (op : Instr H i) (z : LandAt H i) (p : ℕ) :
    (walk H i x (emit H i op)).atF p (place H i u r c g s z) =
      x.atF p (place H i u r c g s
        ((AstraPivot.Pin.route (modulus_spec parameter i).2 _ _ (f (Jb H i)) op).symm z)) := by
  exact (walk_read H i b u v r c g s x (emit H i op) z p).trans
    (congrArg (fun q => x.atF p (place H i u r c g s q))
      (AstraPivot.Pin.run_undo (modulus_spec parameter i).2 (f (Jb H i)) op z))

open OAI.Computability.NearSquareRoot.Interchange.StageScript
variable {E A D : Type}

def listing {T : Type} : {A D : Type} → StageScript.Program T E A D → List T
  | _, _, @StageScript.Program.table _ _ _ _ _ _ _ => []
  | _, _, @StageScript.Program.route _ _ _ _ _ fd _ move => (@Finset.univ _ fd).toList.map move
  | _, _, .seq first last => listing first ++ listing last

theorem listing_order {q j n : ℕ} [Fact q.Prime] (hq : 2 < q) (w : ℕ)
    (t : StageScript.Program (AstraPivot.Op q j n) E A D) :
    (listing t).flatMap (fun op => AstraPivot.Gate.trace (AstraPivot.Pin.emit hq w op)) =
      AstraPivot.Pin.schedule hq w t := by
  induction t with
  | table => rfl
  | route src move => rw [listing,List.flatMap_map,AstraPivot.Pin.schedule]
  | seq t w ih ik => rw [listing,List.flatMap_append,ih,ik,AstraPivot.Pin.schedule]

theorem order (t : StageScript.Program (Instr H i) E A D) :
    (listing t).flatMap (fun op => AstraPivot.Gate.trace (emit H i op)) =
      AstraPivot.Pin.schedule (modulus_spec parameter i).2 (f (Jb H i)) t :=
  listing_order (modulus_spec parameter i).2 (f (Jb H i)) t

#print axioms route_read
#print axioms order
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

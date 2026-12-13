/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMicro
import AdaptiveNativeStrokeMixed

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint StrokeMicro
noncomputable section
set_option maxHeartbeats 490000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)

abbrev Micro := Scan (Mod (parameter := parameter) i) (k parameter i) (f (Jb H i)) (m (Jb H i))

def updateRow (x : Cell H i) (s : Micro H i) := Slice.free H i (atom s) x

private theorem sample_free (x : Cell H i) (s : Micro H i) (q : Sites H i) :
    (updateRow H i x s).x (index H i q) =
      x.x (index H i (q.1,q.2.1,q.2.2.1,(atom s).undo.step q.2.2.2)) := by
  change x.x (pull H i (atom s) (index H i q)) = _
  rw [pull,Equiv.symm_apply_apply]

theorem micro_read (x : Cell H i) (ss : List (Micro H i)) (q : Sites H i) :
    (ss.foldl (updateRow H i) x).x (index H i q) =
      x.x (index H i (q.1,q.2.1,q.2.2.1,AstraPivot.Gate.run
        (AstraPivot.Gate.back (ss.map atom)) q.2.2.2)) := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih =>
    rw [List.foldl_cons,ih,sample_free,List.map_cons,
      show AstraPivot.Gate.back (atom s :: ss.map atom) =
        AstraPivot.Gate.back (ss.map atom) ++ [(atom s).undo] by simp [AstraPivot.Gate.back],
      AstraPivot.Gate.run_append]
    rfl

/-- A local scan list covers every gate, including a pair-to-reserve
or reserve-to-pair homomorphism. No reinterpretation modulo a field. -/
theorem micro_prepares (x : Cell H i) (g : Atom H i) :
    (scans g).foldl (updateRow H i) x = prepared H i x g := by
  by_cases h : g.calls = []
  · have eq : ((scans g).foldl (updateRow H i) x).x = (prepared H i x g).x := by
      funext z
      obtain ⟨q,rfl⟩ := (index H i).surjective z
      rw [micro_read,backward g h,prepared,h]
      change _ = x.x (pull H i g (index H i q))
      rw [pull,Equiv.symm_apply_apply]
    generalize (scans g).foldl (updateRow H i) x = a, prepared H i x g = b at *
    cases a; cases b; congr 1
  · cases g <;> first | rfl | exact False.elim (h rfl)

#print axioms micro_read
#print axioms micro_prepares
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

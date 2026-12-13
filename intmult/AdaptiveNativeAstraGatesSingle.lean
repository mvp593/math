/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartProgram

/-! Singleton slices: one arbitrary physical row and one paid pivot letter.
The returned row is exactly the response at index zero of the chart Program. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)

abbrev Cell := Row (Jb H i)
abbrev Atom := AstraPivot.Gate (Mod (parameter := parameter) i) (AstraPivot.Physical.k parameter i)
  (2^f (Jb H i)) (m (Jb H i))

def entry (x : Cell H i) (t : Letter H i) : EntryRow H i :=
  ⟨x,[t],by
    change 0 < a (Jb H i)
    have h := actual_pos H i
    rw [exact_count] at h
    exact Nat.pos_of_mul_pos_left h⟩

def one (x : Cell H i) (t : Letter H i) : Program H := by
  classical
  exact ⟨Function.update (fun _ => []) i [entry H i x t], by
    intro j
    by_cases e : j = i
    · subst j; rw [Function.update_self]
      change 1 ≤ _
      have := positive H.clock.radices i
      omega
    · rw [Function.update_of_ne e]; exact Nat.zero_le _⟩

theorem here (x : Cell H i) (t : Letter H i) : (one H i x t).rows i = [entry H i x t] := by
  classical
  simp only [one, Function.update_self]

def next (x : Cell H i) (t : Letter H i) := perform (job_slack H.clock.radices i) x (move (reserve_eq H i) t)

theorem returned (x : Cell H i) (t : Letter H i) :
    ((one H i x t).target.get i)[0]? = some (next H i x t).code :=
  Program.answer_at i (one H i x t) (entry H i x t) 0 (by rw [here]; rfl)

variable (b : BatchIx H i) (u : Fin (pre (Jb H i))) (v : Lab parameter i)
  (r : Fin (B H i).R) (c : Fin (B H i).C) (g : Fin (G (Jb H i))) (s : Fin (S (Jb H i)))

include b v in
theorem read (x : Cell H i) (t : Letter H i) (z : LandAt H i) (P : ℕ) :
    (next H i x t).atF P (place H i u r c g s z) =
    x.atF P (place H i u r c g s ((gate (Jb H i) t).step z)) := by
  have h := Program.read i (one H i x t) b u v r c g s (entry H i x t) 0 (by rw [here]; rfl) z P
  rw [returned] at h
  exact ((next H i x t).code_read P (place H i u r c g s z)).symm.trans h

#print axioms here
#print axioms returned
#print axioms read
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

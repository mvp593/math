/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraGatesOrdinal

/-! Look up any letter by its ordinal in the original `Pin.schedule`.
The response belongs to the program with the reached prefix source,
including the first and last occurrences of every repeated instruction. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 95000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)
attribute [local instance] Slice.prime

variable {E A D : Type}
  (b : BatchIx H i) (u : Fin (pre (Jb H i))) (v : Lab parameter i)
  (r : Fin (B H i).R) (c : Fin (B H i).C) (g : Fin (G (Jb H i))) (s : Fin (S (Jb H i)))

theorem record_at (h : Handler H i E) (t : StageScript.Program (Instr H i) E A D)
    (X : A → Cell H i) (j : ℕ) (w : Letter H i)
    (e : (AstraPivot.Pin.schedule (modulus_spec parameter i).2 (f (Jb H i)) t)[j]? = some w) :
    ∃ x, (record H i h t X).2[j]? = some (entry H i x w) :=
  at_letter H i _ (singles_record H i h t X) j w
    ((congrArg (fun l : List (Letter H i) => l[j]?) (record_order H i h t X)).trans e)

include b v in
theorem program_at (h : Handler H i E) (t : StageScript.Program (Instr H i) E A D)
    (X : A → Cell H i) (j : ℕ) (w : Letter H i)
    (e : (AstraPivot.Pin.schedule (modulus_spec parameter i).2 (f (Jb H i)) t)[j]? = some w) :
    ∃ x, (record H i h t X).2[j]? = some (entry H i x w) ∧
      (one H i x w).rows i = [entry H i x w] ∧
      ((one H i x w).target.get i)[0]? = some (next H i x w).code ∧
      ∀ z : LandAt H i, ∀ p : ℕ,
        Sweep.read p ((((one H i x w).target.get i)[0]?).getD []) (place H i u r c g s z).val =
          x.atF p (place H i u r c g s ((gate (Jb H i) w).step z)) := by
  obtain ⟨x,hx⟩ := record_at H i h t X j w e
  exact ⟨x,hx,here H i x w,returned H i x w,fun z p =>
    Program.read i (one H i x w) b u v r c g s (entry H i x w) 0 (by rw [here]; rfl) z p⟩

#print axioms record_at
#print axioms program_at
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

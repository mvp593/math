/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeLocalKeys
import AdaptiveNativeStrokeAdvanceRight

namespace AdaptiveTape.NativeSite.AstraMint.StrokeLocalKeys
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec NativeAstraChart NativeAstraChart.Layout AstraPivot.Physical AstraTri
open NativeAstraChart.Slab NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group
open NativeAstraChart.Slab.Wing.Group.Slice ReadyMint StrokeAdvanceRight StrokePostRight
noncomputable section
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)

abbrev Digit := Fin (m (Jb H i))

def lastKey (j : Digit H i) (a : Ax parameter i) (c : Value H i) : Scalar :=
  let u : InjectionR := ⟨cutoff,parameter,⟨H⟩,i,emptyCell H i,j,a,c⟩
  (tally (P (Jb H i)),tally (T (Jb H i)),StrokePostRightBank.fields u.rec)

theorem lastPass :
    ∃ d, ∀ {cutoff parameter : ℕ} (H : Ready cutoff parameter) {J : Type}
      (w : J → WidePacket cutoff) (x : ∀ j, Cell H (w j)) (s : ∀ j, Digit H (w j))
      (a : ∀ j, Ax parameter (w j)) (c : ∀ j, Value H (w j)),
      Pass (fun j => budget parameter d (w j))
        (fun j => (lastKey H (w j) (s j) (a j) (c j),(x j).code))
        (fun j => (Slice.free H (w j) (gateRight (s j) (a j) (c j)) (x j)).code) := by
  obtain ⟨d,hd⟩ := StrokeAllowance.localRequest (I := InjectionR)
    (cut := fun u => u.1) (param := InjectionR.parameter) (h := InjectionR.H) (i := InjectionR.i)
    (x := InjectionR.input) (y := fun u => (advance u.H u.i u.x u.op).code) InjectionR.execute
  refine ⟨d,?_⟩
  intro cutoff parameter H J w x s a c
  have run := hd H w (fun j => ⟨cutoff,parameter,⟨H⟩,w j,x j,s j,a j,c j⟩)
    (fun _ => le_rfl) (fun _ => le_rfl)
  unfold InjectionR.input at run
  exact run.header

#print axioms lastPass
end
end AdaptiveTape.NativeSite.AstraMint.StrokeLocalKeys
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

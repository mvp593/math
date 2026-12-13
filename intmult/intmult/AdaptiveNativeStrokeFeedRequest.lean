/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeLocal
import AdaptiveNativeStrokeInject

namespace AdaptiveTape.NativeSite.AstraMint.StrokeFeed
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec NativeAstraChart NativeAstraChart.Layout AstraPivot.Physical AstraTri
open NativeAstraChart.Slab NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group
open NativeAstraChart.Slab.Wing.Group.Slice ReadyMint
noncomputable section
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 512

/-- The slot can be on either side of the physical sum: one uniform local
pass handles both feedback and feedback from a pair digit. -/
theorem feedRequest :
    ∃ d, ∀ {cutoff parameter : ℕ} (H : Ready cutoff parameter) {J : Type}
      (w : J → WidePacket cutoff) (x : ∀ j, Cell H (w j))
      (src : ∀ j, AstraPivot.Slot (Mod (parameter := parameter) (w j)) (k parameter (w j)) (m (Jb H (w j))))
      (ax : ∀ j, AstraPivot.Axis (Mod (parameter := parameter) (w j)) (k parameter (w j)))
      (c : ∀ j, ZMod (2 ^ f (Jb H (w j)))),
      NativeAstraChart.Pass (fun j => budget parameter d (w j))
        (fun j => Injection.input ⟨cutoff,parameter,⟨H⟩,w j,x j,src j,ax j,c j⟩)
        (fun j => (advance H (w j) (x j) (inject (src j) (ax j) (c j))).code) := by
  obtain ⟨d,hd⟩ := StrokeAllowance.localRequest (I := Injection)
    (cut := fun u => u.1) (param := Injection.parameter) (h := Injection.H) (i := Injection.i)
    (x := Injection.input) (y := fun u => (advance u.H u.i u.x u.op).code) Injection.execute
  refine ⟨d,?_⟩
  intro cutoff parameter H J w x src ax c
  exact hd H w (fun j => ⟨cutoff,parameter,⟨H⟩,w j,x j,src j,ax j,c j⟩)
    (fun _ => le_rfl) (fun _ => le_rfl)

#print axioms feedRequest
end
end AdaptiveTape.NativeSite.AstraMint.StrokeFeed
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

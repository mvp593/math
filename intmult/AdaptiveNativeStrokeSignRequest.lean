/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeLocal
import AdaptiveNativeStrokeNegate

/-! Generic sign stroke request (chapters 03–04), exactly analogous to
`StrokeFeed.feedRequest` with the injection record replaced by the signed
record.

`StrokeAllowance.localRequest` supplies an exponent `d` chosen before the
Ready clock, the subfamily, the packets, the cells, the sides and the axes.
`StrokeNegate.Negate.execute` supplies the uniform `Fast` sign command at
exactly the width `2 * mintWidth (m (Jb H i)) + 1` and volume `P * T` that
`localRequest` consumes.  Specialising the resulting `Pass` to the Negate
record assembled from `H`, `w j`, `x j`, `right j` and `ax j` makes both
physical side conditions `le_rfl`: the record's own `H` and packet are
definitionally the prescribed ones.  No cutoff, parameter, packet, cell,
side, axis or size is fixed anywhere; `m`, `p` and all other parameters vary. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeSignRequest
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec NativeAstraChart NativeAstraChart.Layout AstraPivot.Physical AstraTri
open NativeAstraChart.Slab NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group
open NativeAstraChart.Slab.Wing.Group.Slice ReadyMint
noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

/-- Generic sign request: one exponent `d`, independent of `H`, serves every
`Ready` clock, every subfamily `J` with packets `w : J → WidePacket cutoff`,
arbitrary cells `x j`, arbitrary side flags `right j` and arbitrary axes
`ax j`.  Input is the Negate record's `input` encoding; output is the code
of the cell advanced by the sign gate at that stroke. -/
theorem signRequest :
    ∃ d, ∀ {cutoff parameter : ℕ} (H : Ready cutoff parameter) {J : Type}
      (w : J → WidePacket cutoff) (x : ∀ j, Cell H (w j)) (right : J → Bool)
      (ax : ∀ j, AstraPivot.Axis (Mod (parameter := parameter) (w j)) (k parameter (w j))),
      Pass (fun j => budget parameter d (w j))
        (fun j => (⟨cutoff, parameter, H, w j, x j, right j, ax j⟩ :
          StrokeNegate.Negate).input)
        (fun j => (advance H (w j) (x j) (signGate (right j) (ax j))).code) := by
  obtain ⟨d, hd⟩ := StrokeAllowance.localRequest
    (I := StrokeNegate.Negate)
    (cut := fun u => u.cutoff) (param := fun u => u.parameter)
    (h := fun u => u.H) (i := fun u => u.i)
    (x := fun u => u.input)
    (y := fun u => (advance u.H u.i u.x u.op).code)
    StrokeNegate.Negate.execute
  refine ⟨d, ?_⟩
  intro cutoff parameter H J w x right ax
  exact hd H w (fun j => ⟨cutoff, parameter, H, w j, x j, right j, ax j⟩)
    (fun j => le_rfl) (fun j => le_rfl)

#print axioms signRequest
end
end AdaptiveTape.NativeSite.AstraMint.StrokeSignRequest
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeShiftGuard
import AdaptiveNativeShiftFigure
import AdaptiveNativePadClock
import AdaptiveNativeRepairFinish

/-! The dyadic splitter at the actual shift radix of the common-window
construction. The clock product is computed in binary. No list of clock
addresses is materialized to determine the fragment. -/
namespace AdaptiveTape.NativeLiveFrame
open OAI.Computability.IntegerMultiplication Code
open InterchangeFrameExec InterchangePivotHeader NativeShiftGuard NativeShiftFigure
open NativeRectFromDyadic
noncomputable section

structure Clock (cutoff parameter : ℕ) where
  gate : shiftGateCutoff parameter ≤ cutoff
  large : 40000 ≤ parameter
  coeff : WidePacket cutoff → PackedSignedClock.Stream.Slot.Coefficients
  count : ∀ i, dyadicShifts (coeff i) = shiftR parameter i.1.n
  figure : Carry.Figure (descRegime cutoff)
    (fun i => dyadicClocks (coeff i))
  pos : ∀ i, 0 < dyadicClocks (coeff i)
  bits : (∀ i, Nat.clog 2 (dyadicClocks (coeff i)) ≤
    (2+interchangeArity parameter i.1.n)^89999) ∨
    ((∀ i, Nat.clog 2 (dyadicShifts (coeff i) * dyadicClocks (coeff i)) ≤
      (2+interchangeArity parameter i.1.n)^90000 * shiftR parameter i.1.n ^ parameter) ∧
     (∀ i : WidePacket cutoff, NativeLarge.Width parameter i.1.n))

namespace Clock
variable {cutoff parameter : ℕ} (c : Clock cutoff parameter)

def radices : Radices cutoff parameter where
  wide := (two_pow_200010_le_shiftGateCutoff parameter).trans c.gate
  large := c.large
  coeff := c.coeff
  shifts := by
    have h : (fun i => dyadicShifts (c.coeff i)) = (fun i => shiftR parameter i.1.n) :=
      funext c.count
    rw [h]
    exact shiftR_figure _ _
  clocks := c.figure
  hs := fun i => by rw [c.count]; exact Nat.pow_pos (by decide)
  hc := c.pos
  guards := by
    rcases c.bits with h | ⟨hs, hw⟩
    · have hR : Carry.Figure (descRegime cutoff) (fun i => dyadicShifts (c.coeff i)) := by
        rw [show (fun i => dyadicShifts (c.coeff i)) = (fun i => shiftR parameter i.1.n) from funext c.count]
        exact shiftR_figure _ _
      have g := InterchangeNativeFragmentGuard.fragment_guard
        ((two_pow_200010_le_shiftGateCutoff parameter).trans c.gate) c.large hR c.figure
        (fun i => by rw [c.count]; exact Nat.pow_pos (by decide)) c.pos (fun i => by
          rw [c.count]
          unfold shiftR
          rw [Nat.mul_comm (clogD parameter i.1.n)]
          exact shiftGate_of_wide (c.gate.trans_lt i.2) (c.pos i) (h i))
      exact ⟨g.1,fun i => (g.2.1 i).trans (Nat.le_mul_of_pos_right _ (Entry.multiplier_pos _ _)),g.2.2.1⟩
    · exact NativeLarge.fragment_guard_large_shape (d := parameter) hs hw

include c in
theorem moment_fits (i : WidePacket cutoff) :
    shiftV parameter i.1.n ≤ interchangeArity parameter i.1.n :=
  six_clog_interchangeArity_le (c.gate.trans_lt i.2)

theorem certificate (r : c.radices.entry.MarkedRepair)
    (ch : c.radices.Charge (c.radices.entry.closeMarked r)) :
    Nonempty (InterchangeNativeFrame.NativeFrame.MainSlotCertificate
      (c.radices.entry.frame (c.radices.entry.closeMarked r))) :=
  c.radices.certificate _ ((adaptiveCutoffAt_le_shiftGateCutoff_succ parameter).trans (Nat.succ_le_succ c.gate)) ch

#print axioms radices
#print axioms moment_fits
#print axioms certificate
end Clock
end
end AdaptiveTape.NativeLiveFrame
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

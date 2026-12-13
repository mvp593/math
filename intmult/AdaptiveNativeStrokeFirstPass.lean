/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFirstRows
import AdaptiveNativeStrokeBankPass

namespace AdaptiveTape.NativeSite.AstraMint.BankJob
open OAI.Computability.IntegerMultiplication Code Bits Filter
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec
open NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group.Slice
open StrokeMinor.Control ReadyMint StrokeLocalKeys
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

def firstIssues (u : BankJob) := u.firstRows.map fun d =>
  (u.tag d,(u.script (u.action d)).map (Group.Slice.issue u.H (key u.H) u.i))

/-- The first instruction bank required by the actual physical rank drive
is obtained only from the original packet context. -/
theorem firstPass : ∃ e, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ h : Ready c t,
    NativeAstraChart.Pass (budget t e) h.clock.radices.context (fun i => (atPacket h i).firstIssues) :=
  bankPass firstRows tag action rowsDom tagFits (packed_poly firstControl_poly) firstHeaders

#print axioms firstPass
end
end AdaptiveTape.NativeSite.AstraMint.BankJob
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

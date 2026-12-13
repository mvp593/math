/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeRulersGS
import AdaptiveNativeAstraMintRequest

namespace AdaptiveTape.NativeFourier.ThinRun.StrokeRulers
open NativeSite.AstraMint NativeSite.AstraMint.ReadyMint Mask NativeAstraChart.Layout
open NativeAstraChart.Slab.Wing NativeLiveFrame NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication Code
noncomputable section
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 512

def data (v : Case) :=
  let j := stage v
  ((tally (P j),tally (T j),tally (2^f j)),tally (G j),tally (S j))

theorem registerRun : Fast Case.R Case.N ctx data :=
  (p_makes.pair (t_makes.pair (pow_make slotWidth (fun v => (width_lt (stage v)).le)))).pair
    (g_makes.pair s_makes)

/-- Mint all five registers from the actual clock, with no extra ticket. -/
theorem mintRegisters : ∃ d, ∀ {c t : ℕ} (H : Ready c t),
    NativeAstraChart.Pass (budget t d) H.clock.radices.context
      (fun i => data (atCase H i)) := by
  obtain ⟨d,h⟩ := ReadyMint.request registerRun
  refine ⟨d,?_⟩
  intro c t H
  exact h H id (atCase H) (fun _ => le_rfl) (fun i => (physicalPlan H i).size.le)

#print axioms registerRun
#print axioms mintRegisters
end
end AdaptiveTape.NativeFourier.ThinRun.StrokeRulers
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

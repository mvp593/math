/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMintRegisters
import AdaptiveNativeStrokePlanPass

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication Code Filter
open NativeSite.AstraMint ReadyMint NativeLiveFrame NativeLiveFrame.Radices NativeFourier.ThinRun
open NativeAstraChart.Slab.Setup
noncomputable section
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 512

theorem mintBank {Y : Type} [Codec Y] {g : Tally × Tally × Core → Y} (hg : Poly g) :
    ∃ e, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ h : Ready c t,
      NativeAstraChart.Pass (budget t e) h.clock.radices.context (fun i =>
        ((h.clock.radices.context i,StrokeRulers.data (atCase h i)),g (planHeader (fullJob h i)))) := by
  obtain ⟨a,ha⟩ := StrokeRulers.mintRegisters
  obtain ⟨b,hb⟩ := planPass hg
  refine ⟨a+b,?_⟩
  filter_upwards [hb] with t ht
  filter_upwards [ht] with c hc
  intro h
  have reg := NativeAstraChart.Pass.promote (w := id) (ha h) (Nat.le_add_right a b)
  have bank := NativeAstraChart.Pass.promote (w := id) (hc h) (Nat.le_add_left b a)
  have ctx := NativeAstraChart.Pass.easy reg.counts.1 id Easy.identity
  exact (ctx.pair reg).pair bank

#print axioms mintBank
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCorePrice
import AdaptiveNativeAstraMintDisplay

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
open OAI.Computability.NearSquareRoot.AdaptiveTape
open NativeSite.AstraMint ReadyMint NativeFourier InterchangeFrameExec NativeLiveFrame
open NativeAstraChart NativeAstraChart.Slab.Setup
noncomputable section
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter)

def packetJob (i : WidePacket cutoff) : StrokeRank.PlanJob where
  m := stageArity parameter i.val.n
  hm := physicalArity H i
  f := 0
  bias := 0
  moves := fun _ => 0

theorem projection : Makes H.clock.radices (fun i => smallPart (packetJob H i)) := by
  have h := NativeAstraChart.Pass.easy (meta_paid H.clock.radices) _ (Easy.fst.compose project_easy)
  exact h.eq fun i => project_eq parameter H.clock.radices.geometry.fragment i

/-- From the unaugmented production meta stock to the complete bordered
minor. The same degree works before the clock parameters are fixed. -/
theorem mintedMinor : ∃ d, ∀ {cutoff parameter : ℕ} (H : Ready cutoff parameter),
    NativeAstraChart.Pass (budget parameter d) H.clock.radices.context
      (fun i => compact (geometry (stagePrime parameter i.val.n) (stageRadixExponent parameter i.val.n))) := by
  obtain ⟨d,h⟩ := generate_fast
  refine ⟨d,?_⟩
  intro cutoff parameter H
  have prep : NativeAstraChart.Pass (budget parameter d) H.clock.radices.context
      (fun i => smallPart (packetJob H i)) :=
    BoundedTask.mono (projection H) (ReadyMint.grow d) (ReadyMint.grow d)
  have fee : NativeAstraChart.Fits (budget parameter d)
      (fun i => bill (fun j : StrokeRank.PlanJob => StrokeRank.R j.m) (fun _ => 0) d (packetJob H i)) := by
    apply (paid H d).mono
    intro i
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))
  exact prep.trans (NativeAstraChart.Pass.ofTask (h.on (packetJob H)) fee fee)

#print axioms projection
#print axioms mintedMinor
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePhysical
import AdaptiveNativeStrokePicked

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint StrokeSchedule StrokeLocalKeys
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 512
attribute [local instance] Slice.prime

/-- Drive one of the six routes. Only the local preparation of source
indices and scalar control words is required of the caller. All shifts
share the very same physical calls and the actual log is retained. -/
theorem drive : ∃ e, ∀ {cutoff parameter : ℕ} (H : Ready cutoff parameter)
    {I : Type} (w : I → WidePacket cutoff) {C V : Type} [Codec C] [Codec V]
    {A D : I → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (D j)]
    (b : ∀ j, BatchIx H (w j)) (v : ∀ j, Lab parameter (w j))
    (l : ∀ j, List (D j)), (∀ j, (l j).Perm (Finset.univ : Finset (D j)).toList) →
    ∀ (X : ∀ j, Fin (B H (w j)).R → A j → Cell H (w j)) (src : ∀ j, D j → A j)
    (op : ∀ j, D j → Instr H (w j)) (carry : I → C) (input : I → V) {K d : ℕ},
    (∀ j, (l j).length ≤ K * (W parameter (w j)+1)^d) →
    NativeAstraChart.Pass (fun j => budget parameter (d+e) (w j)) input
      (fun j => ((l j).map (fun a => ((explicit H (w j) (op j a)).map (issue H (key H) (w j)),
        (diagonal H (w j) (X j) (src j a)).code)),carry j)) →
    Series H w (d+e) input (fun j => ((l j).map (fun a => (diagonal H (w j)
      (fun r q => walk H (w j) (X j r (src j q)) (explicit H (w j) (op j q))) a).code),carry j))
      (fun j => (scheduleBy (explicit H (w j)) (instrRoute H (w j) (src j) (op j))).length) := by
  obtain ⟨e,he⟩ := physicalRoute
  refine ⟨e,?_⟩
  intro cutoff parameter H I w C V _ _ A D _ _ b v l hl X src op carry input K d len prep
  exact pickedRoute H w b v l hl X src op
    (fun j a => (explicit H (w j) (op j a)).map (issue H (key H) (w j))) carry input prep
    (he H w l (fun j a => diagonal H (w j) (X j) (src j a)) op len)

#print axioms drive
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

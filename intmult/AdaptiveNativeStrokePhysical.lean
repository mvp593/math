/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMachine
import AdaptiveNativeStrokeReadyWidth
import AdaptiveNativeStrokeRoute

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint
open StrokeLocalKeys StrokeReadyWidth
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

theorem physicalPrepare : ∃ e, ∀ {cutoff parameter : ℕ} (H : Ready cutoff parameter),
    Prepares H (issue H (key H)) e := by
  obtain ⟨e,he⟩ := StrokeLocalKeys.machine
  obtain ⟨C,d,hd⟩ := scans_length_le_readyW
  exact ⟨d+e,fun H => issue_prepares H (key H) (C := C) (d := d) (he H) (hd H)⟩

/-- The route command with the actual `explicit` code for every destination.
The front end has to synthesize control headers and select source registers;
it need not supply any intermediate bank, paid call or answer. -/
theorem physicalRoute : ∃ e, ∀ {cutoff parameter : ℕ} (H : Ready cutoff parameter)
    {I : Type} (w : I → WidePacket cutoff) {D : I → Type}
    (l : ∀ j, List (D j)) (x : ∀ j, D j → Cell H (w j))
    (op : ∀ j, D j → Instr H (w j)) {K b : ℕ},
    (∀ j, (l j).length ≤ K * (W parameter (w j)+1)^b) →
    Ribbon (fun j => budget parameter (b+e) (w j))
      (fun j => (l j).map (fun a => ((explicit H (w j) (op j a)).map (issue H (key H) (w j)),(x j a).code)))
      (fun j => (l j).map (fun a => (walk H (w j) (x j a) (explicit H (w j) (op j a))).code))
      (fun j => paidCalls (w j) (singles H (w j)
        ((l j).flatMap (fun a => entries H (w j) (x j a) (explicit H (w j) (op j a)))))) := by
  obtain ⟨e,he⟩ := physicalPrepare
  obtain ⟨C,d,hd⟩ := explicit_length_le_readyW
  refine ⟨d+e,?_⟩
  intro cutoff parameter H I w D l x op K b hl
  exact routeTimeline H (issue H (key H)) (he H) w l x op (C := C) (d := d)
    (K := K) (b := b) (fun j a => hd H (w j) (op j a)) hl

#print axioms physicalPrepare
#print axioms physicalRoute
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

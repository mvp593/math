/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeRankDrive
import AdaptiveNativeStrokeHeader

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint StrokeSchedule StrokeLocalKeys
noncomputable section
set_option maxHeartbeats 660000
set_option synthInstance.maxSize 512
attribute [local instance] Slice.prime

/-- A rank-ordered row bank and the original clock context suffice. Controls
are minted in parallel with the retained row bank, not supplied on tape. -/
theorem clockDrive : ∃ e, ∀ {cutoff parameter : ℕ} (H : Ready cutoff parameter)
    {I : Type} (w : I → WidePacket cutoff) {C V : Type} [Codec C] [Codec V]
    {A D : I → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (D j)]
    (b : ∀ j, BatchIx H (w j)) (v : ∀ j, Lab parameter (w j))
    (l : ∀ j, List (D j)), (∀ j, (l j).Perm (Finset.univ : Finset (D j)).toList) →
    ∀ (X : ∀ j, Fin (B H (w j)).R → A j → Cell H (w j)) (src : ∀ j, D j → A j)
    (op : ∀ j, D j → Instr H (w j)) (carry : I → C) (input : I → V) {K d g q : ℕ}
    {n : I → ℕ} (rank : ∀ j, A j ≃ Fin (n j)),
    (∀ j, (l j).length ≤ K * (W parameter (w j)+1)^d) →
    NativeAstraChart.Pass (fun j => budget parameter q (w j))
      (fun j => H.clock.radices.context (w j)) (fun j => (l j).map (fun a =>
        (tally (rank j (src j a)).val,(explicit H (w j) (op j a)).map (issue H (key H) (w j))))) →
    NativeAstraChart.Pass (fun j => budget parameter g (w j)) input
      (fun j => (H.clock.radices.context (w j),
        List.ofFn (fun i => (diagonal H (w j) (X j) ((rank j).symm i)).code),carry j)) →
    Series H w (d+(q+g)+e) input (fun j => ((l j).map (fun a => (diagonal H (w j)
      (fun r p => walk H (w j) (X j r (src j p)) (explicit H (w j) (op j p))) a).code),carry j))
      (fun j => (scheduleBy (explicit H (w j)) (instrRoute H (w j) (src j) (op j))).length) := by
  obtain ⟨e,he⟩ := rankDrive
  refine ⟨e,?_⟩
  intro cutoff parameter H I w C V _ _ A D _ _ b v l hl X src op carry input K d g q n rank len controls prep
  refine he H w b v l hl X src op carry input (K := K) rank len ?_
  have p := NativeAstraChart.Pass.promote prep (Nat.le_add_left g q)
  have k := (p.post Prod.fst Easy.fst).trans (NativeAstraChart.Pass.promote controls (Nat.le_add_right q g))
  have r := p.post Prod.snd Easy.snd
  exact (k.pair (r.post Prod.fst Easy.fst)).pair (r.post Prod.snd Easy.snd)

#print axioms clockDrive
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeDrive
import AdaptiveNativeStrokeRankPass

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint StrokeSchedule StrokeLocalKeys
noncomputable section
set_option maxHeartbeats 560000
set_option synthInstance.maxSize 512
attribute [local instance] Slice.prime

/-- Route from the original ranked bank, not an array of already picked
rows. Control generation and emission may have different exponents. -/
theorem rankDrive : ∃ e, ∀ {cutoff parameter : ℕ} (H : Ready cutoff parameter)
    {I : Type} (w : I → WidePacket cutoff) {C V : Type} [Codec C] [Codec V]
    {A D : I → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (D j)]
    (b : ∀ j, BatchIx H (w j)) (v : ∀ j, Lab parameter (w j))
    (l : ∀ j, List (D j)), (∀ j, (l j).Perm (Finset.univ : Finset (D j)).toList) →
    ∀ (X : ∀ j, Fin (B H (w j)).R → A j → Cell H (w j)) (src : ∀ j, D j → A j)
    (op : ∀ j, D j → Instr H (w j)) (carry : I → C) (input : I → V) {K d g : ℕ}
    {n : I → ℕ} (rank : ∀ j, A j ≃ Fin (n j)),
    (∀ j, (l j).length ≤ K * (W parameter (w j)+1)^d) →
    NativeAstraChart.Pass (fun j => budget parameter g (w j)) input
      (fun j =>
        let keys := (l j).map (fun a => (tally (rank j (src j a)).val,
          (explicit H (w j) (op j a)).map (issue H (key H) (w j))))
        let rows := List.ofFn (fun i => (diagonal H (w j) (X j) ((rank j).symm i)).code)
        ((keys,rows),carry j)) →
    Series H w (d+g+e) input (fun j => ((l j).map (fun a => (diagonal H (w j)
      (fun r q => walk H (w j) (X j r (src j q)) (explicit H (w j) (op j q))) a).code),carry j))
      (fun j => (scheduleBy (explicit H (w j)) (instrRoute H (w j) (src j) (op j))).length) := by
  obtain ⟨e,he⟩ := drive
  refine ⟨e,?_⟩
  intro cutoff parameter H I w C V _ _ A D _ _ b v l hl X src op carry input K d g n rank len prep
  apply he H w b v l hl X src op carry input (K := K) (d := d+g)
  · exact fun j => (len j).trans (Nat.mul_le_mul_left K
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right d g)))
  have picked := StrokeRankPass.rankedPass w rank src
    (fun j a => (explicit H (w j) (op j a)).map (issue H (key H) (w j)))
    (fun j a => (diagonal H (w j) (X j) a).code) l [] input carry len prep
  have fee : NativeAstraChart.Fits (fun j => budget parameter (d+g+e) (w j))
      (fun j => budget parameter (d+g) (w j)) := by
    apply (NativeAstraChart.Fits.budget _).mono
    intro j
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (show 0 < W parameter (w j) from Nat.two_pow_pos _)
      (Nat.le_add_right _ _))
  exact NativeAstraChart.Pass.ofTask picked fee fee

#print axioms rankDrive
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

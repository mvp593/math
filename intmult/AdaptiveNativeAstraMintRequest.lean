/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintDisplay
import AdaptiveNativeAstraMintSpeed

/-! Packet reindexing for local (stage,query)-uniform calls. Work at
arbitrary indices so that the caller can use either a numbered sweep,
a symbolic record, or a reachable interpreter configuration. -/
namespace AdaptiveTape.NativeSite.AstraMint.ReadyMint
open OAI.Computability.IntegerMultiplication Code Bits Carry
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeMergeDims NativeLiveFrame.Radices
open NativeAstraChart NativeFourier InterchangeFrameExec NativeLarge
noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512
variable {I X Y : Type} [Codec X] [Codec Y] {x : I → X} {y : I → Y} {R N : I → ℕ}

theorem request (run : Fast R N x y) : ∃ d, ∀ {cutoff parameter : ℕ} (H : Ready cutoff parameter)
    {J : Type} (i : J → WidePacket cutoff) (a : J → I),
    (∀ j, R (a j) ≤ (plan H (i j)).B.R) →
    (∀ j, N (a j) ≤ (destBits H.clock (i j)).length) →
    Pass (fun j => budget parameter d (i j)) (fun j => x (a j)) (fun j => y (a j)) := by
  obtain ⟨d,h⟩ := run
  refine ⟨d,?_⟩
  intro k p L J i a hr hn
  have price : NativeAstraChart.Fits (fun j => budget p d (i j)) (fun j => bill R N d (a j)) := by
    obtain ⟨K,hK⟩ := paid L d
    refine ⟨K,fun j => le_trans ?_ (hK (i j))⟩
    refine Nat.mul_le_mul (Nat.succ_le_succ ?_) (Nat.pow_le_pow_left (Nat.succ_le_succ (hr j)) _)
    exact (hn j).trans (plan L (i j)).size.ge
  exact Pass.ofTask (h.on a) price price

#print axioms request
end
end AdaptiveTape.NativeSite.AstraMint.ReadyMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

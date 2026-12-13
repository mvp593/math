/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimOut
import AdaptiveNativeSlimReassemble
import AdaptiveNativeSlimDeposit

namespace AdaptiveTape.NativeFourier.Batch
open NativeGood NativeLiveFrame.Radices Matrix
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512
variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
  (g : Generated p B.m) (hp : 2 < p)

/-- Only the thin check rows take the inverse trips. The ambient shifts
are restored by the local transpose lift *after* these trips. -/
theorem slim_return (a : B.Sheet) (z f : B.Freq → Fin B.thin → Extension p B.m)
    (ha : ∀ r d, B.unpack g a r d = (z (r,d),f (r,d))) (r : Fin B.span) (d : Fin B.S) :
    B.deposit p (B.outCheck p a) r d =
      (residueBuffer (B.spatial hn (B.restore (g.setup hp) hn (fun j => (B.H g)ᵀ *ᵥ z j)) r d),
       residueBuffer (B.spatial hn (B.restore (g.setup hp) hn (fun j => (B.H g)ᵀ *ᵥ f j)) r d)) := by
  have hz : (B.unpack g (B.outCheck p a) r d).1 = fun t =>
      simultaneousSwapSpectrumInverse B.swaps.ops (fun k => z (r,k) t) d := by
    funext t
    rw [B.unpack_outCheck_fst g hp]
    simp only [ha]
  have hf : (B.unpack g (B.outCheck p a) r d).2 = fun t =>
      simultaneousSwapSpectrumInverse B.swaps.ops (fun k => f (r,k) t) d := by
    funext t
    rw [B.unpack_outCheck_snd g hp]
    simp only [ha]
  rw [B.deposit_correct g hp,hz,hf,B.reassemble hn g hp z,B.reassemble hn g hp f]

#print axioms slim_return
end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

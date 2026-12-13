/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI

namespace AdaptiveTape.NativeFourier.Batch
open NativeGood Matrix
noncomputable section
set_option maxHeartbeats 1200000
variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
  (g : Generated p B.m) (hp : 2 < p)

theorem reassemble (z : B.Freq → Fin B.thin → Extension p B.m)
    (r : Fin B.span) (d : Fin B.S) :
    (g.setup hp).π ∘ ((B.H g)ᵀ *ᵥ (fun t =>
      simultaneousSwapSpectrumInverse B.swaps.ops (fun k => z (r, k) t) d)) =
    B.spatial hn (B.restore (g.setup hp) hn (fun j => (B.H g)ᵀ *ᵥ z j)) r d := by
  funext i
  have h := B.liftBank_inverse_swap hn (B.H g) z (g.setup hp).twoK
  have hblock : B.block hn (B.inverse hn (fun j => (B.H g)ᵀ *ᵥ z j)) i r d =
      ((B.H g)ᵀ *ᵥ (fun t =>
        simultaneousSwapSpectrumInverse B.swaps.ops (fun k => z (r, k) t) d)) i := by
    rw [← h]
    have hj := B.block_join hn
      (fun i r d => ((B.H g)ᵀ *ᵥ (fun a =>
        simultaneousSwapSpectrumInverse B.swaps.ops (fun dd => z (r, dd) a) d)) i) i r
    have := congrFun hj d
    simpa [liftBank] using this
  simp only [Function.comp_apply, spatial, restore]
  exact congrArg (g.setup hp).π hblock.symm

#print axioms reassemble
end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

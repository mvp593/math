/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimForward
import AdaptiveNativeSlimReturn

namespace AdaptiveTape.NativeFourier.Batch
open NativeGood NativeLiveFrame.Radices Matrix
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 512
variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
  (g : Generated p B.m) (hp : 2 < p)

/-- Both repaired outputs in spatial order; the only nonlocal gates are on thin rows. -/
theorem slim_exact (hs : p ≤ B.m+2) (x : Fin n → ZMod p) (r : Fin B.span) (d : Fin B.S) :
    B.slim hn (B.predict hn x) x r d =
      (residueBuffer (B.spatial hn (B.six (g.setup hp) hn x).z r d),
       residueBuffer (B.spatial hn (B.six (g.setup hp) hn x).fz r d)) := by
  let S := B.slice (g.setup hp) hn x
  exact B.slim_return hn g hp (B.decode p (B.inCheck p (B.form hn (B.predict hn x) x)))
    (fun j => (S j).solved.1) (fun j => (S j).solved.2)
    (fun u v => B.slim_decoded hn g hp hs x u v) r d

#print axioms slim_exact
end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

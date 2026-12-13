/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFourierRequest

namespace AdaptiveTape.NativeFourier.Batch
open AdaptiveTape.AstraSolve NativeGood OAI.LinearAlgebra.FiniteFourier Matrix
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 512

/-- Exact `AstraSolve.recover` readback at one physical frequency.
The input banks are the two check banks `H *ᵥ T(PX)` and `H *ᵥ T(X)`,
lifted to the extension via `ι = (g.setup hp).ι`, with
`H = repairCheck g.P.point (B.R / B.m^3)`. -/
theorem recover_correct {B : Batch} {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
    (g : Generated p B.m) (hp : 2 < p) (hs : p ≤ B.m + 2)
    (x : Fin n → ZMod p) (j : B.Freq) (a : AstraSolve.Checks)
    (hinput :
      AstraSolve.pairVec g.P.d g.P.α (B.R / B.m ^ 3) a =
        (repairCheck g.P.point (B.R / B.m ^ 3) *ᵥ
            ((g.setup hp).ι ∘ B.T hn j (B.predict hn x)),
          repairCheck g.P.point (B.R / B.m ^ 3) *ᵥ
            ((g.setup hp).ι ∘ B.T hn j x))) :
    AstraSolve.pairVec g.P.d g.P.α (B.R / B.m ^ 3)
        (AstraSolve.recover
          ((AstraSolve.Setup.context p B.m,
            AstraSolve.signs (B.swaps.sign j.2)), a)) =
      (B.slice (g.setup hp) hn x j).solved := by
  have hslice := B.request_slice hn hp hs g x j
  have hX : (g.setup hp).ι ∘ B.T hn j x = (B.slice (g.setup hp) hn x j).x := by
    funext i
    rw [B.slice_x (g.setup hp) hn x j]
    exact (B.T_map hn (g.setup hp).ι.toAddMonoidHom j x i).symm
  have hPX : (g.setup hp).ι ∘ B.T hn j (B.predict hn x) =
      (B.slice (g.setup hp) hn x j).pred * (B.slice (g.setup hp) hn x j).x := by
    have hi := B.request_intertwined hn hp hs g x j
    unfold AstraSolve.Request.Intertwined at hi
    rw [hslice] at hi
    rw [← hX]
    exact hi
  -- `recover_correct` at the request's own parameters: its slice is
  -- definitionally `(B.request …).view g.solver`, hence the Batch slice.
  have hrec := @AstraSolve.Setup.recover_correct p B.m _ g.solver
    (B.request hn hp hs x j).hm (B.request hn hp hs x j).ζ
    (B.request hn hp hs x j).σ (B.request hn hp hs x j).inputX a
  have hrec2 :
      AstraSolve.pairVec g.P.d g.P.α (B.R / B.m ^ 3)
          (AstraSolve.recover
            ((AstraSolve.Setup.context p B.m,
              AstraSolve.signs (B.swaps.sign j.2)), a)) =
        solvePass (B.slice (g.setup hp) hn x j).nodes
          (B.slice (g.setup hp) hn x j).pred (B.slice (g.setup hp) hn x j).sign
          (B.slice (g.setup hp) hn x j).bad (B.slice (g.setup hp) hn x j).room
          (AstraSolve.pairVec g.P.d g.P.α (B.R / B.m ^ 3) a) := by
    have h := hrec
    unfold AstraSolve.Request.view at hslice
    simp only [hslice] at h
    exact h
  rw [hinput, hPX, hX] at hrec2
  exact hrec2

#print axioms recover_correct
end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

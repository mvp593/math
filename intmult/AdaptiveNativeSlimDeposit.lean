/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI

namespace AdaptiveTape.NativeFourier.Batch
open NativeGood NativeLiveFrame.Radices AstraSolve OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication Code Bits Matrix
noncomputable section

variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
variable (g : Generated p B.m) (hp : 2 < p)

theorem deposit_correct (a : B.Sheet) (r : Fin B.span) (d : Fin B.S) :
    B.deposit p a r d =
      (residueBuffer ((g.setup hp).π ∘ ((B.H g)ᵀ *ᵥ (B.unpack g a r d).1)),
       residueBuffer ((g.setup hp).π ∘ ((B.H g)ᵀ *ᵥ (B.unpack g a r d).2))) := by
  have h := g.solver.finish_correct B.arity (g.setup hp).root (a r d)
  exact h

#print axioms deposit_correct

end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierBatch

open scoped Matrix

namespace AdaptiveTape.NativeFourier.Batch

variable (B : Batch) {n s : ℕ} {K : Type} [Field K]

/-- Hermite check bank: for check `a` and shift `r`, the vector over `d`
obtained by applying `H` across the shift rows `i` at each `d`. -/
def checkBank (hn : B.N = n) (H : Matrix (Fin s) (Fin B.R) K) (x : Fin n → K)
    (a : Fin s) (r : Fin B.span) (d : Fin B.S) : K :=
  (H *ᵥ (fun i => B.block hn x i r d)) a

/-- Reading the check bank at `d` (a linear map) commutes with the
`H`-combination across rows, giving the check applied to `T`. -/
theorem checkBank_read (hn : B.N = n) (H : Matrix (Fin s) (Fin B.R) K)
    (x : Fin n → K) (a : Fin s) (r : Fin B.span) (d : Fin B.S) :
    B.swaps.read d (B.checkBank hn H x a r) = (H *ᵥ B.T hn (r, d) x) a := by
  have hvec : B.checkBank hn H x a r = ∑ i, H a i • B.block hn x i r := by
    funext d'
    simp [checkBank, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  rw [hvec, map_sum]
  simp [Matrix.mulVec, dotProduct, T_apply, smul_eq_mul]

#print axioms checkBank_read

end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

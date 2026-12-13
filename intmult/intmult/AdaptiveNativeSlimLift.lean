/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierBatch
open Matrix

/-! Lift by `Hᵀ` after inverse swap-spectrum conversion (03 §4, 04 §1):
the lift commutes with inverse conversion, proved via the faithful
readouts `B.T` and linearity of `B.swaps.read`. -/
namespace AdaptiveTape.NativeFourier.Batch

variable (B : Batch) {n s : ℕ} {K : Type} [Field K]

def liftBank (hn : B.N = n) (H : Matrix (Fin s) (Fin B.R) K)
    (y : Fin s → Fin B.span → Fin B.S → K) : Fin n → K :=
  B.join hn (fun i r d => (Hᵀ *ᵥ (fun a => y a r d)) i)

theorem liftBank_inverse_swap (hn : B.N = n) (H : Matrix (Fin s) (Fin B.R) K)
    (z : B.Freq → Fin s → K) (two : (2 : K) ≠ 0) :
    B.liftBank hn H
        (fun a r => simultaneousSwapSpectrumInverse B.swaps.ops (fun d => z (r, d) a)) =
      B.inverse hn (fun j => Hᵀ *ᵥ z j) := by
  apply B.faithful hn two
  intro j
  obtain ⟨r, d⟩ := j
  funext i
  rw [B.T_apply, liftBank, B.block_join, B.T_inverse hn two]
  have hvec : (fun d' => (Hᵀ *ᵥ (fun a =>
        simultaneousSwapSpectrumInverse B.swaps.ops (fun dd => z (r, dd) a) d')) i) =
      ∑ a, H a i • simultaneousSwapSpectrumInverse B.swaps.ops (fun dd => z (r, dd) a) := by
    funext d'
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hread : ∀ a, B.swaps.read d
        (simultaneousSwapSpectrumInverse B.swaps.ops (fun dd => z (r, dd) a)) =
      z (r, d) a := fun a =>
    congrFun (simultaneousSwapSpectrum_rightInverse B.swaps.ops B.swaps.invol_ops two
      (fun dd => z (r, dd) a)) d
  rw [hvec, map_sum]
  simp only [map_smul, smul_eq_mul, hread]
  simp [Matrix.mulVec, dotProduct]

#print axioms liftBank_inverse_swap

end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

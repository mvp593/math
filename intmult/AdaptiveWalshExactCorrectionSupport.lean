/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshInverseEncode

namespace AdaptiveTape
open OAI.LinearAlgebra.FiniteFourier Matrix
open private restrictedSyndrome from OAI.LinearAlgebra.FiniteFourier.PrimeRepair

/-- With exact checks the first decode cancels the check matrix. Only one
Lagrange factor remains in the exact correction magnitude estimate. -/
theorem binaryHermiteCorrection_exact_sparse {w j s : ℕ}
    (ρ p : Fin w → ℚ) (hρ : Function.Injective ρ) (z : ℚ)
    (e : Fin j ↪ Fin w) (hjs : j ≤ s) (hsupp : ∀ i ∉ Set.range e, p i = z)
    (x : Fin w → ℚ) :
    let H := repairCheck ρ s
    let L := lagrangeCheckDecode (ρ ∘ e) hjs
    let f := Lᵀ *ᵥ fun i => (-(p (e i) + 2*z) / 2) * ((p (e i) - z) * x (e i))
    binaryHermiteCorrection ρ p z e hjs (H *ᵥ (p * x), H *ᵥ x) = (f, z • f) := by
  intro H L f
  have hl : L * H.submatrix id e = 1 := lagrangeCheckDecode_leftInverse ρ hρ hjs e
  have hr : L *ᵥ (H *ᵥ (p * x) - z • H *ᵥ x) = fun i => (p (e i) - z) * x (e i) := by
    rw [restrictedSyndrome H e x p z hsupp, Matrix.mulVec_mulVec, hl, Matrix.one_mulVec]
  change (Lᵀ *ᵥ ((fun i => -(p (e i) + 2*z) / 2) * (L *ᵥ (H *ᵥ (p*x) - z • H *ᵥ x))), _) = _
  -- Rewrite both components of the same correction pair.
  change (_, z • (Lᵀ *ᵥ ((fun i => -(p (e i) + 2*z) / 2) * (L *ᵥ (H *ᵥ (p*x) - z • H *ᵥ x))))) = _
  rw [hr]
  rfl

/-- Unsupported high check degrees are exactly zero in both solver outputs,
for arbitrary input checks, including the approximate packet readbacks. -/
theorem binaryHermiteCorrection_unused_zero {w j s : ℕ}
    (ρ p : Fin w → ℚ) (z : ℚ) (e : Fin j ↪ Fin w) (hjs : j ≤ s)
    (checks : (Fin s → ℚ) × (Fin s → ℚ)) (t : Fin s) (ht : j ≤ t.val) :
    (binaryHermiteCorrection ρ p z e hjs checks).1 t = 0 ∧
      (binaryHermiteCorrection ρ p z e hjs checks).2 t = 0 := by
  let L := lagrangeCheckDecode (ρ ∘ e) hjs
  have hzero (i : Fin j) : L i t = 0 := by
    dsimp only [L]
    rw [lagrangeCheckDecode_entry, dite_eq_right (Nat.not_lt.mpr ht)]
  have hz (v : Fin j → ℚ) : (Lᵀ *ᵥ v) t = 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hzero, zero_mul, Finset.sum_const_zero]
  constructor
  · exact hz _
  · change z * _ = _
    rw [hz, mul_zero]

#print axioms binaryHermiteCorrection_exact_sparse
#print axioms binaryHermiteCorrection_unused_zero
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

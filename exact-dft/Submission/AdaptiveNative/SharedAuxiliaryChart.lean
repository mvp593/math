/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Matrix.Mul

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Algebra of the shared auxiliary chart -/

namespace AdaptiveDFT.SharedAuxiliaryChart

/-- An inverse linear address permutation before the Fourier sum becomes
the forward transpose permutation after the sum. The pairing condition
is the definition of `pt` on the auxiliary bit coordinates. -/
theorem fourier_reindex {A R : Type*} [Fintype A] [AddCommMonoid R] [Mul R]
    (pairing : A → A → R) (p pt : A ≃ A)
    (hpair : ∀ x y, pairing x y = pairing (p x) (pt.symm y))
    (f : A → R) (y : A) :
    (∑ x : A, pairing x y * f (p x)) = ∑ x : A, pairing x (pt.symm y) * f x := by
  apply Fintype.sum_equiv p
  intro x
  rw [hpair]

open Matrix

/-- Once the destination readout is expressed in the common chart,
the chirp cancels and the occupied Walsh directions square to a scalar. -/
theorem complementary_readout {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (full selected complement chirp inversePermutation transposePermutation : Matrix ι ι R)
    (factor : R)
    (hchirp : chirp * chirp = 1)
    (hpermutation : full * inversePermutation = transposePermutation * full)
    (hsplit : full = complement * selected)
    (hsquare : selected * selected = factor • (1 : Matrix ι ι R)) :
    (full * chirp) * ((chirp * inversePermutation) * selected) =
      factor • (transposePermutation * complement) := by
  calc
    _ = (full * ((chirp * chirp) * inversePermutation)) * selected := by
      simp only [Matrix.mul_assoc]
    _ = (full * inversePermutation) * selected := by rw [hchirp, one_mul]
    _ = transposePermutation * (complement * (selected * selected)) := by
      rw [hpermutation, hsplit]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hsquare, Matrix.mul_smul, mul_one, Matrix.mul_smul]

end AdaptiveDFT.SharedAuxiliaryChart

#print axioms AdaptiveDFT.SharedAuxiliaryChart.fourier_reindex
#print axioms AdaptiveDFT.SharedAuxiliaryChart.complementary_readout
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

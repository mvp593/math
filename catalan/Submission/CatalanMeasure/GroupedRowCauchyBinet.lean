/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GroupedRowAtoms

@[expose] public section

open Finset Polynomial
open scoped BigOperators

namespace CatalanMeasure

noncomputable section

variable {n J : ℕ}

/-- Matrix obtained by replacing the rows in `S` by their atom-row linear combinations. -/
def rowSelectedAtomMatrix (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Fin n → Fin J → ℝ) (W : Fin J → Fin n → ℝ) (S : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r k => if r ∈ S then ∑ a, U r a * W a k else A r k

/-- The atom assignments on one fixed support combine into a single determinant with the
corresponding atom row sums. Repeated labels vanish through determinant alternation. -/
theorem det_rowSelectedAtomMatrix_eq_sum_support
    (A : Matrix (Fin n) (Fin n) ℝ) (U : Fin n → Fin J → ℝ)
    (W : Fin J → Fin n → ℝ) (S : Finset (Fin n)) :
    (rowSelectedAtomMatrix A U W S).det =
      ∑ f : Fin n → Option (Fin J),
        if atomSupport f = S then
          (∏ r, (f r).elim 1 (fun a => U r a)) * (rowAtomMatrix A W f).det else 0 := by
  convert (det_rowSelectedAtomMatrixRing_eq_sum_support (R := ℝ) A U W S) using 1
  · rfl
  · apply sum_congr rfl
    intro f hf
    congr 1

end
end CatalanMeasure
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

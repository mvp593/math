/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.Polynomial
import Quartic.Expansion
import Quartic.SumSquares
import Quartic.Laurent

namespace Quartic

/-- The exact quartic evaluation is the sum of squares of the v45 equations. -/
theorem P_zero_iff_rows (x : Fin 257 → ℚ) :
    P.eval₂ (Int.castRingHom ℚ) x = 0 ↔
      ∀ r ∈ v45Rows, tableEval (parameter : ℚ) x r = 0 := by
  rw [P_eval_eq_sum_squares]
  exact rational_sum_squares_eq_zero (tableEval (parameter : ℚ) x) v45Rows

/-- For each fixed input, zeros of the exact quartic are equivalent to witnesses
for the original 258-coordinate equations. The arithmetic integrality criterion
for those source equations remains a separate obligation. -/
theorem P_witness_iff_oldRows (q : ℚ) :
    (∃ y : Fin 257 → ℚ, y input = q ∧ P.eval₂ (Int.castRingHom ℚ) y = 0) ↔
    (∃ x : Fin 258 → ℚ, x 0 = q ∧ OldRows parameter x) := by
  have hparam : (parameter : ℚ) ≠ 0 := by
    rw [parameter, Int.cast_pow]
    exact pow_ne_zero _ (by norm_num)
  constructor
  · rintro ⟨y, hy, hzero⟩
    have hrows : NewRows parameter y := (P_zero_iff_rows y).mp hzero
    refine ⟨reconstruct parameter y, reconstruct_input parameter y ▸ hy,
      newRows_reconstruct parameter hparam y hrows⟩
  · rintro ⟨x, hx, hrows⟩
    have hrows' := oldRows_project parameter hparam x hrows
    refine ⟨project parameter x, project_input parameter x ▸ hx, ?_⟩
    exact (P_zero_iff_rows (project parameter x)).mpr hrows'

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

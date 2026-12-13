/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part69lmat
import Submission.PublicKnausgard.Part69core
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
namespace Distinct67.WPF
open Finset

/-- Gram entries over ℚ: `DG32 * gram(i,l) = GQ32[i][l]`. -/
theorem gq32_spec : ∀ i < 32, ∀ l < 32,
    ((GQ32.getD i []).getD l 0 : ℚ) = (DG32 : ℚ) *
      ((1 / 2 + 1 / 2 * (1 / ((i : ℚ) + 2))) * (1 / 2 + 1 / 2 * (1 / ((l : ℚ) + 2))) +
        (1 + 2 * (((i : ℚ) + 1) * ((l : ℚ) + 1) / ((i : ℚ) + (l : ℚ) + 1))) / 12) := by
  decide +kernel

/-- `Dmat32` entries. -/
theorem dmat32_entry (bd : Base) (ce : Cert) (hce : ce = D.cert) (i l : Fin 32) :
    (toProgramme32 bd ce).Dmat i l = (((GQ32.getD i []).getD l 0 : ℤ) : ℝ) / DG32 := by
  subst hce
  have ht1 : (toProgramme32 bd D.cert).taperR i = Polynomial.X ^ ((i : ℕ) + 1) := by
    show ((Polynomial.X ^ ((i : ℕ) + 1) : Polynomial ℚ).map (algebraMap ℚ ℝ)) = _
    rw [Polynomial.map_pow, Polynomial.map_X]
  have ht2 : (toProgramme32 bd D.cert).taperR l = Polynomial.X ^ ((l : ℕ) + 1) := by
    show ((Polynomial.X ^ ((l : ℕ) + 1) : Polynomial ℚ).map (algebraMap ℚ ℝ)) = _
    rw [Polynomial.map_pow, Polynomial.map_X]
  show Dgram ((toProgramme32 bd D.cert).taperR i) ((toProgramme32 bd D.cert).taperR l) (1 / 2) = _
  rw [ht1, ht2, MT.Dgram_X]
  have h := gq32_spec i i.2 l l.2
  have hDG : (DG32 : ℝ) ≠ 0 := by exact_mod_cast (show DG32 ≠ 0 by decide)
  have h' : (((GQ32.getD i []).getD l 0 : ℤ) : ℝ) =
      (DG32 : ℝ) * ((1 / 2 + 1 / 2 * (1 / ((i : ℝ) + 2))) * (1 / 2 + 1 / 2 * (1 / ((l : ℝ) + 2))) +
        (1 + 2 * (((i : ℝ) + 1) * ((l : ℝ) + 1) / ((i : ℝ) + (l : ℝ) + 1))) / 12) := by
    have hcast := congrArg (fun q : ℚ => (q : ℝ)) h
    push_cast at hcast
    exact hcast
  rw [h']
  field_simp

/-- Gram-inverse product in Finset-range form. -/
theorem ge32_range : ∀ i < 32, ∀ j < 32,
    (∑ k ∈ Finset.range 32, (GQ32.getD i []).getD k 0 * (E32num.getD k []).getD j 0) =
      (if i = j then ((DG32 * DE32 : ℕ) : ℤ) else 0) := by
  decide +kernel

/-- Inverse Gram matrix for the 16 programme. -/
theorem dinv32_eq (bd : Base) (ce : Cert) (hce : ce = D.cert) :
    (toProgramme32 bd ce).Dmat⁻¹ = Matrix.of fun i l : Fin 32 =>
      (((E32num.getD i []).getD l 0 : ℤ) : ℝ) / DE32 := by
  subst hce
  have hD : (toProgramme32 bd D.cert).Dmat = Matrix.of fun i l : Fin 32 =>
      (((GQ32.getD i []).getD l 0 : ℤ) : ℝ) / DG32 := by
    ext i l; exact dmat32_entry bd D.cert rfl i l
  rw [hD]
  apply Matrix.inv_eq_right_inv
  ext i j
  show ∑ k : Fin 32, (((GQ32.getD i []).getD k 0 : ℤ) : ℝ) / DG32 *
      ((((E32num.getD k []).getD j 0 : ℤ) : ℝ) / DE32) = (1 : Matrix (Fin 32) (Fin 32) ℝ) i j
  rw [Matrix.one_apply]
  have h := ge32_range i i.2 j j.2
  have hDG : (DG32 : ℝ) ≠ 0 := by exact_mod_cast (show DG32 ≠ 0 by decide)
  have hDE : (DE32 : ℝ) ≠ 0 := by norm_num [DE32]
  have e : (∑ k : Fin 32, (((GQ32.getD i []).getD k 0 : ℤ) : ℝ) / DG32 *
        ((((E32num.getD k []).getD j 0 : ℤ) : ℝ) / DE32)) =
      ((∑ k ∈ Finset.range 32, (GQ32.getD i []).getD k 0 * (E32num.getD k []).getD j 0 : ℤ) : ℝ) /
        (DG32 * DE32) := by
    rw [Finset.sum_range, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    field_simp
  rw [e, h]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos rfl]
    push_cast
    exact div_self (mul_ne_zero hDG hDE)
  · rw [if_neg (fun hh => hij (Fin.ext hh)), if_neg hij]
    simp

end Distinct67.WPF
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

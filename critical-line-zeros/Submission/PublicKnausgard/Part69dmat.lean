/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part69lmat
import Submission.PublicKnausgard.Part69core
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
namespace Distinct67.WPF
open Finset

/-- Gram entries over ℚ: `DG * gram(i,l) = GQ16[i][l]`. -/
theorem gq16_spec : ∀ i < 16, ∀ l < 16,
    ((GQ16.getD i []).getD l 0 : ℚ) = (DG : ℚ) *
      ((1 / 2 + 1 / 2 * (1 / ((i : ℚ) + 2))) * (1 / 2 + 1 / 2 * (1 / ((l : ℚ) + 2))) +
        (1 + 2 * (((i : ℚ) + 1) * ((l : ℚ) + 1) / ((i : ℚ) + (l : ℚ) + 1))) / 12) := by
  decide +kernel

/-- `Dmat16` entries. -/
theorem dmat16_entry (bd : Base) (ce : Cert) (hce : ce = D.cert) (i l : Fin 16) :
    (toProgramme16 bd ce).Dmat i l = (((GQ16.getD i []).getD l 0 : ℤ) : ℝ) / DG := by
  subst hce
  have ht1 : (toProgramme16 bd D.cert).taperR i = Polynomial.X ^ ((i : ℕ) + 1) := by
    show ((Polynomial.X ^ ((i : ℕ) + 1) : Polynomial ℚ).map (algebraMap ℚ ℝ)) = _
    rw [Polynomial.map_pow, Polynomial.map_X]
  have ht2 : (toProgramme16 bd D.cert).taperR l = Polynomial.X ^ ((l : ℕ) + 1) := by
    show ((Polynomial.X ^ ((l : ℕ) + 1) : Polynomial ℚ).map (algebraMap ℚ ℝ)) = _
    rw [Polynomial.map_pow, Polynomial.map_X]
  show Dgram ((toProgramme16 bd D.cert).taperR i) ((toProgramme16 bd D.cert).taperR l) (1 / 2) = _
  rw [ht1, ht2, MT.Dgram_X]
  have h := gq16_spec i i.2 l l.2
  have hDG : (DG : ℝ) ≠ 0 := by exact_mod_cast (show DG ≠ 0 by decide)
  have h' : (((GQ16.getD i []).getD l 0 : ℤ) : ℝ) =
      (DG : ℝ) * ((1 / 2 + 1 / 2 * (1 / ((i : ℝ) + 2))) * (1 / 2 + 1 / 2 * (1 / ((l : ℝ) + 2))) +
        (1 + 2 * (((i : ℝ) + 1) * ((l : ℝ) + 1) / ((i : ℝ) + (l : ℝ) + 1))) / 12) := by
    have hcast := congrArg (fun q : ℚ => (q : ℝ)) h
    push_cast at hcast
    exact hcast
  rw [h']
  field_simp

/-- Gram-inverse product in Finset-range form. -/
theorem ge16_range : ∀ i < 16, ∀ j < 16,
    (∑ k ∈ Finset.range 16, (GQ16.getD i []).getD k 0 * (E16num.getD k []).getD j 0) =
      (if i = j then ((DG * DE16 : ℕ) : ℤ) else 0) := by
  decide +kernel

/-- Inverse Gram matrix for the 16 programme. -/
theorem dinv16_eq (bd : Base) (ce : Cert) (hce : ce = D.cert) :
    (toProgramme16 bd ce).Dmat⁻¹ = Matrix.of fun i l : Fin 16 =>
      (((E16num.getD i []).getD l 0 : ℤ) : ℝ) / DE16 := by
  subst hce
  have hD : (toProgramme16 bd D.cert).Dmat = Matrix.of fun i l : Fin 16 =>
      (((GQ16.getD i []).getD l 0 : ℤ) : ℝ) / DG := by
    ext i l; exact dmat16_entry bd D.cert rfl i l
  rw [hD]
  apply Matrix.inv_eq_right_inv
  ext i j
  show ∑ k : Fin 16, (((GQ16.getD i []).getD k 0 : ℤ) : ℝ) / DG *
      ((((E16num.getD k []).getD j 0 : ℤ) : ℝ) / DE16) = (1 : Matrix (Fin 16) (Fin 16) ℝ) i j
  rw [Matrix.one_apply]
  have h := ge16_range i i.2 j j.2
  have hDG : (DG : ℝ) ≠ 0 := by exact_mod_cast (show DG ≠ 0 by decide)
  have hDE : (DE16 : ℝ) ≠ 0 := by norm_num [DE16]
  have e : (∑ k : Fin 16, (((GQ16.getD i []).getD k 0 : ℤ) : ℝ) / DG *
        ((((E16num.getD k []).getD j 0 : ℤ) : ℝ) / DE16)) =
      ((∑ k ∈ Finset.range 16, (GQ16.getD i []).getD k 0 * (E16num.getD k []).getD j 0 : ℤ) : ℝ) /
        (DG * DE16) := by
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

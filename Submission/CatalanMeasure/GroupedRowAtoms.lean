/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.AggregateCoefficient

@[expose] public section

open Finset Polynomial

namespace CatalanMeasure
noncomputable section

variable {n J : ℕ}

def rowAtomLabelsInjective (f : Fin n → Option (Fin J)) : Prop :=
  ∀ ⦃r s a⦄, f r = some a → f s = some a → r = s

local instance (f : Fin n → Option (Fin J)) : Decidable (rowAtomLabelsInjective f) :=
  Classical.propDecidable _

theorem rowAtomMatrix_det_eq_zero_of_duplicate
    (A : Matrix (Fin n) (Fin n) ℝ) (W : Fin J → Fin n → ℝ)
    (f : Fin n → Option (Fin J)) {r s : Fin n} {a : Fin J}
    (hrs : r ≠ s) (hr : f r = some a) (hs : f s = some a) :
    (rowAtomMatrix A W f).det = 0 := by
  apply Matrix.det_zero_of_row_eq hrs
  funext k
  simp [rowAtomMatrix, hr, hs]

theorem coeff_det_add_atoms_poly_rows_order_injective
    (A : Matrix (Fin n) (Fin n) ℝ) (U : Fin n → Fin J → ℝ)
    (W : Fin J → Fin n → ℝ) (m : ℕ) :
    ((Matrix.of fun r k => C (A r k) + X * C (∑ a, U r a * W a k)).det).coeff m =
      ∑ f : Fin n → Option (Fin J),
        if (atomSupport f).card = m ∧ rowAtomLabelsInjective f then
          (∏ r, (f r).elim 1 (fun a => U r a)) * (rowAtomMatrix A W f).det else 0 := by
  classical
  rw [coeff_det_add_atoms_poly_rows_order]
  apply sum_congr rfl
  intro f _
  by_cases hm : (atomSupport f).card = m
  · by_cases hi : rowAtomLabelsInjective f
    · simp [hm, hi]
    · have hdup : ∃ r s a, r ≠ s ∧ f r = some a ∧ f s = some a := by
        unfold rowAtomLabelsInjective at hi
        push_neg at hi
        rcases hi with ⟨r, s, a, hr, hs, hrs⟩
        exact ⟨r, s, a, hrs, hr, hs⟩
      obtain ⟨r, s, a, hrs, hr, hs⟩ := hdup
      have hdet := rowAtomMatrix_det_eq_zero_of_duplicate A W f hrs hr hs
      simp [hm, hi, hdet]
  · simp [hm]

/-- The injective coefficient identity partitioned by its selected row support. For each fixed
support `S`, the inner sum ranges over the atom assignments on exactly those selected rows. -/
theorem coeff_det_add_atoms_poly_rows_order_grouped_support
    (A : Matrix (Fin n) (Fin n) ℝ) (U : Fin n → Fin J → ℝ)
    (W : Fin J → Fin n → ℝ) (m : ℕ) :
    ((Matrix.of fun r k => C (A r k) + X * C (∑ a, U r a * W a k)).det).coeff m =
      ∑ S ∈ Finset.univ.powerset,
        ∑ f ∈ Finset.univ.filter (fun f : Fin n → Option (Fin J) => atomSupport f = S),
          if S.card = m ∧ rowAtomLabelsInjective f then
            (∏ r, (f r).elim 1 (fun a => U r a)) * (rowAtomMatrix A W f).det else 0 := by
  classical
  rw [coeff_det_add_atoms_poly_rows_order_injective]
  let T : (Fin n → Option (Fin J)) → ℝ := fun f =>
    if (atomSupport f).card = m ∧ rowAtomLabelsInjective f then
      (∏ r, (f r).elim 1 (fun a => U r a)) * (rowAtomMatrix A W f).det else 0
  have hpow : (Finset.univ.filter
      (fun f : Fin n → Option (Fin J) => atomSupport f ∈ Finset.univ.powerset)) =
      (Finset.univ : Finset (Fin n → Option (Fin J))) := by
    ext f
    simp
  calc
    ∑ f : Fin n → Option (Fin J), T f =
        ∑ f ∈ Finset.univ.filter (fun f : Fin n → Option (Fin J) =>
          atomSupport f ∈ Finset.univ.powerset), T f := by rw [hpow]
    _ = ∑ S ∈ Finset.univ.powerset,
          ∑ f ∈ Finset.univ.filter (fun f : Fin n → Option (Fin J) => atomSupport f = S), T f :=
        (Finset.sum_fiberwise_eq_sum_filter Finset.univ Finset.univ.powerset
          atomSupport T).symm
    _ = _ := by
      apply sum_congr rfl
      intro S hS
      apply sum_congr rfl
      intro f hf
      have hfs : atomSupport f = S := (Finset.mem_filter.mp hf).2
      simp only [T, hfs]

end
end CatalanMeasure
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.FourierVandermondeL2
public import Submission.CatalanMeasure.GroupedRowCauchyBinet

@[expose] public section

open Finset Polynomial
open CatalanMeasure.GenD.Signed.Keyhole

namespace CatalanMeasure

noncomputable section

/-- The common-grid coefficient functional lifts through a determinant column by column.
The right side keeps one full determinant, so a Vandermonde estimate can be applied jointly. -/
theorem determinant_columnwise_root_grid_identity {Q m : ℕ} (hQ : 0 < Q)
    (P : Fin m → Fin m → ℝ[X]) (d : Fin m → ℕ)
    (hd : ∀ i j, (P i j).natDegree < Q) (hdj : ∀ j, d j < Q)
    (r : Fin m → ℝ) :
    (Q : ℂ) ^ m *
        (Matrix.of fun i j => ((P i j).coeff (d j) : ℂ)).det *
          (∏ j, (r j : ℂ) ^ d j) =
      ∑ z : Fin m → Fin Q,
        (Matrix.of fun i j =>
          ((P i j).map (algebraMap ℝ ℂ)).eval
            ((r j : ℂ) * rootK Q ^ (Fin.val (z j)))).det *
          ∏ j, (rootK Q ^ (-(d j : ℤ))) ^ (Fin.val (z j)) := by
  classical
  let ζ := rootK Q
  have hperm (σ : Equiv.Perm (Fin m)) :
      (Q : ℂ) ^ m * (Equiv.Perm.sign σ : ℂ) *
          (∏ j, ((P (σ j) j).coeff (d j) : ℂ) * (r j : ℂ) ^ d j) =
        ∑ z : Fin m → Fin Q,
          (Equiv.Perm.sign σ : ℂ) *
            (∏ j,
              ((P (σ j) j).map (algebraMap ℝ ℂ)).eval
                  ((r j : ℂ) * ζ ^ (Fin.val (z j))) *
                (ζ ^ (-(d j : ℤ))) ^ Fin.val (z j)) := by
    have hprod :
        ∏ j, ((Q : ℂ) * ((P (σ j) j).coeff (d j) : ℂ) * (r j : ℂ) ^ d j) =
          ∏ j, ∑ t : Fin Q,
            ((P (σ j) j).map (algebraMap ℝ ℂ)).eval
                ((r j : ℂ) * ζ ^ (Fin.val t)) * (ζ ^ (-(d j : ℤ))) ^ (Fin.val t) := by
      apply prod_congr rfl
      intro j hj
      have hcol := coefficient_root_grid_identity (P (σ j) j) hQ
        (hd (σ j) j) (hdj j) (r j)
      rw [Fin.sum_univ_eq_sum_range
        (fun t : ℕ => ((P (σ j) j).map (algebraMap ℝ ℂ)).eval
          ((r j : ℂ) * ζ ^ t) * (ζ ^ (-(d j : ℤ))) ^ t)]
      simpa [ζ] using hcol
    calc
      _ = (Equiv.Perm.sign σ : ℂ) *
          ∏ j, ((Q : ℂ) * ((P (σ j) j).coeff (d j) : ℂ) * (r j : ℂ) ^ d j) := by
              simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
              ring
      _ = (Equiv.Perm.sign σ : ℂ) *
          ∏ j, ∑ t : Fin Q,
            ((P (σ j) j).map (algebraMap ℝ ℂ)).eval
                ((r j : ℂ) * ζ ^ (Fin.val t)) * (ζ ^ (-(d j : ℤ))) ^ (Fin.val t) := by rw [hprod]
      _ = (Equiv.Perm.sign σ : ℂ) *
          ∑ z : Fin m → Fin Q,
            ∏ j,
              ((P (σ j) j).map (algebraMap ℝ ℂ)).eval
                  ((r j : ℂ) * ζ ^ (Fin.val (z j))) *
                (ζ ^ (-(d j : ℤ))) ^ Fin.val (z j) := by rw [Fintype.prod_sum]
      _ = _ := by rw [Finset.mul_sum]
  have hdet :
      (Matrix.of fun i j => ((P i j).coeff (d j) : ℂ)).det =
        ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) *
          ∏ j, ((P (σ j) j).coeff (d j) : ℂ) := by
    simpa [Matrix.of_apply] using Matrix.det_apply' (Matrix.of fun i j =>
      ((P i j).coeff (d j) : ℂ))
  have hcoeff :
      (Q : ℂ) ^ m *
          (Matrix.of fun i j => ((P i j).coeff (d j) : ℂ)).det *
          (∏ j, (r j : ℂ) ^ d j) =
        ∑ σ : Equiv.Perm (Fin m),
          (Q : ℂ) ^ m * (Equiv.Perm.sign σ : ℂ) *
            (∏ j, ((P (σ j) j).coeff (d j) : ℂ) * (r j : ℂ) ^ d j) := by
    rw [hdet]
    calc
      _ = ((Q : ℂ) ^ m *
          (∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) *
            ∏ j, ((P (σ j) j).coeff (d j) : ℂ))) *
          (∏ j, (r j : ℂ) ^ d j) := rfl
      _ = ∑ σ : Equiv.Perm (Fin m),
          ((Q : ℂ) ^ m * ((Equiv.Perm.sign σ : ℂ) *
            ∏ j, ((P (σ j) j).coeff (d j) : ℂ))) *
            (∏ j, (r j : ℂ) ^ d j) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ σ : Equiv.Perm (Fin m),
          (Q : ℂ) ^ m * (Equiv.Perm.sign σ : ℂ) *
            (∏ j, ((P (σ j) j).coeff (d j) : ℂ) * (r j : ℂ) ^ d j) := by
        apply sum_congr rfl
        intro σ hσ
        rw [Finset.prod_mul_distrib]
        ring
  calc
    _ = ∑ σ : Equiv.Perm (Fin m),
          (Q : ℂ) ^ m * (Equiv.Perm.sign σ : ℂ) *
            (∏ j, ((P (σ j) j).coeff (d j) : ℂ) * (r j : ℂ) ^ d j) := hcoeff
    _ = ∑ σ : Equiv.Perm (Fin m),
          ∑ z : Fin m → Fin Q,
            (Equiv.Perm.sign σ : ℂ) *
              (∏ j,
                ((P (σ j) j).map (algebraMap ℝ ℂ)).eval
                    ((r j : ℂ) * ζ ^ (Fin.val (z j))) *
                  (ζ ^ (-(d j : ℤ))) ^ Fin.val (z j)) := by
      apply sum_congr rfl
      intro σ hσmem
      exact hperm σ
    _ = _ := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro z hz
      calc
        _ = (∑ σ : Equiv.Perm (Fin m),
              (Equiv.Perm.sign σ : ℂ) *
                ∏ j, ((P (σ j) j).map (algebraMap ℝ ℂ)).eval
                    ((r j : ℂ) * ζ ^ (Fin.val (z j)))) *
              ∏ j, (ζ ^ (-(d j : ℤ))) ^ Fin.val (z j) := by
          rw [Finset.sum_mul]
          apply sum_congr rfl
          intro σ hσ
          rw [Finset.prod_mul_distrib]
          ring
        _ = (Matrix.of fun i j =>
              ((P i j).map (algebraMap ℝ ℂ)).eval
                ((r j : ℂ) * ζ ^ (Fin.val (z j)))).det *
              ∏ j, (ζ ^ (-(d j : ℤ))) ^ Fin.val (z j) := by
          rw [Matrix.det_apply']
          simp [Matrix.of_apply, ζ]

/-- The columnwise root-grid coefficient identity can be summed over one fixed selected-row
support. This is the exact interface between `det_rowSelectedAtomMatrix_eq_sum_support` and the
joint root-grid estimate. -/
theorem grouped_support_columnwise_root_grid_identity {Q m n J : ℕ} (hQ : 0 < Q)
    (S : Finset (Fin n)) (P : (Fin n → Option (Fin J)) → Fin m → Fin m → ℝ[X])
    (d : Fin m → ℕ) (hd : ∀ f i j, (P f i j).natDegree < Q)
    (hdj : ∀ j, d j < Q) (r : Fin m → ℝ) :
    (Q : ℂ) ^ m *
        (∑ f ∈ Finset.univ.filter (fun f : Fin n → Option (Fin J) => atomSupport f = S),
          (Matrix.of fun i j => ((P f i j).coeff (d j) : ℂ)).det *
            ∏ j, (r j : ℂ) ^ d j) =
      ∑ z : Fin m → Fin Q,
        ∑ f ∈ Finset.univ.filter (fun f : Fin n → Option (Fin J) => atomSupport f = S),
          (Matrix.of fun i j =>
            ((P f i j).map (algebraMap ℝ ℂ)).eval
              ((r j : ℂ) * rootK Q ^ (Fin.val (z j)))).det *
            ∏ j, (rootK Q ^ (-(d j : ℤ))) ^ Fin.val (z j) := by
  classical
  let F := Finset.univ.filter (fun f : Fin n → Option (Fin J) => atomSupport f = S)
  calc
    _ = ∑ f ∈ F, (Q : ℂ) ^ m *
          (Matrix.of fun i j => ((P f i j).coeff (d j) : ℂ)).det *
            ∏ j, (r j : ℂ) ^ d j := by
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro f hf
          ring
    _ = ∑ f ∈ F, ∑ z : Fin m → Fin Q,
          (Matrix.of fun i j =>
            ((P f i j).map (algebraMap ℝ ℂ)).eval
              ((r j : ℂ) * rootK Q ^ (Fin.val (z j)))).det *
            ∏ j, (rootK Q ^ (-(d j : ℤ))) ^ Fin.val (z j) := by
          apply sum_congr rfl
          intro f hf
          exact determinant_columnwise_root_grid_identity hQ (P f) d (hd f) hdj r
    _ = _ := by rw [Finset.sum_comm]

/-- The columnwise root-grid coefficient identity can be summed over every selected-row support
of a fixed cardinality. This retains the full degree-wise coefficient before any support estimate. -/
theorem grouped_degree_columnwise_root_grid_identity {Q m n J : ℕ} (hQ : 0 < Q)
    (degree : ℕ) (P : (Fin n → Option (Fin J)) → Fin m → Fin m → ℝ[X])
    (d : Fin m → ℕ) (hd : ∀ f i j, (P f i j).natDegree < Q)
    (hdj : ∀ j, d j < Q) (r : Fin m → ℝ) :
    (Q : ℂ) ^ m *
        (∑ f ∈ Finset.univ.filter
          (fun f : Fin n → Option (Fin J) => (atomSupport f).card = degree),
          (Matrix.of fun i j => ((P f i j).coeff (d j) : ℂ)).det *
            ∏ j, (r j : ℂ) ^ d j) =
      ∑ z : Fin m → Fin Q,
        ∑ f ∈ Finset.univ.filter
          (fun f : Fin n → Option (Fin J) => (atomSupport f).card = degree),
          (Matrix.of fun i j =>
            ((P f i j).map (algebraMap ℝ ℂ)).eval
              ((r j : ℂ) * rootK Q ^ (Fin.val (z j)))).det *
            ∏ j, (rootK Q ^ (-(d j : ℤ))) ^ Fin.val (z j) := by
  classical
  let F := Finset.univ.filter
    (fun f : Fin n → Option (Fin J) => (atomSupport f).card = degree)
  calc
    _ = ∑ f ∈ F, (Q : ℂ) ^ m *
          (Matrix.of fun i j => ((P f i j).coeff (d j) : ℂ)).det *
            ∏ j, (r j : ℂ) ^ d j := by
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro f hf
          ring
    _ = ∑ f ∈ F, ∑ z : Fin m → Fin Q,
          (Matrix.of fun i j =>
            ((P f i j).map (algebraMap ℝ ℂ)).eval
              ((r j : ℂ) * rootK Q ^ (Fin.val (z j)))).det *
            ∏ j, (rootK Q ^ (-(d j : ℤ))) ^ Fin.val (z j) := by
          apply sum_congr rfl
          intro f hf
          exact determinant_columnwise_root_grid_identity hQ (P f) d (hd f) hdj r
    _ = _ := by rw [Finset.sum_comm]


/-- If a root-grid determinant has one Vandermonde factor and a common scalar bound per
coordinate, its full grid sum is controlled by the exact Fourier L² norm. -/
theorem sum_factorized_fourier_det_le {Q m : ℕ} (hQ : 0 < Q) (hmQ : m ≤ Q)
    (A : Fin Q → ℝ) (hA : ∀ z, 0 ≤ A z)
    (B : (Fin m → Fin Q) → ℝ)
    (hB : ∀ x, B x ≤ (∏ i, A (x i)) *
      ‖singleRowDet (fourierL2F Q m) x‖) :
    ∑ x : Fin m → Fin Q, B x ≤
      Real.sqrt ((∑ z : Fin Q, A z ^ 2) ^ m) *
        Real.sqrt ((Q : ℝ) ^ m * m.factorial) := by
  classical
  have hfactor :
      ∑ x : Fin m → Fin Q, (∏ i, A (x i)) ^ 2 =
        (∑ z : Fin Q, A z ^ 2) ^ m := by
    calc
      _ = ∑ x : Fin m → Fin Q, ∏ i, A (x i) ^ 2 := by
        apply sum_congr rfl
        intro x hx
        rw [Finset.prod_pow]
      _ = ∏ i : Fin m, ∑ z : Fin Q, A z ^ 2 :=
        Finset.sum_prod_piFinset (s := (Finset.univ : Finset (Fin Q)))
          (g := fun _ : Fin m => fun z : Fin Q => A z ^ 2)
      _ = _ := by
        rw [Finset.prod_const]
        simp
  have hcs := weighted_sum_fourierL2Det_le hQ hmQ
    (fun x : Fin m → Fin Q => ∏ i, A (x i))
  rw [hfactor] at hcs
  calc
    ∑ x : Fin m → Fin Q, B x ≤
        ∑ x : Fin m → Fin Q,
          (∏ i, A (x i)) * ‖singleRowDet (fourierL2F Q m) x‖ :=
      sum_le_sum fun x hx => hB x
    _ ≤ _ := hcs

end

end CatalanMeasure

end
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

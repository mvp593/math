/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.SingleAndreief
public import Submission.CatalanMeasure.QuadCircle
public import Submission.CatalanMeasure.FiniteSumCauchySchwarz
public import Submission.CatalanMeasure.GenD.Signed.Keyhole

@[expose] public section

open Finset Complex MeasureTheory Polynomial

namespace CatalanMeasure

open CatalanMeasure.GenD.Signed.Keyhole

noncomputable section

/-- Finite Cauchy coefficient extraction on any common `Q`-th root grid. The cutoff `Q`
may be chosen uniformly larger than a whole family of polynomial degrees. -/
theorem coefficient_root_grid_identity (P : ℝ[X]) {Q m : ℕ}
    (hQ : 0 < Q) (hdeg : P.natDegree < Q) (hm : m < Q) (r : ℝ) :
    (Q : ℂ) * (P.coeff m : ℂ) * (r : ℂ) ^ m =
      ∑ j ∈ range Q,
        (P.map (algebraMap ℝ ℂ)).eval ((r : ℂ) * rootK Q ^ j) *
          (rootK Q ^ (-(m : ℤ))) ^ j := by
  let ζ := rootK Q
  have hp : IsPrimitiveRoot ζ Q := by simpa [ζ] using rootK_prim hQ
  have hζ0 : ζ ≠ 0 := hp.ne_zero hQ.ne'
  have hkey : (Q : ℂ) * ((P.coeff m : ℂ) * (r : ℂ) ^ m) =
      ∑ j ∈ range Q,
        (P.map (algebraMap ℝ ℂ)).eval ((r : ℂ) * ζ ^ j) *
          (ζ ^ (-(m : ℤ))) ^ j := by
    have e1 : ∀ j, (P.map (algebraMap ℝ ℂ)).eval ((r : ℂ) * ζ ^ j) *
        (ζ ^ (-(m : ℤ))) ^ j =
          ∑ n ∈ range Q, (P.coeff n : ℂ) * (r : ℂ) ^ n *
            (ζ ^ ((n : ℤ) - m)) ^ j := by
      intro j
      rw [eval_map_eq_sum P hdeg, sum_mul]
      apply sum_congr rfl
      intro n hn
      rw [mul_pow, ← zpow_aux hζ0 j n m]
      ring
    rw [sum_congr rfl (fun j hj => e1 j), sum_comm]
    have e2 : ∀ n ∈ range Q,
        ∑ j ∈ range Q, (P.coeff n : ℂ) * (r : ℂ) ^ n *
          (ζ ^ ((n : ℤ) - m)) ^ j =
            (P.coeff n : ℂ) * (r : ℂ) ^ n *
              (if (Q : ℤ) ∣ (n : ℤ) - m then (Q : ℂ) else 0) := by
      intro n hn
      rw [← mul_sum, sum_zpow_geom hQ hp]
    rw [sum_congr rfl e2, sum_eq_single m]
    · simp [mul_comm]
    · intro n hn hnm
      rw [mem_range] at hn
      have hnd : ¬ (Q : ℤ) ∣ (n : ℤ) - m := by
        intro hd
        have habs : |(n : ℤ) - m| < Q := by rw [abs_lt]; constructor <;> omega
        have heq := Int.eq_zero_of_abs_lt_dvd hd habs
        omega
      simp [hnd, hnm]
    · intro hnotin
      exfalso
      apply hnotin
      simp [hm]
  simpa [ζ, mul_assoc] using hkey

/-- Positive-frequency rows on the finite Fourier grid. -/
def fourierL2F (Q m : ℕ) (i : Fin m) (z : Fin Q) : ℂ :=
  (Complex.exp (2 * Real.pi * Complex.I / Q)) ^ (z.val * i.val)

/-- Negative-frequency rows, represented by complementary exponents modulo Q. -/
def fourierL2G (Q m : ℕ) (i : Fin m) (z : Fin Q) : ℂ :=
  (Complex.exp (2 * Real.pi * Complex.I / Q)) ^ (z.val * (Q - i.val))


/-- The finite Fourier Vandermonde square, expressed as a determinant times its conjugate-side
counterpart. The proof uses the finite counting-measure form of the single Andreief identity. -/
theorem sum_fourierL2_double {Q m : ℕ} (hQ : 0 < Q) (hmQ : m ≤ Q) :
    ∑ x : Fin m → Fin Q,
      singleDouble (fourierL2F Q m) (fourierL2G Q m) x =
        (m.factorial : ℂ) * (Q : ℂ) ^ m := by
  classical
  let μ : Measure (Fin Q) := Measure.count
  let F : Fin m → Fin Q → ℂ := fourierL2F Q m
  let G : Fin m → Fin Q → ℂ := fourierL2G Q m
  have hint : ∀ i j, Integrable (fun z => F i z * G j z) μ := by
    intro i j
    simp only [μ, MeasureTheory.integrable_count_iff]
    exact summable_of_hasFiniteSupport (Set.finite_univ.subset (by intro z hz; exact Set.mem_univ z))
  have hentry (i j : Fin m) :
      (singleMomentMatrix μ F G) i j = if i = j then (Q : ℂ) else 0 := by
    simp only [singleMomentMatrix, Matrix.of_apply]
    rw [MeasureTheory.integral_count]
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / Q)
    have hterm (z : Fin Q) :
        F i z * G j z = ω ^ (z.val * (i.val + (Q - j.val))) := by
      simp only [F, G, fourierL2F, fourierL2G, ω]
      rw [← pow_add, Nat.mul_add]
    have hsumTerm :
        (∑ z : Fin Q, F i z * G j z) =
          ∑ z : Fin Q, ω ^ (z.val * (i.val + (Q - j.val))) := by
      apply sum_congr rfl
      intro z hz
      exact hterm z
    have hrootSum :
        (∑ z : Fin Q, ω ^ (z.val * (i.val + (Q - j.val)))) =
          if Q ∣ i.val + (Q - j.val) then (Q : ℂ) else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun z : ℕ => ω ^ (z * (i.val + (Q - j.val))))]
      exact sum_rootsOfUnity_pow hQ (i.val + (Q - j.val))
    rw [hsumTerm, hrootSum]
    have hs : i.val + (Q - j.val) < 2 * Q := by
      have hi := i.isLt
      have hj := j.isLt
      omega
    have hdiv : Q ∣ i.val + (Q - j.val) ↔ i = j := by
      rw [Nat.dvd_iff_mod_eq_zero]
      constructor
      · intro hd
        by_cases hij : i.val = j.val
        · apply Fin.ext
          exact hij
        · by_cases hlt : i.val < j.val
          · have hslt : i.val + (Q - j.val) < Q := by omega
            rw [Nat.mod_eq_of_lt hslt] at hd
            omega
          · have hjlt : j.val < i.val := by omega
            have hdecomp : i.val + (Q - j.val) = Q + (i.val - j.val) := by omega
            rw [hdecomp, Nat.add_mod] at hd
            simp [hQ.ne', Nat.mod_eq_of_lt (show i.val - j.val < Q by omega)] at hd
            omega
      · intro hij
        subst j
        have heq : i.val + (Q - i.val) = Q := by omega
        rw [heq]
        simp
    by_cases hij : i = j
    · subst j
      have hdiv' : Q ∣ i.val + (Q - i.val) := by
        exact ⟨1, by omega⟩
      simp [hdiv']
    · have hnot : ¬ Q ∣ i.val + (Q - j.val) := fun hd => hij (hdiv.mp hd)
      simp [hnot, hij]
  have hMoment : singleMomentMatrix μ F G = Matrix.diagonal (fun _ : Fin m => (Q : ℂ)) := by
    ext i j
    rw [hentry]
    simp [Matrix.diagonal]
  have houterInt : Integrable (fun x : Fin m → Fin Q => singleDouble F G x)
      (Measure.pi fun _ : Fin m => μ) := by
    have hraw := integrable_singleRaw μ F G hint
    have hsum := integrable_finsetSum
      (μ := Measure.pi fun _ : Fin m => μ) (univ : Finset (Equiv.Perm (Fin m)))
      (f := fun σ (x : Fin m → Fin Q) => singleRaw F G (x ∘ σ))
      (fun σ hσ => by
        have hi := (measurePreserving_piCongrLeft (fun _ : Fin m => μ) σ).symm.integrable_comp_of_integrable hraw
        have heq : ⇑((MeasurableEquiv.piCongrLeft (fun _ : Fin m => Fin Q) σ).symm) =
            fun x => x ∘ σ := by
          ext x i
          change (((Equiv.piCongrLeft (fun _ : Fin m => Fin Q) σ).symm x) i).val =
            (x (σ i)).val
          rw [Equiv.piCongrLeft_symm_apply]
        convert hi using 1 <;> funext x <;> simp [heq, Function.comp_def])
    refine hsum.congr (Filter.Eventually.of_forall fun x => ?_)
    exact sum_singleRaw_perm F G x
  have houter :
      (∫ x : Fin m → Fin Q, singleDouble F G x ∂Measure.pi fun _ : Fin m => μ) =
        ∑ x : Fin m → Fin Q, singleDouble F G x := by
    rw [MeasureTheory.integral_fintype houterInt]
    simp [Measure.pi_singleton, μ, Measure.real, Measure.count]
  have hmain := integral_singleDouble μ F G hint
  rw [hMoment, Matrix.det_diagonal] at hmain
  have hfactor : (∏ _i : Fin m, (Q : ℂ)) = (Q : ℂ) ^ m := by simp
  rw [houter] at hmain
  simpa [hfactor, F, G] using hmain


/-- Complementary frequencies are the conjugates on the unit circle. -/
theorem fourierL2G_eq_conj {Q m : ℕ} (hQ : 0 < Q) (hmQ : m ≤ Q) (i : Fin m) (z : Fin Q) :
    fourierL2G Q m i z = star (fourierL2F Q m i z) := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / Q)
  have hωQ : ω ^ Q = 1 := by
    have hp : IsPrimitiveRoot ω Q := by
      simpa [ω] using Complex.isPrimitiveRoot_exp Q hQ.ne'
    exact hp.pow_eq_one
  have hωnorm : ‖ω‖ = 1 := by
    rw [Complex.norm_exp]
    simp [ω, Complex.div_re]
  have hprod : fourierL2G Q m i z * fourierL2F Q m i z = 1 := by
    simp only [fourierL2G, fourierL2F]
    change ω ^ (z.val * (Q - i.val)) * ω ^ (z.val * i.val) = 1
    have hiQ : i.val ≤ Q := by omega
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hiQ, Nat.mul_comm z.val Q,
      pow_mul, hωQ, one_pow]
  have hnorm : ‖fourierL2F Q m i z‖ = 1 := by
    simp [fourierL2F, ω, norm_pow, hωnorm]
  have hGinv : fourierL2G Q m i z = (fourierL2F Q m i z)⁻¹ := by
    have hFne : fourierL2F Q m i z ≠ 0 := by
      intro hz
      rw [hz] at hnorm
      simp at hnorm
    calc
      fourierL2G Q m i z = fourierL2G Q m i z * 1 := by simp
      _ = fourierL2G Q m i z *
          (fourierL2F Q m i z * (fourierL2F Q m i z)⁻¹) := by
            rw [mul_inv_cancel₀ hFne]
      _ = (fourierL2G Q m i z * fourierL2F Q m i z) *
          (fourierL2F Q m i z)⁻¹ := by rw [mul_assoc]
      _ = (fourierL2F Q m i z)⁻¹ := by rw [hprod]; simp
  have hconjInv : star (fourierL2F Q m i z) = (fourierL2F Q m i z)⁻¹ := by
    simpa using (Complex.inv_eq_conj hnorm).symm
  exact hGinv.trans hconjInv.symm

/-- The L² identity in real norm form. -/
theorem sum_normSq_fourierL2Det {Q m : ℕ} (hQ : 0 < Q) (hmQ : m ≤ Q) :
    ∑ x : Fin m → Fin Q,
      ‖singleRowDet (fourierL2F Q m) x‖ ^ 2 = (Q : ℝ) ^ m * m.factorial := by
  classical
  let F : Fin m → Fin Q → ℂ := fourierL2F Q m
  let G : Fin m → Fin Q → ℂ := fourierL2G Q m
  have hpoint (x : Fin m → Fin Q) :
      singleDouble F G x = (‖singleRowDet F x‖ ^ 2 : ℂ) := by
    unfold singleDouble
    have hdet : singleRowDet G x = star (singleRowDet F x) := by
      change (Matrix.of fun i j => G i (x j)).det = star ((Matrix.of fun i j => F i (x j)).det)
      have hmatrix : (Matrix.of fun i j => G i (x j)) =
          (Matrix.of fun i j => F i (x j)).map (starRingEnd ℂ) := by
        ext i j
        simp [Matrix.map_apply, F, G, fourierL2G_eq_conj hQ hmQ]
      rw [hmatrix]
      exact ((starRingEnd ℂ).map_det (Matrix.of fun i j => F i (x j))).symm
    rw [hdet, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hcomplex :
      ∑ x : Fin m → Fin Q, ((‖singleRowDet F x‖ ^ 2 : ℝ) : ℂ) =
        (m.factorial : ℂ) * (Q : ℂ) ^ m := by
    calc
      ∑ x : Fin m → Fin Q, ((‖singleRowDet F x‖ ^ 2 : ℝ) : ℂ) =
          ∑ x : Fin m → Fin Q, singleDouble F G x := by
            apply sum_congr rfl
            intro x hx
            simpa only [Complex.ofReal_pow] using (hpoint x).symm
      _ = (m.factorial : ℂ) * (Q : ℂ) ^ m := by
          simpa [F, G] using sum_fourierL2_double hQ hmQ
  have hreal := congrArg Complex.re hcomplex
  norm_cast at hreal ⊢
  simpa [Nat.mul_comm] using hreal


/-- Cauchy–Schwarz bounds any scalar weight on the Fourier grid by its tuple L² norm
times the exact Vandermonde L² norm. -/
theorem weighted_sum_fourierL2Det_le {Q m : ℕ} (hQ : 0 < Q) (hmQ : m ≤ Q)
    (A : (Fin m → Fin Q) → ℝ) :
    ∑ x : Fin m → Fin Q, A x * ‖singleRowDet (fourierL2F Q m) x‖ ≤
      Real.sqrt (∑ x : Fin m → Fin Q, (A x) ^ 2) *
        Real.sqrt ((Q : ℝ) ^ m * m.factorial) := by
  classical
  have hcs := CatalanMeasure.sum_mul_le_sqrt_sum_sq_mul_sqrt_sum_sq
    (univ : Finset (Fin m → Fin Q)) A (fun x => ‖singleRowDet (fourierL2F Q m) x‖)
  rw [sum_normSq_fourierL2Det hQ hmQ] at hcs
  simpa using hcs

end
end CatalanMeasure
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

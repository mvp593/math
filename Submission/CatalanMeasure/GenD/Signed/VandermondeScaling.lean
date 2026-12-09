/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.BinomVandermonde

@[expose] public section

namespace CatalanMeasure

open Finset Polynomial Matrix

private theorem newtonRowSum (s : ℕ → ℝ) (hs : ∀ i, 0 ≤ s i) (m p k : ℕ) :
    ∑ i ∈ range m, |(newtonBasis s p * X ^ i).coeff k| ≤ ∏ l ∈ range p, (1 + s l) := by
  classical
  induction p generalizing k with
  | zero =>
    simp only [newtonBasis, range_zero, prod_empty, one_mul, coeff_X_pow]
    simp [abs_ite]
    split <;> norm_num
  | succ p ih =>
    rw [newtonBasis_succ, prod_range_succ]
    have reassoc (i : ℕ) : newtonBasis s p * (X - C (s p)) * X ^ i =
        (newtonBasis s p * X ^ i) * (X - C (s p)) := by ring
    simp_rw [reassoc]
    have hP : 0 ≤ ∏ l ∈ range p, (1 + s l) := prod_nonneg fun l _ => by linarith [hs l]
    cases k with
    | zero =>
      simp only [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, mul_neg,
        abs_neg, abs_mul, abs_of_nonneg (hs p), ← sum_mul]
      have h := ih 0
      simp only [mul_coeff_zero, abs_mul] at h
      nlinarith only [hP, mul_le_mul_of_nonneg_right h (hs p)]
    | succ k =>
      simp only [coeff_mul_X_sub_C]
      calc
        _ ≤ ∑ i ∈ range m, (|(newtonBasis s p * X ^ i).coeff k| +
              |(newtonBasis s p * X ^ i).coeff (k+1) * s p|) := sum_le_sum fun _ _ => abs_sub _ _
        _ = (∑ i ∈ range m, |(newtonBasis s p * X ^ i).coeff k|) +
              (∑ i ∈ range m, |(newtonBasis s p * X ^ i).coeff (k+1)|) * s p := by
          simp only [abs_mul, abs_of_nonneg (hs p), sum_add_distrib, ← sum_mul]
        _ ≤ _ := by
          nlinarith only [ih k, mul_le_mul_of_nonneg_right (ih (k+1)) (hs p)]

/-- Scaling all nodes keeps the exact total degree of the selected minor. -/
theorem genVandermonde_scaled {p n : ℕ} (s : Fin p → ℝ) (hs : ∀ i, 0 ≤ s i)
    {r : ℝ} (hr : 0 < r) (E : Fin p → ℕ) (hE : Function.Injective E) (hEn : ∀ i, E i < n) :
    (∏ i, r ^ E i) * |(Matrix.of fun l i : Fin p => s l ^ E i).det| ≤
      (∏ l, (1 + r * s l)) ^ (n - p) * (∏ i : Fin p, r ^ (i : ℕ)) *
      |(Matrix.vandermonde s).det| := by
  classical
  let t : Fin p → ℝ := fun i => r * s i
  let σ : ℕ → ℝ := fun k => if h : k < p then t ⟨k,h⟩ else 0
  have hσ : ∀ i, 0 ≤ σ i := by
    intro i
    dsimp [σ, t]
    split_ifs with hi
    · exact mul_nonneg hr.le (hs _)
    · exact le_rfl
  have h := genVandermonde_abs_le_of_rows t E hE hEn
    (fun k i => |(newtonBasis σ p * X ^ i).coeff k|) (fun _ _ => le_rfl)
  have hrow (k : ℕ) : ∑ i ∈ range (n-p), |(newtonBasis σ p * X ^ i).coeff k| ≤
      ∏ l : Fin p, (1 + r * s l) := by
    have h' := newtonRowSum σ hσ (n-p) p k
    rw [Finset.prod_range (fun l => 1 + σ l)] at h'
    simpa [σ, t] using h'
  have hcard : (range n \ univ.image E).card = n - p := by
    rw [card_sdiff_of_subset (fun x hx => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (hEn i)), card_range, card_image_of_injective _ hE]
    simp
  have hb := prod_le_prod₀ (s := range n \ univ.image E)
    (fun k _ => sum_nonneg fun i _ => abs_nonneg ((newtonBasis σ p * X ^ i).coeff k))
    (fun k _ => hrow k)
  rw [prod_const, hcard] at hb
  have H := h.trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  rw [← Matrix.det_vandermonde] at H
  have scale (e : Fin p → ℕ) :
      (Matrix.of fun l i : Fin p => t l ^ e i).det =
      (∏ i, r ^ e i) * (Matrix.of fun l i : Fin p => s l ^ e i).det := by
    simpa only [t, mul_pow, Matrix.of_apply] using
      Matrix.det_mul_row (fun i => r ^ e i) (Matrix.of fun l i : Fin p => s l ^ e i)
  have hv := scale (fun i => (i : ℕ))
  change (Matrix.vandermonde t).det = _ * (Matrix.vandermonde s).det at hv
  rw [scale, hv, abs_mul, abs_mul,
    abs_of_nonneg (prod_nonneg fun _ _ => pow_nonneg hr.le _),
    abs_of_nonneg (prod_nonneg fun _ _ => pow_nonneg hr.le _)] at H
  simpa only [mul_assoc] using H

/-- The excess in the sum of the separate column exponents is the triangle
`0 + 1 + ⋯ + (m - 1)`, where `m` is the number of missing exponents. -/
theorem missingExponentSum {p n : ℕ} (E : Fin p → ℕ) (hE : Function.Injective E)
    (hEn : ∀ i, E i < n) :
    (∑ k ∈ range n \ univ.image E, (n - 1 - k)) + (∑ i ∈ range p, i) =
      (∑ i, E i) + ∑ i ∈ range (n - p), i := by
  classical
  let K := range n \ univ.image E
  have hsub : univ.image E ⊆ range n := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (hEn i)
  have hcard : K.card = n - p := by
    simp [K, card_sdiff_of_subset hsub, card_image_of_injective _ hE]
  have hpn : p ≤ n := by
    simpa [card_image_of_injective _ hE] using card_le_card hsub
  have part : (∑ k ∈ K, k) + (∑ i, E i) = ∑ i ∈ range n, i := by
    have h := sum_sdiff hsub (f := id)
    simpa [K, sum_image hE.injOn] using h
  have total : (∑ k ∈ K, (n - 1 - k)) + (∑ k ∈ K, k) = (n-p) * (n-1) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _k ∈ K, (n - 1) := by
        apply sum_congr rfl
        intro k hk
        have mem := mem_range.mp (mem_sdiff.mp hk).1
        omega
      _ = _ := by simp [hcard]
  have tri (q : ℕ) : 2 * (∑ i ∈ range q, i) + q = q*q := by
    cases q with
    | zero => simp
    | succ q =>
      have h := sum_range_id_mul_two (q+1)
      simp only [Nat.add_sub_cancel] at h
      nlinarith
  change (∑ k ∈ K, (n - 1 - k)) + _ = _
  rcases n with _ | n
  · have : p = 0 := by omega
    subst p
    simp [K]
  · let m := n+1-p
    have hnm : n+1 = p+m := by dsimp [m]; omega
    have hsq : (n+1)*(n+1) = (p+m)*(p+m) := by rw [hnm]
    have hmult : m*(n+1) = m*(p+m) := by rw [hnm]
    change _ = m * (n + 1 - 1) at total
    simp only [Nat.add_sub_cancel] at total ⊢
    change _ = (∑ i, E i) + ∑ i ∈ range m, i
    nlinarith only [part, total, tri p, tri m, tri (n+1), hsq, hmult, hnm]

end CatalanMeasure
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

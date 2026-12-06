/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.MinorPrecision
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace IntegerFactoring

open scoped BigOperators Matrix

variable {ι : Type*} [Fintype ι]

private theorem abs_mulVec_le_of_rows (A : Matrix ι ι ℝ) (z : ι → ℝ) (i : ι) {M Z : ℝ}
    (hZ : 0 ≤ Z) (hrow : ∑ j, |A i j| ≤ M) (hz : ∀ j, |z j| ≤ Z) :
    |(A *ᵥ z) i| ≤ M * Z := by
  rw [Matrix.mulVec, dotProduct]
  calc
    _ ≤ ∑ j, |A i j * z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * Z := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * Z := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hrow hZ

variable [DecidableEq ι]

private theorem abs_det_le_of_entries (A : Matrix ι ι ℝ) {H : ℝ}
    (hentry : ∀ i j, |A i j| ≤ H) :
    |A.det| ≤ ((Fintype.card ι).factorial : ℝ) * H ^ Fintype.card ι := by
  classical
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, H ^ Fintype.card ι := by
      refine Finset.sum_le_sum (fun σ _ => ?_)
      rw [abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one, one_mul, Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hentry (σ i) i)).trans_eq (by simp)
    _ = _ := by simp [Fintype.card_perm]

/-- An entry envelope and a positive determinant margin bound the inverse
row sums by the adjugate formula. -/
theorem roundedMinor_inverse_bound (B : Matrix ι ι ℝ) {H g : ℝ}
    (hH : 1 ≤ H) (hg : 0 < g) (hentry : ∀ i j, |B i j| ≤ H) (hdet : g ≤ |B.det|) :
    B⁻¹ * B = 1 ∧
      ∀ i, ∑ j, |B⁻¹ i j| ≤ (Fintype.card ι : ℝ) *
        (((Fintype.card ι).factorial : ℝ) * H ^ Fintype.card ι / g) := by
  have hpos := hg.trans_le hdet
  have hnum : 0 ≤ ((Fintype.card ι).factorial : ℝ) * H ^ Fintype.card ι := by
    have hH0 : 0 ≤ H := zero_le_one.trans hH
    positivity
  refine ⟨B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr (abs_pos.mp hpos)), fun i => ?_⟩
  have hadj (j : ι) : |B.adjugate i j| ≤ ((Fintype.card ι).factorial : ℝ) * H ^ Fintype.card ι := by
    rw [Matrix.adjugate_apply]
    apply abs_det_le_of_entries
    intro r c
    by_cases hr : r = j
    · subst r
      rw [Matrix.updateRow_self]
      by_cases hc : c = i
      · subst c
        simpa using hH
      · simpa [Pi.single_eq_of_ne hc] using (zero_le_one.trans hH)
    · simpa [Matrix.updateRow_ne hr] using hentry r c
  have hEach (j : ι) : |B⁻¹ i j| ≤ ((Fintype.card ι).factorial : ℝ) * H ^ Fintype.card ι / g := by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul, abs_mul, abs_inv, ← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right (hadj j) hpos.le).trans (div_le_div_of_nonneg_left hnum hg hdet)
  calc
    _ ≤ ∑ _j : ι, ((Fintype.card ι).factorial : ℝ) * H ^ Fintype.card ι / g :=
      Finset.sum_le_sum (fun j _ => hEach j)
    _ = _ := by simp

/-- The same inverse envelope bounds coordinates of the exact solution
directly from the size of the affine right-hand side. -/
theorem exactMinor_solution_bound (B : Matrix ι ι ℝ) (x b : ι → ℝ) {H g S : ℝ}
    (hH : 1 ≤ H) (hg : 0 < g) (hentry : ∀ i j, |B i j| ≤ H) (hdet : g ≤ |B.det|)
    (hS : 0 ≤ S) (hb : ∀ i, |b i| ≤ S) (hEq : B *ᵥ x = b) :
    ∀ i, |x i| ≤ (Fintype.card ι : ℝ) * (((Fintype.card ι).factorial : ℝ) * H ^ Fintype.card ι / g) * S := by
  obtain ⟨hinv, hrows⟩ := roundedMinor_inverse_bound B hH hg hentry hdet
  have hx : B⁻¹ *ᵥ b = x := by
    rw [← hEq, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  intro i
  rw [← hx]
  exact abs_mulVec_le_of_rows _ _ _ hS (hrows i) hb

theorem minorIndexBits_spec (dimension entryBits gapBits : Nat) {g : ℝ}
    (hg : 1 / (2 : ℝ) ^ gapBits ≤ g) :
    let H := (2 : ℝ) ^ entryBits
    let index := minorIndexBits dimension entryBits gapBits
    (dimension.factorial : ℝ) * H ^ dimension / g ≤ (2 : ℝ) ^ index ∧
    (dimension : ℝ) * ((dimension.factorial : ℝ) * H ^ dimension / g) ≤
      (2 : ℝ) ^ (dimension.size + index) := by
  intro H index
  have hdim : (dimension : ℝ) ≤ (2 : ℝ) ^ dimension.size := by
    exact_mod_cast (Nat.lt_size_self dimension).le
  have hfac : (dimension.factorial : ℝ) ≤ ((2 : ℝ) ^ dimension.size) ^ dimension := by
    have h := Nat.factorial_le_pow dimension
    have h' : (dimension.factorial : ℝ) ≤ (dimension : ℝ) ^ dimension := by exact_mod_cast h
    exact h'.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hdim _)
  have hnum : (dimension.factorial : ℝ) * H ^ dimension ≤
      (2 : ℝ) ^ (dimension * (dimension.size + entryBits)) := by
    calc
      _ ≤ ((2 : ℝ) ^ dimension.size) ^ dimension * H ^ dimension :=
        mul_le_mul_of_nonneg_right hfac (by dsimp [H]; positivity)
      _ = _ := by
        change _ = (2 : ℝ) ^ (dimension * (dimension.size + entryBits))
        rw [Nat.mul_comm dimension, pow_mul, pow_add, mul_pow]
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ gapBits := by positivity
  have hg' : 0 < g := hpos.trans_le hg
  have hindex : (dimension.factorial : ℝ) * H ^ dimension / g ≤ (2 : ℝ) ^ index := by
    calc
      _ ≤ (2 : ℝ) ^ (dimension * (dimension.size + entryBits)) / g :=
        div_le_div_of_nonneg_right hnum hg'.le
      _ ≤ (2 : ℝ) ^ (dimension * (dimension.size + entryBits)) / (1 / (2 : ℝ) ^ gapBits) :=
        div_le_div_of_nonneg_left (by positivity) hpos hg
      _ = _ := by
        rw [div_div_eq_mul_div, div_one, ← pow_add] <;> rfl
  refine ⟨hindex, ?_⟩
  rw [pow_add]
  exact mul_le_mul hdim hindex (by dsimp [H]; positivity) (by positivity)

/-- Bound an approximate preimage by the inverse of the exact minor. -/
theorem roundedMinor_preimage_bound (B C R : Matrix ι ι ℝ) (z : ι → ℝ) {M eps δ : ℝ}
    (heps : 0 ≤ eps) (hδ : 0 ≤ δ) (hinv : R * B = 1)
    (hrows : ∀ i, ∑ j, |R i j| ≤ M) (hentry : ∀ i j, |C i j - B i j| ≤ eps)
    (hsmall : M * Fintype.card ι * eps ≤ 1 / 2)
    (hresidual : ∀ i, |(C *ᵥ z) i| ≤ δ) :
    ∀ i, |z i| ≤ 2 * M * δ := by
  intro i
  obtain ⟨k, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => |z j|) ⟨i, Finset.mem_univ i⟩
  let Z := |z k|
  have hZ : 0 ≤ Z := abs_nonneg _
  have hz (j : ι) : |z j| ≤ Z := hmax j (Finset.mem_univ j)
  have hpert (j : ι) : |((C - B) *ᵥ z) j| ≤ ((Fintype.card ι : ℝ) * eps) * Z := by
    apply abs_mulVec_le_of_rows _ _ _ hZ ?_ hz
    calc
      _ ≤ ∑ _l : ι, eps := Finset.sum_le_sum (fun l _ => hentry j l)
      _ = _ := by simp
  have hB : B *ᵥ z = C *ᵥ z - (C - B) *ᵥ z := by rw [Matrix.sub_mulVec]; abel
  have hb (j : ι) : |(B *ᵥ z) j| ≤ δ + (Fintype.card ι : ℝ) * eps * Z := by
    rw [hB, Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add (hresidual j) (hpert j))
  have hProd : 0 ≤ (Fintype.card ι : ℝ) * eps * Z := mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) heps) hZ
  have h := abs_mulVec_le_of_rows R (B *ᵥ z) k (add_nonneg hδ hProd) (hrows k) hb
  rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at h
  change Z ≤ M * (δ + (Fintype.card ι : ℝ) * eps * Z) at h
  rw [show M * (δ + (Fintype.card ι : ℝ) * eps * Z) =
    M * δ + (M * Fintype.card ι * eps) * Z by ring] at h
  have hc := mul_le_mul_of_nonneg_right hsmall hZ
  exact (hz i).trans (by linarith only [h, hc])

theorem roundedMinor_det_ne_zero (B C R : Matrix ι ι ℝ) {M eps : ℝ}
    (heps : 0 ≤ eps) (hinv : R * B = 1)
    (hrows : ∀ i, ∑ j, |R i j| ≤ M) (hentry : ∀ i j, |C i j - B i j| ≤ eps)
    (hsmall : M * Fintype.card ι * eps ≤ 1 / 2) : C.det ≠ 0 := by
  intro hdet
  obtain ⟨z, hne, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hne
  funext i
  have h := roundedMinor_preimage_bound B C R z heps (le_refl (0 : ℝ)) hinv hrows hentry hsmall
    (by intro j; simp [hz]) i
  exact abs_eq_zero.mp (le_antisymm (by simpa using h) (abs_nonneg _))

/-- Apply the preimage bound to the difference of the two solutions. The
residual depends on the size of the exact coordinates and the input errors. -/
theorem roundedMinor_solution_error (B C R : Matrix ι ι ℝ) (x y b c : ι → ℝ) {M eps δ X : ℝ}
    (heps : 0 ≤ eps) (hδ : 0 ≤ δ) (hX : 0 ≤ X) (hinv : R * B = 1)
    (hrows : ∀ i, ∑ j, |R i j| ≤ M) (hentry : ∀ i j, |C i j - B i j| ≤ eps)
    (hsmall : M * Fintype.card ι * eps ≤ 1 / 2) (hExact : B *ᵥ x = b) (hRounded : C *ᵥ y = c)
    (hcoord : ∀ i, |x i| ≤ X) (hrhs : ∀ i, |c i - b i| ≤ δ) :
    ∀ i, |y i - x i| ≤ 2 * M * (δ + Fintype.card ι * eps * X) := by
  have hEq : C *ᵥ (y - x) = (c - b) - (C - B) *ᵥ x := by
    rw [Matrix.mulVec_sub, Matrix.sub_mulVec, hExact, hRounded]
    abel
  have hn : 0 ≤ δ + (Fintype.card ι : ℝ) * eps * X := add_nonneg hδ
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) heps) hX)
  have hresidual (i : ι) : |(C *ᵥ (y - x)) i| ≤ δ + Fintype.card ι * eps * X := by
    rw [hEq, Pi.sub_apply, Pi.sub_apply]
    refine (abs_sub _ _).trans (add_le_add (hrhs i) ?_)
    apply abs_mulVec_le_of_rows _ _ _ hX ?_ hcoord
    calc
      _ ≤ ∑ _j : ι, eps := Finset.sum_le_sum (fun j _ => hentry i j)
      _ = _ := by simp
  exact roundedMinor_preimage_bound B C R (y - x) heps hn hinv hrows hentry hsmall hresidual

theorem minorObservationPrecision_spec {M X n : ℝ} {m x d t : Nat}
    (hM0 : 0 ≤ M) (hN0 : 0 ≤ n) (hM : M ≤ (2 : ℝ) ^ m)
    (hX : X ≤ (2 : ℝ) ^ x) (hN : n ≤ (2 : ℝ) ^ d) :
    let eps := 1 / (2 : ℝ) ^ minorObservationPrecision m x d t
    M * n * eps ≤ 1 / 2 ∧ 2 * M * (eps + n * eps * X) ≤ 1 / (2 : ℝ) ^ t := by
  let P := minorObservationPrecision m x d t
  have hP : 0 < (2 : ℝ) ^ P := pow_pos (by norm_num) _
  have hMN : M * n ≤ (2 : ℝ) ^ (m + d) := by
    rw [pow_add]
    exact mul_le_mul hM hN hN0 (by positivity)
  have hfirst : 2 * (M * n) ≤ (2 : ℝ) ^ P := by
    calc
      _ ≤ 2 * (2 : ℝ) ^ (m + d) := mul_le_mul_of_nonneg_left hMN (by norm_num)
      _ = (2 : ℝ) ^ (m + d + 1) := by rw [pow_succ]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by
        change m + d + 1 ≤ m + (d + x) + 2 + t
        omega)
  have hNX : n * X ≤ (2 : ℝ) ^ (d + x) := by
    rw [pow_add]
    exact (mul_le_mul_of_nonneg_left hX hN0).trans (mul_le_mul_of_nonneg_right hN (by positivity))
  have hpow1 : (1 : ℝ) ≤ 2 ^ (d + x) := one_le_pow₀ (by norm_num)
  have hsecond : 1 + n * X ≤ (2 : ℝ) ^ (d + x + 1) := by
    rw [pow_succ]
    linarith only [hNX, hpow1]
  have hnum : 2 * M * (1 + n * X) ≤ (2 : ℝ) ^ (m + (d + x) + 2) := by
    calc
      _ ≤ 2 * M * (2 : ℝ) ^ (d + x + 1) := mul_le_mul_of_nonneg_left hsecond (by positivity)
      _ ≤ 2 * (2 : ℝ) ^ m * (2 : ℝ) ^ (d + x + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num)) (by positivity)
      _ = (2 : ℝ) ^ (1 + m + (d + x + 1)) := by simp only [pow_add, pow_one]
      _ = _ := by congr 1; omega
  constructor
  · change M * n * (1 / (2 : ℝ) ^ P) ≤ 1 / 2
    rw [mul_one_div]
    exact (div_le_div_iff₀ hP (by norm_num)).mpr (by simpa [mul_comm] using hfirst)
  · change 2 * M * (1 / (2 : ℝ) ^ P + n * (1 / (2 : ℝ) ^ P) * X) ≤ 1 / (2 : ℝ) ^ t
    rw [show 2 * M * (1 / (2 : ℝ) ^ P + n * (1 / (2 : ℝ) ^ P) * X) =
      (2 * M * (1 + n * X)) / (2 : ℝ) ^ P by ring]
    apply (div_le_div_iff₀ hP (by positivity)).mpr
    rw [one_mul, show (2 : ℝ) ^ P = (2 : ℝ) ^ (m + (d + x) + 2) * (2 : ℝ) ^ t from pow_add ..]
    exact mul_le_mul_of_nonneg_right hnum (by positivity)

/-- A determinant margin and binary size envelopes suffice to choose the
precision at which a rounded minor remains nonsingular and its solution is close. -/
theorem roundedMinor_dyadic_certificate (B C : Matrix ι ι ℝ) (x b c : ι → ℝ)
    {H g : ℝ} {inverseBits coordinateBits dimensionBits toleranceBits : Nat}
    (hH : 1 ≤ H) (hg : 0 < g) (hB : ∀ i j, |B i j| ≤ H) (hdet : g ≤ |B.det|)
    (hInverse : (Fintype.card ι : ℝ) * (((Fintype.card ι).factorial : ℝ) * H ^ Fintype.card ι / g) ≤
      (2 : ℝ) ^ inverseBits)
    (hcoord : ∀ i, |x i| ≤ (2 : ℝ) ^ coordinateBits)
    (hDim : (Fintype.card ι : ℝ) ≤ (2 : ℝ) ^ dimensionBits)
    (hEq : B *ᵥ x = b)
    (hClose : let P := minorObservationPrecision inverseBits coordinateBits dimensionBits toleranceBits
      ∀ i j, |C i j - B i j| ≤ 1 / (2 : ℝ) ^ P)
    (hRhs : let P := minorObservationPrecision inverseBits coordinateBits dimensionBits toleranceBits
      ∀ i, |c i - b i| ≤ 1 / (2 : ℝ) ^ P) :
    C.det ≠ 0 ∧ ∀ y, C *ᵥ y = c → ∀ i, |y i - x i| ≤ 1 / (2 : ℝ) ^ toleranceBits := by
  let M := (Fintype.card ι : ℝ) * (((Fintype.card ι).factorial : ℝ) * H ^ Fintype.card ι / g)
  let E := 1 / (2 : ℝ) ^ minorObservationPrecision inverseBits coordinateBits dimensionBits toleranceBits
  have hM : 0 ≤ M := by
    have hH0 : 0 ≤ H := zero_le_one.trans hH
    dsimp [M]
    positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hX : 0 ≤ (2 : ℝ) ^ coordinateBits := by positivity
  obtain ⟨hInv, hRows⟩ := roundedMinor_inverse_bound B hH hg hB hdet
  obtain ⟨hsmall, herror⟩ := minorObservationPrecision_spec (t := toleranceBits) hM
    (Nat.cast_nonneg (Fintype.card ι)) hInverse (le_refl ((2 : ℝ) ^ coordinateBits)) hDim
  refine ⟨roundedMinor_det_ne_zero B C B⁻¹ hE hInv hRows hClose hsmall, fun y hy i => ?_⟩
  exact (roundedMinor_solution_error B C B⁻¹ x y b c hE hE hX hInv hRows hClose hsmall
    hEq hy hcoord hRhs i).trans herror

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

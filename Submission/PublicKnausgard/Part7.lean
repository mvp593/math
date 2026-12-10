/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part6
import Lean
section Src_BHB_SW_ZeroFree

open Complex

noncomputable section

namespace BHB.SW

theorem pow_four_ge_of_three_four_one {A B L s C D : ℝ} (hs : 0 < s) (hC : 0 < C) (hD : 0 < D)
    (hA0 : 0 ≤ A) (hA : A ≤ C / s) (hB0 : 0 ≤ B) (hB : B ≤ D)
    (h : 1 ≤ A ^ 3 * L ^ 4 * B) : s ^ 3 / (C ^ 3 * D) ≤ L ^ 4 := by
  have hA3 : A ^ 3 ≤ (C / s) ^ 3 := pow_le_pow_left₀ hA0 hA 3
  have hL4 : 0 ≤ L ^ 4 := by positivity
  have hCs : 0 ≤ (C / s) ^ 3 := by positivity
  have h1 : A ^ 3 * L ^ 4 * B ≤ (C / s) ^ 3 * L ^ 4 * D := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right hA3 hL4) hB hB0 (by positivity)
  have h2 : 1 ≤ (C / s) ^ 3 * L ^ 4 * D := le_trans h h1
  have h3 : (C / s) ^ 3 * L ^ 4 * D * s ^ 3 = L ^ 4 * (C ^ 3 * D) := by
    field_simp
  have hs3 : 0 < s ^ 3 := by positivity
  rw [div_le_iff₀ (by positivity)]
  calc s ^ 3 = 1 * s ^ 3 := (one_mul _).symm
    _ ≤ (C / s) ^ 3 * L ^ 4 * D * s ^ 3 := mul_le_mul_of_nonneg_right h2 hs3.le
    _ = L ^ 4 * (C ^ 3 * D) := h3

theorem three_four_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ)
    (t : ℝ) :
    1 ≤ ‖(1 : DirichletCharacter ℂ q).LFunction (σ : ℂ)‖ ^ 3 * ‖χ.LFunction (σ + t * I)‖ ^ 4
      * ‖(χ ^ 2).LFunction (σ + ((2 * t : ℝ) : ℂ) * I)‖ := by
  have h := χ.norm_LFunction_product_ge_one (x := σ - 1) (by linarith) t
  rw [norm_mul, norm_mul, norm_pow, norm_pow] at h
  have e1 : (1 : ℂ) + ((σ - 1 : ℝ) : ℂ) = (σ : ℂ) := by
    push_cast
    ring
  rw [e1] at h
  have e2 : (σ : ℂ) + I * t = σ + t * I := by ring
  have e3 : (σ : ℂ) + 2 * I * t = σ + ((2 * t : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [e2, e3] at h
  exact h

theorem ell_two_mul_le (q : ℕ) [NeZero q] (t : ℝ) : ell q (2 * t) ≤ 2 * ell q t := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have ht : 0 ≤ |t| := abs_nonneg t
  have hX : 2 ≤ (q : ℝ) * (|t| + 2) := by nlinarith
  have h2 : 2 * Real.log ((q : ℝ) * (|t| + 2)) = Real.log (((q : ℝ) * (|t| + 2)) ^ 2) := by
    rw [Real.log_pow]
    norm_num
  unfold ell
  rw [abs_mul, abs_two, h2]
  apply Real.log_le_log (by positivity)
  nlinarith

theorem ell_pos (q : ℕ) [NeZero q] (t : ℝ) : 0 < ell q t :=
  lt_of_lt_of_le (Real.log_pos (by norm_num)) (log_two_le_ell q t)

theorem norm_LFunction_ge_of_one_lt : ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (σ t : ℝ), 1 < σ → σ ≤ 2 →
      c * (σ - 1) ≤ ‖χ.LFunction (σ + t * I)‖ := by
  obtain ⟨C, hC, hT1⟩ := norm_LFunction_le_of_one_lt
  refine ⟨1 / C, by positivity, fun q _ χ σ t hσ hσ2 => ?_⟩
  have h341 := three_four_one χ hσ t
  have hre1 : ((σ : ℂ)).re = σ := ofReal_re σ
  have hre2 : ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I).re = σ := by simp
  have hA := hT1 q (1 : DirichletCharacter ℂ q) (σ : ℂ) (by rw [hre1]; exact hσ)
    (by rw [hre1]; exact hσ2)
  have hB := hT1 q (χ ^ 2) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) (by rw [hre2]; exact hσ)
    (by rw [hre2]; exact hσ2)
  rw [hre1] at hA
  rw [hre2] at hB
  have hs : 0 < σ - 1 := by linarith
  have key := pow_four_ge_of_three_four_one hs hC (div_pos hC hs) (norm_nonneg _) hA
    (norm_nonneg _) hB h341
  have e : (σ - 1) ^ 3 / (C ^ 3 * (C / (σ - 1))) = (1 / C * (σ - 1)) ^ 4 := by
    field_simp
  rw [e] at key
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num)).mp key

theorem norm_LFunction_pow_four_ge : ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ σ t : ℝ, 1 < σ → σ ≤ 2 →
      c ^ 4 * ((σ - 1) ^ 3 * mfac χ t / ell q t ^ 2) ≤ ‖χ.LFunction (σ + t * I)‖ ^ 4 := by
  obtain ⟨C, hC, hT1⟩ := norm_LFunction_le_of_one_lt
  obtain ⟨C₁, hC₁, hU1⟩ := norm_LFunction_le_ell
  obtain ⟨C₄, hC₄, hT4⟩ := norm_LFunction_one_le
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C ^ 3 * (2 * C₁ + 4 * C₄) := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hK]
    positivity
  have hKA : C ^ 3 * (2 * C₁) ≤ K := by
    rw [hK]
    have : 0 ≤ C ^ 3 * (4 * C₄) := by positivity
    nlinarith
  have hKB : C ^ 3 * (4 * C₄) ≤ K := by
    rw [hK]
    have : 0 ≤ C ^ 3 * (2 * C₁) := by positivity
    nlinarith
  have hc0 : 0 < min 1 (1 / K) := by positivity
  have hc4 : (min 1 (1 / K)) ^ 4 ≤ 1 / K :=
    le_trans (pow_le_of_le_one hc0.le (min_le_left _ _) (by norm_num)) (min_le_right _ _)
  refine ⟨min 1 (1 / K), hc0, fun q _ χ hχ σ t hσ hσ2 => ?_⟩
  generalize min 1 (1 / K) = c at hc0 hc4
  have hℓ1 : 1 < ell q t := one_lt_ell hχ t
  have hm0 : 0 ≤ mfac χ t := mfac_nonneg χ t
  have hs : 0 < σ - 1 := by linarith
  have h341 := three_four_one χ hσ t
  have hre1 : ((σ : ℂ)).re = σ := ofReal_re σ
  have hre2 : ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I).re = σ := by simp
  have him2 : ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I).im = 2 * t := by simp
  have hA := hT1 q (1 : DirichletCharacter ℂ q) (σ : ℂ) (by rw [hre1]; exact hσ)
    (by rw [hre1]; exact hσ2)
  rw [hre1] at hA
  have hℓ2 : ell q (2 * t) ≤ 2 * ell q t := ell_two_mul_le q t
  have hℓ2pos : 0 < ell q (2 * t) := ell_pos q (2 * t)

  suffices hmain : 1 / K * ((σ - 1) ^ 3 * mfac χ t / ell q t ^ 2)
      ≤ ‖χ.LFunction (σ + t * I)‖ ^ 4 by
    refine le_trans ?_ hmain
    apply mul_le_mul_of_nonneg_right hc4
    positivity
  generalize ell q t = ℓ at *
  have hℓ0 : 0 < ℓ := by linarith
  by_cases hsq : χ ^ 2 = 1
  ·
    have hm : mfac χ t = min |t| 1 := mfac_of_sq_eq_one hsq t
    by_cases ht : t = 0
    · have : mfac χ t = 0 := by
        rw [hm, ht]
        simp
      rw [this]
      simp only [mul_zero, zero_div]
      positivity
    · have habs : 0 < |t| := abs_pos.mpr ht
      have hmpos : 0 < mfac χ t := by
        rw [hm]
        exact lt_min habs one_pos
      have hB := hT4 q σ (2 * t) hσ hσ2 (by simpa using ht)
      rw [← hsq] at hB
      have hmin : mfac χ t ≤ min |2 * t| 1 := by
        rw [hm]
        apply min_le_min_right
        rw [abs_mul, abs_two]
        linarith
      have hB' : ‖(χ ^ 2).LFunction ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)‖
          ≤ C₄ * (2 * ℓ) ^ 2 / mfac χ t := by
        refine le_trans hB ?_
        have h1 : ell q (2 * t) ^ 2 ≤ (2 * ℓ) ^ 2 := pow_le_pow_left₀ hℓ2pos.le hℓ2 2
        calc C₄ * ell q (2 * t) ^ 2 / min |2 * t| 1
            ≤ C₄ * (2 * ℓ) ^ 2 / min |2 * t| 1 := by gcongr
          _ ≤ C₄ * (2 * ℓ) ^ 2 / mfac χ t :=
            div_le_div_of_nonneg_left (by positivity) hmpos hmin
      have hD : 0 < C₄ * (2 * ℓ) ^ 2 / mfac χ t := by positivity
      have key := pow_four_ge_of_three_four_one hs hC hD (norm_nonneg _) hA
        (norm_nonneg _) hB' h341
      refine le_trans ?_ key
      have e : (σ - 1) ^ 3 / (C ^ 3 * (C₄ * (2 * ℓ) ^ 2 / mfac χ t))
          = 1 / (C ^ 3 * (4 * C₄)) * ((σ - 1) ^ 3 * mfac χ t / ℓ ^ 2) := by
        field_simp
        ring
      rw [e]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact one_div_le_one_div_of_le (by positivity) hKB
  ·
    have hm : mfac χ t = 1 := mfac_of_sq_ne_one hsq t
    rw [hm]
    have hB := hU1 q (χ ^ 2) hsq ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) (by
      rw [hre2, him2]
      have : 0 < 1 / (2 * ell q (2 * t)) := by positivity
      linarith)
    rw [him2] at hB
    have hB' : ‖(χ ^ 2).LFunction ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)‖ ≤ C₁ * (2 * ℓ) :=
      le_trans hB (by gcongr)
    have hD : 0 < C₁ * (2 * ℓ) := by positivity
    have key := pow_four_ge_of_three_four_one hs hC hD (norm_nonneg _) hA
      (norm_nonneg _) hB' h341
    refine le_trans ?_ key
    have e : (σ - 1) ^ 3 / (C ^ 3 * (C₁ * (2 * ℓ)))
        = 1 / (C ^ 3 * (2 * C₁)) * ((σ - 1) ^ 3 * 1 / ℓ) := by
      field_simp
    rw [e]
    have h1 : (σ - 1) ^ 3 * 1 / ℓ ^ 2 ≤ (σ - 1) ^ 3 * 1 / ℓ := by
      apply div_le_div_of_nonneg_left (by positivity) hℓ0
      nlinarith
    calc 1 / K * ((σ - 1) ^ 3 * 1 / ℓ ^ 2)
        ≤ 1 / (C ^ 3 * (2 * C₁)) * ((σ - 1) ^ 3 * 1 / ℓ ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact one_div_le_one_div_of_le (by positivity) hKA
      _ ≤ 1 / (C ^ 3 * (2 * C₁)) * ((σ - 1) ^ 3 * 1 / ℓ) := by
          apply mul_le_mul_of_nonneg_left h1 (by positivity)

theorem norm_LFunction_ge_near_one_line : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ σ t : ℝ,
      1 - c * mfac χ t / ell q t ^ 10 ≤ σ → σ ≤ 2 →
        c * mfac χ t / ell q t ^ 8 ≤ ‖χ.LFunction (σ + t * I)‖ := by
  obtain ⟨cZ, hcZ, hZ1⟩ := norm_LFunction_pow_four_ge
  obtain ⟨C₂, hC₂, hU2⟩ := norm_deriv_LFunction_le

  obtain ⟨κ, hκ0, hκ2, hκC⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ κ ≤ cZ / (4 * C₂) :=
    ⟨min (1 / 2) (cZ / (4 * C₂)), by positivity, min_le_left _ _, min_le_right _ _⟩
  have hκ4 : κ ^ 4 ≤ 1 / 4 := by
    have h1 : κ ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ hκ0.le hκ2 4
    norm_num at h1
    linarith
  have hκC' : 4 * C₂ * κ ≤ cZ := by
    rw [le_div_iff₀ (by positivity)] at hκC
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (κ ^ 4) (cZ * κ ^ 3 / 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  have hcA : c ≤ κ ^ 4 := by
    rw [hc]
    exact min_le_left _ _
  have hcB : c ≤ cZ * κ ^ 3 / 2 := by
    rw [hc]
    exact min_le_right _ _
  refine ⟨c, hc0, by linarith, fun q _ χ hχ σ t hσ hσ2 => ?_⟩
  have hℓ1 : 1 < ell q t := one_lt_ell hχ t
  have hm0 : 0 ≤ mfac χ t := mfac_nonneg χ t
  have hm1 : mfac χ t ≤ 1 := mfac_le_one χ t
  have hZ1' : ∀ σ' : ℝ, 1 < σ' → σ' ≤ 2 →
      cZ ^ 4 * ((σ' - 1) ^ 3 * mfac χ t / ell q t ^ 2) ≤ ‖χ.LFunction (σ' + t * I)‖ ^ 4 :=
    fun σ' => hZ1 q χ hχ σ' t
  have hU2' : ∀ z : ℂ, z.im = t → 1 - 1 / (4 * ell q t) ≤ z.re →
      ‖deriv χ.LFunction z‖ ≤ C₂ * ell q t ^ 2 := by
    intro z hz hre
    have := hU2 q χ hχ z (by rw [hz]; exact hre)
    rwa [hz] at this
  have hdiff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ
  generalize ell q t = ℓ at *
  generalize mfac χ t = m at *
  have hℓ0 : 0 < ℓ := by linarith
  have p2 : 0 < ℓ ^ 2 := by positivity
  have p8 : 0 < ℓ ^ 8 := by positivity
  have p10 : 0 < ℓ ^ 10 := by positivity
  rcases hm0.eq_or_lt with hm | hm
  · rw [← hm]
    simp only [mul_zero, zero_div]
    exact norm_nonneg _
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = κ ^ 4 * m / ℓ ^ 10 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  have hδ4 : δ ≤ 1 / (4 * ℓ) := by
    rw [hδ, div_le_div_iff₀ p10 (by positivity)]
    have h1 : ℓ ≤ ℓ ^ 10 := by
      calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
        _ ≤ ℓ ^ 10 := pow_le_pow_right₀ hℓ1.le (by norm_num)
    have h2 : κ ^ 4 * m ≤ 1 / 4 := by nlinarith [pow_pos hκ0 4]
    nlinarith
  have hδ1 : δ ≤ 1 / 4 := by
    refine le_trans hδ4 ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hσδ : 1 - δ ≤ σ := by
    have : c * m / ℓ ^ 10 ≤ δ := by
      rw [hδ]
      gcongr
    linarith
  have hδℓ : δ * ℓ ^ 2 = κ ^ 4 * (m / ℓ ^ 8) := by
    rw [hδ]
    field_simp

  have hright : ∀ σ' : ℝ, 1 + δ ≤ σ' → σ' ≤ 2 →
      cZ * κ ^ 3 * (m / ℓ ^ 8) ≤ ‖χ.LFunction (σ' + t * I)‖ := by
    intro σ' h1 h2
    have h4 := hZ1' σ' (by linarith) h2
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _)
      (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
    calc (cZ * κ ^ 3 * (m / ℓ ^ 8)) ^ 4 = cZ ^ 4 * (δ ^ 3 * m / ℓ ^ 2) := by
          rw [hδ]
          field_simp
      _ ≤ cZ ^ 4 * ((σ' - 1) ^ 3 * m / ℓ ^ 2) := by
          have : δ ^ 3 ≤ (σ' - 1) ^ 3 := pow_le_pow_left₀ hδ0.le (by linarith) 3
          gcongr
      _ ≤ _ := h4
  have hP : 0 < m / ℓ ^ 8 := by positivity
  have hfin : c * m / ℓ ^ 8 ≤ cZ * κ ^ 3 * (m / ℓ ^ 8) / 2 := by
    calc c * m / ℓ ^ 8 = c * (m / ℓ ^ 8) := by ring
      _ ≤ cZ * κ ^ 3 / 2 * (m / ℓ ^ 8) := by gcongr
      _ = _ := by ring
  have hQ : 0 ≤ cZ * κ ^ 3 * (m / ℓ ^ 8) := by positivity
  by_cases hcase : 1 + δ ≤ σ
  · have := hright σ hcase hσ2
    linarith
  ·
    have hcase' : σ < 1 + δ := not_le.mp hcase
    have hR := hright (1 + δ) le_rfl (by linarith)
    have hre : ∀ x : ℝ, ((x : ℂ) + t * I).re = x := by
      intro x
      simp
    have him : ∀ x : ℝ, ((x : ℂ) + t * I).im = t := by
      intro x
      simp
    have hconv : Convex ℝ ({z : ℂ | 1 - 1 / (4 * ℓ) ≤ z.re} ∩
        ({z : ℂ | z.im ≤ t} ∩ {z : ℂ | t ≤ z.im})) :=
      (convex_halfSpace_re_ge _).inter
        ((convex_halfSpace_im_le _).inter (convex_halfSpace_im_ge _))
    have hmem : ∀ x : ℝ, 1 - δ ≤ x → ((x : ℂ) + t * I) ∈ ({z : ℂ | 1 - 1 / (4 * ℓ) ≤ z.re} ∩
        ({z : ℂ | z.im ≤ t} ∩ {z : ℂ | t ≤ z.im})) := by
      intro x hx
      refine ⟨?_, ?_, ?_⟩
      · show 1 - 1 / (4 * ℓ) ≤ ((x : ℂ) + t * I).re
        rw [hre]
        linarith
      · show ((x : ℂ) + t * I).im ≤ t
        rw [him]
      · show t ≤ ((x : ℂ) + t * I).im
        rw [him]
    have hmv := hconv.norm_image_sub_le_of_norm_deriv_le (f := χ.LFunction) (C := C₂ * ℓ ^ 2)
      (fun z _ => hdiff z)
      (fun z hz => hU2' z (le_antisymm hz.2.1 hz.2.2) hz.1)
      (hmem (1 + δ) (by linarith)) (hmem σ hσδ)
    have hnorm : ‖((σ : ℂ) + t * I) - (((1 + δ : ℝ) : ℂ) + t * I)‖ ≤ 2 * δ := by
      have e : ((σ : ℂ) + t * I) - (((1 + δ : ℝ) : ℂ) + t * I) = ((σ - (1 + δ) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hdiffb : ‖χ.LFunction (σ + t * I) - χ.LFunction (((1 + δ : ℝ) : ℂ) + t * I)‖
        ≤ C₂ * ℓ ^ 2 * (2 * δ) :=
      le_trans hmv (by gcongr)
    have h3 := norm_sub_norm_le (χ.LFunction (((1 + δ : ℝ) : ℂ) + t * I))
      (χ.LFunction (σ + t * I))
    rw [norm_sub_rev] at h3
    have hbd : C₂ * ℓ ^ 2 * (2 * δ) ≤ cZ * κ ^ 3 * (m / ℓ ^ 8) / 2 := by
      calc C₂ * ℓ ^ 2 * (2 * δ) = 2 * C₂ * (δ * ℓ ^ 2) := by ring
        _ = 2 * C₂ * κ * (κ ^ 3 * (m / ℓ ^ 8)) := by
            rw [hδℓ]
            ring
        _ ≤ cZ / 2 * (κ ^ 3 * (m / ℓ ^ 8)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith
        _ = _ := by ring
    linarith

end BHB.SW
end
end Src_BHB_SW_ZeroFree

section Src_BHB_SW_RealChar

open Complex

noncomputable section

namespace BHB.SW

theorem norm_LFunction_ge_near_one : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ s : ℂ,
      ‖s - 1‖ ≤ c * ‖χ.LFunction 1‖ / Real.log (2 * q) ^ 2 →
        ‖χ.LFunction 1‖ / 2 ≤ ‖χ.LFunction s‖ := by
  obtain ⟨C₁, hC₁, hL1⟩ := norm_LFunction_one_le_log
  obtain ⟨C₂, hC₂, hU2⟩ := norm_deriv_LFunction_le
  obtain ⟨c, hc0, hc1, hcC₁, hcC₂⟩ :
      ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c ≤ 1 / (8 * C₁) ∧ c ≤ 1 / (8 * C₂) :=
    ⟨min 1 (min (1 / (8 * C₁)) (1 / (8 * C₂))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hcC₁' : c * C₁ ≤ 1 / 8 := by
    rw [le_div_iff₀ (by positivity)] at hcC₁
    linarith
  have hcC₂' : c * C₂ ≤ 1 / 8 := by
    rw [le_div_iff₀ (by positivity)] at hcC₂
    linarith
  refine ⟨c, hc0, hc1, fun q _ χ hχ s hs => ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hlq1 : 1 < Real.log (2 * q) := by
    have := one_lt_ell hχ 0
    rwa [ell_zero] at this
  have hΛ : ‖χ.LFunction 1‖ ≤ C₁ * Real.log (2 * q) := hL1 q χ hχ
  have hΛ0 : 0 ≤ ‖χ.LFunction 1‖ := norm_nonneg _
  have hdiff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ

  have hell : ∀ z : ℂ, |z.im| ≤ 1 → ell q z.im ≤ 2 * Real.log (2 * q) := by
    intro z hz
    have h2 : 2 * Real.log (2 * (q : ℝ)) = Real.log ((2 * (q : ℝ)) ^ 2) := by
      rw [Real.log_pow]
      norm_num
    rw [h2]
    unfold ell
    apply Real.log_le_log (by positivity)
    nlinarith [abs_nonneg z.im]
  have h3 : ‖χ.LFunction 1‖ - ‖χ.LFunction s‖ ≤ ‖χ.LFunction s - χ.LFunction 1‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le _ _
  generalize Real.log (2 * q) = lq at *
  generalize ‖χ.LFunction 1‖ = Λ at *
  have hlq0 : 0 < lq := by linarith
  have plq : 0 < lq ^ 2 := by positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = c * Λ / lq ^ 2 := ⟨_, rfl⟩
  rw [← hr] at hs
  have hr0 : 0 ≤ r := by
    rw [hr]
    positivity
  have hr8 : r ≤ 1 / (8 * lq) := by
    rw [hr, div_le_div_iff₀ plq (by positivity)]
    have h1 : c * Λ ≤ c * (C₁ * lq) := mul_le_mul_of_nonneg_left hΛ hc0.le
    have h2 : c * (C₁ * lq) * (8 * lq) ≤ 1 * lq ^ 2 := by
      have : c * (C₁ * lq) * (8 * lq) = 8 * (c * C₁) * lq ^ 2 := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_right _ plq.le
      linarith
    calc c * Λ * (8 * lq) ≤ c * (C₁ * lq) * (8 * lq) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 1 * lq ^ 2 := h2
  have hr1 : r ≤ 1 := by
    refine le_trans hr8 ?_
    rw [div_le_one (by positivity)]
    linarith

  have hball : ∀ z ∈ Metric.closedBall (1 : ℂ) r, ‖deriv χ.LFunction z‖ ≤ C₂ * (2 * lq) ^ 2 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have him : |z.im| ≤ r := by
      have h := Complex.abs_im_le_norm (z - 1)
      rw [sub_im, one_im, sub_zero] at h
      exact h.trans hz
    have hre : 1 - r ≤ z.re := by
      have h := Complex.abs_re_le_norm (z - 1)
      rw [sub_re, one_re] at h
      have h2 := abs_le.mp (h.trans hz)
      linarith [h2.1]
    have hℓz1 : 1 < ell q z.im := one_lt_ell hχ z.im
    have hℓz : ell q z.im ≤ 2 * lq := hell z (him.trans hr1)
    have hreg : 1 - 1 / (4 * ell q z.im) ≤ z.re := by
      have h1 : 1 / (8 * lq) ≤ 1 / (4 * ell q z.im) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      linarith
    calc ‖deriv χ.LFunction z‖ ≤ C₂ * ell q z.im ^ 2 := hU2 q χ hχ z hreg
      _ ≤ C₂ * (2 * lq) ^ 2 := by
          have : ell q z.im ^ 2 ≤ (2 * lq) ^ 2 := pow_le_pow_left₀ (by linarith) hℓz 2
          gcongr
  have hmv := (convex_closedBall (1 : ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (f := χ.LFunction) (C := C₂ * (2 * lq) ^ 2) (fun z _ => hdiff z) hball
    (Metric.mem_closedBall_self hr0)
    (show s ∈ Metric.closedBall (1 : ℂ) r by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hs)
  have hsmall : ‖χ.LFunction s - χ.LFunction 1‖ ≤ Λ / 2 := by
    calc ‖χ.LFunction s - χ.LFunction 1‖ ≤ C₂ * (2 * lq) ^ 2 * ‖s - 1‖ := hmv
      _ ≤ C₂ * (2 * lq) ^ 2 * r := by gcongr
      _ = 4 * (c * C₂) * Λ := by
          rw [hr]
          field_simp
          ring
      _ ≤ 4 * (1 / 8) * Λ := by gcongr
      _ = Λ / 2 := by ring
  linarith

theorem norm_LFunction_ge_unified : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ η : ℝ, 0 < η → η ≤ 1 →
      (χ ^ 2 = 1 → η ≤ ‖χ.LFunction 1‖) → ∀ σ t : ℝ,
        1 - c * η / ell q t ^ 12 ≤ σ → σ ≤ 2 →
          c * η / ell q t ^ 10 ≤ ‖χ.LFunction (σ + t * I)‖ := by
  obtain ⟨c₀, hc₀, hZ0⟩ := norm_LFunction_ge_of_one_lt
  obtain ⟨c₂, hc₂, hc₂1, hZ2⟩ := norm_LFunction_ge_near_one_line
  obtain ⟨cR, hcR, hcR1, hR1⟩ := norm_LFunction_ge_near_one
  have hc : 0 < min (min (c₂ * cR / 2) (c₀ * cR / 2)) (cR / 2) :=
    lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hcA : min (min (c₂ * cR / 2) (c₀ * cR / 2)) (cR / 2) ≤ c₂ * cR / 2 :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hcB : min (min (c₂ * cR / 2) (c₀ * cR / 2)) (cR / 2) ≤ c₀ * cR / 2 :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hcC : min (min (c₂ * cR / 2) (c₀ * cR / 2)) (cR / 2) ≤ cR / 2 := min_le_right _ _
  generalize min (min (c₂ * cR / 2) (c₀ * cR / 2)) (cR / 2) = c at hc hcA hcB hcC
  refine ⟨c, hc, by linarith, ?_⟩
  intro q _ χ hχ η hη hη1 hreal σ t hσ hσ2
  have hℓ1 : 1 < ell q t := one_lt_ell hχ t
  have hlq1 : 1 < Real.log (2 * q) := by
    have := one_lt_ell hχ 0
    rwa [ell_zero] at this
  have hlq_le : Real.log (2 * q) ≤ ell q t := by
    have := ell_le_ell q (t := 0) (t' := t) (by simp)
    rwa [ell_zero] at this
  have hZ2' := hZ2 q χ hχ σ t
  have hZ0' := hZ0 q χ σ t
  have hR1' := hR1 q χ hχ ((σ : ℂ) + t * I)
  generalize ell q t = ℓ at *
  generalize Real.log (2 * q) = lq at *
  have hℓ0 : 0 < ℓ := by linarith
  have hlq0 : 0 < lq := by linarith
  have p2 : 0 < ℓ ^ 2 := by positivity
  have p8 : 0 < ℓ ^ 8 := by positivity
  have p10 : 0 < ℓ ^ 10 := by positivity
  have p12 : 0 < ℓ ^ 12 := by positivity
  have e12 : ℓ ^ 12 = ℓ ^ 2 * ℓ ^ 10 := by ring
  have e10 : ℓ ^ 10 = ℓ ^ 2 * ℓ ^ 8 := by ring
  have one2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ hℓ1.le
  have one8 : 1 ≤ ℓ ^ 8 := one_le_pow₀ hℓ1.le
  have one10 : 1 ≤ ℓ ^ 10 := one_le_pow₀ hℓ1.le
  have hcη : 0 < c * η := by positivity
  by_cases hsq : χ ^ 2 = 1
  ·
    have hlam := hreal hsq
    have hlq2 : lq ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ hlq0.le hlq_le 2
    have plq : 0 < lq ^ 2 := by positivity
    have onelq : 1 ≤ lq ^ 2 := one_le_pow₀ hlq1.le
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = cR * η / lq ^ 2 := ⟨_, rfl⟩
    have hρ0 : 0 < ρ := by
      rw [hρ]
      positivity
    have hρ_ge : cR * η / ℓ ^ 2 ≤ ρ := by
      rw [hρ]
      exact div_le_div_of_nonneg_left (by positivity) plq hlq2
    have hρ1 : ρ ≤ 1 := by
      rw [hρ, div_le_one plq]
      nlinarith
    have hρr : ρ ≤ cR * ‖χ.LFunction 1‖ / lq ^ 2 := by
      rw [hρ]
      gcongr

    have hκ0 : 0 < cR * η / ℓ ^ 2 := by positivity
    have hA12 : c * η / ℓ ^ 12 ≤ c₂ * (cR * η / ℓ ^ 2 / 2) / ℓ ^ 10 := by
      rw [e12, div_le_div_iff₀ (by positivity) p10]
      have : c * η ≤ c₂ * cR / 2 * η := by gcongr
      have h3 : c₂ * (cR * η / ℓ ^ 2 / 2) * (ℓ ^ 2 * ℓ ^ 10) = c₂ * cR / 2 * η * ℓ ^ 10 := by
        field_simp
      rw [h3]
      nlinarith
    have hA10 : c * η / ℓ ^ 10 ≤ c₂ * (cR * η / ℓ ^ 2 / 2) / ℓ ^ 8 := by
      rw [e10, div_le_div_iff₀ (by positivity) p8]
      have : c * η ≤ c₂ * cR / 2 * η := by gcongr
      have h3 : c₂ * (cR * η / ℓ ^ 2 / 2) * (ℓ ^ 2 * ℓ ^ 8) = c₂ * cR / 2 * η * ℓ ^ 8 := by
        field_simp
      rw [h3]
      nlinarith
    by_cases ht : ρ / 2 ≤ |t|
    · have hm : mfac χ t = min |t| 1 := mfac_of_sq_eq_one hsq t
      have hm_ge : cR * η / ℓ ^ 2 / 2 ≤ mfac χ t := by
        rw [hm]
        exact le_min (by linarith) (by linarith)
      have hreg : 1 - c₂ * mfac χ t / ℓ ^ 10 ≤ σ := by
        have : c₂ * (cR * η / ℓ ^ 2 / 2) / ℓ ^ 10 ≤ c₂ * mfac χ t / ℓ ^ 10 := by gcongr
        linarith
      have h := hZ2' hreg hσ2
      calc c * η / ℓ ^ 10 ≤ c₂ * (cR * η / ℓ ^ 2 / 2) / ℓ ^ 8 := hA10
        _ ≤ c₂ * mfac χ t / ℓ ^ 8 := by gcongr
        _ ≤ _ := h
    · have ht' : |t| < ρ / 2 := not_le.mp ht
      have hsmall : c * η / ℓ ^ 12 ≤ ρ / 2 := by
        have h1 : c * η / ℓ ^ 12 ≤ c * η / ℓ ^ 2 :=
          div_le_div_of_nonneg_left hcη.le p2 (pow_le_pow_right₀ hℓ1.le (by norm_num))
        have h2 : c * η / ℓ ^ 2 ≤ cR / 2 * η / ℓ ^ 2 := by gcongr
        have h3 : cR / 2 * η / ℓ ^ 2 = cR * η / ℓ ^ 2 / 2 := by ring
        linarith
      by_cases hσ' : σ ≤ 1 + ρ / 2
      · have hnorm : ‖((σ : ℂ) + t * I) - 1‖ ≤ ρ := by
          have e : ((σ : ℂ) + t * I) - 1 = ((σ - 1 : ℝ) : ℂ) + ((t : ℝ) : ℂ) * I := by
            push_cast
            ring
          rw [e]
          calc ‖((σ - 1 : ℝ) : ℂ) + ((t : ℝ) : ℂ) * I‖
              ≤ ‖((σ - 1 : ℝ) : ℂ)‖ + ‖((t : ℝ) : ℂ) * I‖ := norm_add_le _ _
            _ = |σ - 1| + |t| := by
                rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
                  Real.norm_eq_abs, Real.norm_eq_abs]
            _ ≤ ρ / 2 + ρ / 2 := by
                apply add_le_add _ ht'.le
                rw [abs_le]
                constructor <;> linarith
            _ = ρ := by ring
        have h := hR1' (le_trans hnorm hρr)
        have hc12 : c ≤ 1 / 2 := by linarith
        calc c * η / ℓ ^ 10 ≤ c * η := div_le_self hcη.le one10
          _ ≤ η / 2 := by nlinarith
          _ ≤ ‖χ.LFunction 1‖ / 2 := by linarith
          _ ≤ _ := h
      · have hσ'' : 1 + ρ / 2 < σ := not_le.mp hσ'
        have h := hZ0' (by linarith) hσ2
        have h1 : c * η / ℓ ^ 10 ≤ c * η / ℓ ^ 2 :=
          div_le_div_of_nonneg_left hcη.le p2 (pow_le_pow_right₀ hℓ1.le (by norm_num))
        have h2 : c * η / ℓ ^ 2 ≤ c₀ * cR / 2 * η / ℓ ^ 2 := by gcongr
        have h3 : c₀ * cR / 2 * η / ℓ ^ 2 = c₀ * (cR * η / ℓ ^ 2 / 2) := by ring
        have h4 : c₀ * (cR * η / ℓ ^ 2 / 2) ≤ c₀ * (σ - 1) := by
          apply mul_le_mul_of_nonneg_left _ hc₀.le
          linarith
        linarith
  ·
    have hm : mfac χ t = 1 := mfac_of_sq_ne_one hsq t
    rw [hm] at hZ2'
    have hcc₂ : c * η ≤ c₂ * 1 := by
      have h1 : c₂ * cR ≤ c₂ * 1 := mul_le_mul_of_nonneg_left hcR1 hc₂.le
      have h3 : c * η ≤ c * 1 := mul_le_mul_of_nonneg_left hη1 hc.le
      linarith
    have hreg : 1 - c₂ * 1 / ℓ ^ 10 ≤ σ := by
      have h1 : c * η / ℓ ^ 12 ≤ c * η / ℓ ^ 10 :=
        div_le_div_of_nonneg_left hcη.le p10 (pow_le_pow_right₀ hℓ1.le (by norm_num))
      have h2 : c * η / ℓ ^ 10 ≤ c₂ * 1 / ℓ ^ 10 := by gcongr
      linarith
    have h := hZ2' hreg hσ2
    have h1 : c * η / ℓ ^ 10 ≤ c * η / ℓ ^ 8 :=
      div_le_div_of_nonneg_left hcη.le p8 (pow_le_pow_right₀ hℓ1.le (by norm_num))
    have h2 : c * η / ℓ ^ 8 ≤ c₂ * 1 / ℓ ^ 8 := by gcongr
    linarith

theorem logDeriv_LFunction_bound : ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ η : ℝ, 0 < η → η ≤ 1 →
      (χ ^ 2 = 1 → η ≤ ‖χ.LFunction 1‖) → ∀ s : ℂ,
        1 - c * η / ell q s.im ^ 12 ≤ s.re → s.re ≤ 2 →
          χ.LFunction s ≠ 0 ∧
            ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ C * ell q s.im ^ 12 / η := by
  obtain ⟨c, hc, hc1, h2⟩ := norm_LFunction_ge_unified
  obtain ⟨C₂, hC₂, hU2⟩ := norm_deriv_LFunction_le
  refine ⟨c / 4, C₂ / c, by positivity, by linarith, by positivity, ?_⟩
  intro q _ χ hχ η hη hη1 hreal s hs hs2
  have hℓ : 1 < ell q s.im := one_lt_ell hχ s.im
  set ℓ := ell q s.im with hℓdef
  have hℓ0 : 0 < ℓ := by linarith
  have h12 : 0 < ℓ ^ 12 := by positivity
  have hreg : 1 - c * η / ℓ ^ 12 ≤ s.re := by
    have : c / 4 * η / ℓ ^ 12 ≤ c * η / ℓ ^ 12 := by gcongr; linarith
    linarith
  have hlow := h2 q χ hχ η hη hη1 hreal s.re s.im hreg hs2
  rw [Complex.re_add_im] at hlow
  have hpos : 0 < c * η / ℓ ^ 10 := by positivity
  have hne : χ.LFunction s ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlow
    linarith
  refine ⟨hne, ?_⟩
  have hreg2 : 1 - 1 / (4 * ℓ) ≤ s.re := by
    have : c / 4 * η / ℓ ^ 12 ≤ 1 / (4 * ℓ) := by
      rw [div_le_div_iff₀ h12 (by positivity)]
      have h1 : ℓ ≤ ℓ ^ 12 := by
        calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
          _ ≤ ℓ ^ 12 := pow_le_pow_right₀ hℓ.le (by norm_num)
      have h3 : c * η ≤ 1 := by nlinarith
      nlinarith
    linarith
  have hd := hU2 q χ hχ s hreg2
  rw [norm_div]
  calc ‖deriv χ.LFunction s‖ / ‖χ.LFunction s‖ ≤ (C₂ * ℓ ^ 2) / (c * η / ℓ ^ 10) := by
        gcongr
    _ = C₂ / c * ℓ ^ 12 / η := by
        field_simp

end BHB.SW
end
end Src_BHB_SW_RealChar

section Src_BHB_SW_SiegelCoeff

open Complex
open ArithmeticFunction (vonMangoldt)
open scoped ComplexOrder

noncomputable section

namespace BHB.SW

variable {q₁ q₂ : ℕ}

def logMul (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => (Real.log n : ℂ) * f n, by simp⟩

def vonMul (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => (vonMangoldt n : ℂ) * f n, by simp⟩

theorem logMul_apply (f : ArithmeticFunction ℂ) (n : ℕ) :
    logMul f n = (Real.log n : ℂ) * f n := rfl

theorem vonMul_apply (f : ArithmeticFunction ℂ) (n : ℕ) :
    vonMul f n = (vonMangoldt n : ℂ) * f n := rfl

theorem logMul_mul (f g : ArithmeticFunction ℂ) :
    logMul (f * g) = logMul f * g + f * logMul g := by
  ext n
  simp only [logMul_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.add_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hmul, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : (x.1 : ℝ) ≠ 0 := by
    exact_mod_cast left_ne_zero_of_mul (hmul ▸ hn)
  have h2 : (x.2 : ℝ) ≠ 0 := by
    exact_mod_cast right_ne_zero_of_mul (hmul ▸ hn)
  rw [← hmul, Nat.cast_mul, Real.log_mul h1 h2, ofReal_add]
  ring

theorem logMul_of_completelyMultiplicative {c : ArithmeticFunction ℂ}
    (hc : ∀ m n, c (m * n) = c m * c n) : logMul c = vonMul c * c := by
  ext n
  rw [logMul_apply, ArithmeticFunction.mul_apply]
  have key : ∀ x ∈ n.divisorsAntidiagonal,
      vonMul c x.1 * c x.2 = (vonMangoldt x.1 : ℂ) * c n := by
    intro x hx
    obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    rw [vonMul_apply, mul_assoc, ← hc, hmul]
  rw [Finset.sum_congr rfl key, ← Finset.sum_mul,
    Nat.sum_divisorsAntidiagonal (f := fun d _ => (vonMangoldt d : ℂ)), ← ofReal_sum,
    ArithmeticFunction.vonMangoldt_sum]

theorem zeta_mul_apply (m n : ℕ) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) (m * n) =
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) m *
        ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hm, hn]

theorem toArithmeticFunction_char_mul_apply {q : ℕ} (χ : DirichletCharacter ℂ q) (m n : ℕ) :
    toArithmeticFunction (fun k : ℕ => χ k) (m * n) =
      toArithmeticFunction (fun k : ℕ => χ k) m * toArithmeticFunction (fun k : ℕ => χ k) n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp [toArithmeticFunction, hm, hn]

theorem prodChar_apply_nat [NeZero q₁] [NeZero q₂] (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂) (n : ℕ) : prodChar χ₁ χ₂ n = χ₁ n * χ₂ n := by
  unfold prodChar
  by_cases hn : n.Coprime (q₁ * q₂)
  · have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁ (Dvd.intro q₂ rfl) (a := (n : ℤ))
      (Nat.isCoprime_iff_coprime.mpr hn)
    have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₂ (Dvd.intro_left q₁ rfl)
      (a := (n : ℤ)) (Nat.isCoprime_iff_coprime.mpr hn)
    rw [Int.cast_natCast, Int.cast_natCast] at h1 h2
    rw [MulChar.mul_apply, h1, h2]
  · have hnu : ¬ IsUnit ((n : ℕ) : ZMod (q₁ * q₂)) := by rwa [ZMod.isUnit_iff_coprime]
    rw [MulChar.map_nonunit _ hnu]
    have hor : ¬ n.Coprime q₁ ∨ ¬ n.Coprime q₂ := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hn (Nat.Coprime.mul_right h.1 h.2)
    rcases hor with h | h
    · rw [MulChar.map_nonunit χ₁ (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]
    · rw [MulChar.map_nonunit χ₂ (by rwa [ZMod.isUnit_iff_coprime]), mul_zero]

theorem siegelCoeff_one (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    siegelCoeff χ₁ χ₂ 1 = 1 := by
  unfold siegelCoeff
  exact (χ₁.isMultiplicative_zetaMul.mul
    ((DirichletCharacter.isMultiplicative_toArithmeticFunction χ₂).mul
      (DirichletCharacter.isMultiplicative_toArithmeticFunction (prodChar χ₁ χ₂)))).map_one

theorem logMul_siegelCoeff (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    logMul (siegelCoeff χ₁ χ₂) =
      (vonMul ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) +
        vonMul (toArithmeticFunction (fun n : ℕ => χ₁ n)) +
        vonMul (toArithmeticFunction (fun n : ℕ => χ₂ n)) +
        vonMul (toArithmeticFunction (fun n : ℕ => prodChar χ₁ χ₂ n))) * siegelCoeff χ₁ χ₂ := by
  unfold siegelCoeff DirichletCharacter.zetaMul
  rw [logMul_mul, logMul_mul, logMul_mul,
    logMul_of_completelyMultiplicative zeta_mul_apply,
    logMul_of_completelyMultiplicative (toArithmeticFunction_char_mul_apply χ₁),
    logMul_of_completelyMultiplicative (toArithmeticFunction_char_mul_apply χ₂),
    logMul_of_completelyMultiplicative (toArithmeticFunction_char_mul_apply (prodChar χ₁ χ₂))]
  ring

theorem log_mul_siegelCoeff [NeZero q₁] [NeZero q₂] (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂) (n : ℕ) :
    (Real.log n : ℂ) * siegelCoeff χ₁ χ₂ n =
      ∑ d ∈ n.divisorsAntidiagonal,
        (vonMangoldt d.1 : ℂ) * ((1 + χ₁ d.1) * (1 + χ₂ d.1)) * siegelCoeff χ₁ χ₂ d.2 := by
  rw [← logMul_apply, logMul_siegelCoeff, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hmul, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : x.1 ≠ 0 := left_ne_zero_of_mul (hmul ▸ hn)
  congr 1
  rw [ArithmeticFunction.add_apply, ArithmeticFunction.add_apply, ArithmeticFunction.add_apply,
    vonMul_apply, vonMul_apply, vonMul_apply, vonMul_apply,
    ← χ₁.apply_eq_toArithmeticFunction_apply h1, ← χ₂.apply_eq_toArithmeticFunction_apply h1,
    ← (prodChar χ₁ χ₂).apply_eq_toArithmeticFunction_apply h1, prodChar_apply_nat,
    ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne h1, Nat.cast_one]
  ring

theorem siegelCoeff_nonneg [NeZero q₁] [NeZero q₂] {χ₁ : DirichletCharacter ℂ q₁}
    {χ₂ : DirichletCharacter ℂ q₂} (h₁ : χ₁ ^ 2 = 1) (h₂ : χ₂ ^ 2 = 1) (n : ℕ) :
    0 ≤ siegelCoeff χ₁ χ₂ n := by

  have hquad : ∀ {q : ℕ} {χ : DirichletCharacter ℂ q}, χ ^ 2 = 1 → ∀ d : ℕ, (0 : ℂ) ≤ 1 + χ d := by
    intro q χ hχ d
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (d : ZMod q) with h | h | h <;> rw [h]
    · simp
    · norm_num
    · simp
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · interval_cases n
      · simp
      · rw [siegelCoeff_one]
        exact zero_le_one
    · have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hge)
      have hrec := log_mul_siegelCoeff χ₁ χ₂ n
      have hsum : 0 ≤ ∑ d ∈ n.divisorsAntidiagonal,
          (vonMangoldt d.1 : ℂ) * ((1 + χ₁ d.1) * (1 + χ₂ d.1)) * siegelCoeff χ₁ χ₂ d.2 := by
        refine Finset.sum_nonneg fun x hx => ?_
        obtain ⟨hmul, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
        have hΛ : (0 : ℂ) ≤ (vonMangoldt x.1 : ℂ) :=
          zero_le_real.mpr ArithmeticFunction.vonMangoldt_nonneg
        have hle : x.2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Dvd.intro_left _ hmul)
        rcases hle.lt_or_eq with hlt' | heq
        · exact mul_nonneg (mul_nonneg hΛ (mul_nonneg (hquad h₁ _) (hquad h₂ _))) (ih _ hlt')
        · have hx1 : x.1 = 1 := by
            have : x.1 * n = 1 * n := by rw [one_mul, ← heq]; exact heq ▸ hmul
            exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn) this
          rw [hx1, ArithmeticFunction.vonMangoldt_apply_one]
          simp
      have heq : siegelCoeff χ₁ χ₂ n = (((Real.log n)⁻¹ : ℝ) : ℂ) *
          ∑ d ∈ n.divisorsAntidiagonal,
            (vonMangoldt d.1 : ℂ) * ((1 + χ₁ d.1) * (1 + χ₂ d.1)) * siegelCoeff χ₁ χ₂ d.2 := by
        rw [← hrec, ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ hlog.ne', ofReal_one, one_mul]
      rw [heq]
      exact mul_nonneg (zero_le_real.mpr (inv_pos.mpr hlog).le) hsum

theorem LSeriesSummable_siegelCoeff (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (fun n => siegelCoeff χ₁ χ₂ n) s := by
  have hchar : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      LSeriesSummable (fun n => toArithmeticFunction (fun k : ℕ => χ k) n) s := by
    intro q χ
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => ?_) hs
    simpa only [toArithmeticFunction, ArithmeticFunction.coe_mk, hn, ↓reduceIte]
      using DirichletCharacter.norm_le_one χ _
  unfold siegelCoeff
  exact ArithmeticFunction.LSeriesSummable_mul (χ₁.LSeriesSummable_zetaMul hs)
    (ArithmeticFunction.LSeriesSummable_mul (hchar χ₂) (hchar (prodChar χ₁ χ₂)))

theorem LSeries_siegelCoeff [NeZero q₁] [NeZero q₂] (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => siegelCoeff χ₁ χ₂ n) s = siegelF χ₁ χ₂ s := by
  have hsum : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      LSeriesSummable (fun n => toArithmeticFunction (fun k : ℕ => χ k) n) s := by
    intro q χ
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => ?_) hs
    simpa only [toArithmeticFunction, ArithmeticFunction.coe_mk, hn, ↓reduceIte]
      using DirichletCharacter.norm_le_one χ _
  have hL : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      LSeries (fun n => toArithmeticFunction (fun k : ℕ => χ k) n) s = χ.LFunction s := by
    intro q _ χ
    rw [χ.LFunction_eq_LSeries hs]
    exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
  have hζ : LSeriesSummable
      (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) n) s :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  have hζL : LSeries
      (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) n) s =
        riemannZeta s := by
    simp_rw [ArithmeticFunction.natCoe_apply]
    exact ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs
  unfold siegelCoeff siegelF DirichletCharacter.zetaMul
  rw [ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul hζ (hsum χ₁))
      (ArithmeticFunction.LSeriesSummable_mul (hsum χ₂) (hsum (prodChar χ₁ χ₂))),
    ArithmeticFunction.LSeries_mul' hζ (hsum χ₁),
    ArithmeticFunction.LSeries_mul' (hsum χ₂) (hsum (prodChar χ₁ χ₂)),
    hL χ₁, hL χ₂, hL (prodChar χ₁ χ₂), hζL]
  ring

theorem abscissa_siegelCoeff_le (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    LSeries.abscissaOfAbsConv (fun n => siegelCoeff χ₁ χ₂ n) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    fun _ hy => LSeriesSummable_siegelCoeff χ₁ χ₂ (by simpa using hy)

end BHB.SW
end
end Src_BHB_SW_SiegelCoeff

section Src_BHB_SW_SiegelEstermann

open Complex

noncomputable section

namespace BHB.SW

variable {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]

theorem differentiable_zetaTimes : Differentiable ℂ zetaTimes := by
  have h := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have e : DirichletCharacter.LFunctionTrivChar₁ 1 = zetaTimes := by
    unfold DirichletCharacter.LFunctionTrivChar₁ zetaTimes DirichletCharacter.LFunctionTrivChar
    simp [DirichletCharacter.LFunction_modOne_eq]
  rwa [e] at h

theorem differentiable_siegelH {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1) (h₁₂ : prodChar χ₁ χ₂ ≠ 1) :
    Differentiable ℂ (siegelH χ₁ χ₂) := by
  unfold siegelH
  exact ((differentiable_zetaTimes.mul (DirichletCharacter.differentiable_LFunction h₁)).mul
    (DirichletCharacter.differentiable_LFunction h₂)).mul
    (DirichletCharacter.differentiable_LFunction h₁₂)

theorem differentiable_siegelG {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1) (h₁₂ : prodChar χ₁ χ₂ ≠ 1) :
    Differentiable ℂ (siegelG χ₁ χ₂) := by
  rw [← differentiableOn_univ]
  unfold siegelG
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
    (differentiable_siegelH h₁ h₂ h₁₂).differentiableOn

theorem siegelG_of_ne_one (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) {s : ℂ}
    (hs : s ≠ 1) : siegelG χ₁ χ₂ s = siegelF χ₁ χ₂ s - siegelLam χ₁ χ₂ / (s - 1) := by
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [siegelG, dslope_of_ne _ hs, slope, siegelH_one, siegelH_of_ne_one χ₁ χ₂ hs, vsub_eq_sub,
    smul_eq_mul]
  field_simp

theorem norm_LFunction_le_seven_mul {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : s ∈ Metric.closedBall (2 : ℂ) (3 / 2)) : ‖χ.LFunction s‖ ≤ 7 * q := by
  rw [mem_closedBall_iff_norm] at hs
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hre : 1 / 2 ≤ s.re := by
    have h1 := Complex.abs_re_le_norm (s - 2)
    have h2 : (s - 2).re = s.re - 2 := by simp
    rw [h2] at h1
    have := (abs_le.mp (h1.trans hs)).1
    linarith
  have hn : ‖s‖ ≤ 7 / 2 := by
    have h1 : ‖s‖ ≤ ‖s - 2‖ + ‖(2 : ℂ)‖ := by
      simpa using norm_add_le (s - 2) 2
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    linarith
  have hpos : 0 < s.re := by linarith
  refine (BHB.LFacts.norm_LFunction_le_of_re_pos hχ hpos).trans ?_
  rw [div_le_iff₀ hpos]
  nlinarith [norm_nonneg s]

theorem norm_siegelH_le : ∃ C : ℝ, 0 < C ∧ ∀ (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂),
    χ₁ ≠ 1 → χ₂ ≠ 1 → prodChar χ₁ χ₂ ≠ 1 → ∀ s ∈ Metric.closedBall (2 : ℂ) (3 / 2),
      ‖siegelH χ₁ χ₂ s‖ ≤ C * ((q₁ : ℝ) * q₂) ^ 2 := by
  obtain ⟨CZ, hCZ⟩ := (isCompact_closedBall (2 : ℂ) (3 / 2)).exists_bound_of_continuousOn
    differentiable_zetaTimes.continuous.continuousOn
  refine ⟨343 * max CZ 1, by positivity, fun q₁ q₂ _ _ χ₁ χ₂ h₁ h₂ h₁₂ s hs => ?_⟩
  have hq₁ : (0 : ℝ) < q₁ := by exact_mod_cast NeZero.pos q₁
  have hq₂ : (0 : ℝ) < q₂ := by exact_mod_cast NeZero.pos q₂
  have hZ : ‖zetaTimes s‖ ≤ max CZ 1 := (hCZ s hs).trans (le_max_left _ _)
  have hL₁ := norm_LFunction_le_seven_mul h₁ hs
  have hL₂ := norm_LFunction_le_seven_mul h₂ hs
  have hL₁₂ := norm_LFunction_le_seven_mul h₁₂ hs
  rw [Nat.cast_mul] at hL₁₂
  unfold siegelH
  rw [norm_mul, norm_mul, norm_mul]
  calc ‖zetaTimes s‖ * ‖χ₁.LFunction s‖ * ‖χ₂.LFunction s‖ * ‖(prodChar χ₁ χ₂).LFunction s‖
      ≤ max CZ 1 * (7 * q₁) * (7 * q₂) * (7 * ((q₁ : ℝ) * q₂)) := by gcongr
    _ = 343 * max CZ 1 * ((q₁ : ℝ) * q₂) ^ 2 := by ring

theorem norm_siegelG_le : ∃ C : ℝ, 0 < C ∧ ∀ (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂),
    χ₁ ≠ 1 → χ₂ ≠ 1 → prodChar χ₁ χ₂ ≠ 1 → ∀ s ∈ Metric.sphere (2 : ℂ) (3 / 2),
      ‖siegelG χ₁ χ₂ s‖ ≤ C * ((q₁ : ℝ) * q₂) ^ 2 := by
  obtain ⟨C, hC, hH⟩ := norm_siegelH_le
  refine ⟨4 * C, by positivity, fun q₁ q₂ _ _ χ₁ χ₂ h₁ h₂ h₁₂ s hs => ?_⟩
  have hs' : ‖s - 2‖ = 3 / 2 := mem_sphere_iff_norm.mp hs
  have hHs := hH q₁ q₂ χ₁ χ₂ h₁ h₂ h₁₂ s (Metric.sphere_subset_closedBall hs)
  have hH1 := hH q₁ q₂ χ₁ χ₂ h₁ h₂ h₁₂ 1 (by
    rw [mem_closedBall_iff_norm]
    have : ‖(1 : ℂ) - 2‖ = 1 := by norm_num
    rw [this]; norm_num)
  have hsub : 1 / 2 ≤ ‖s - 1‖ := by
    have h1 : ‖s - 2‖ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := by
      have := norm_sub_le (s - 1) 1
      rwa [show s - 1 - 1 = s - 2 by ring] at this
    rw [hs', norm_one] at h1
    linarith
  have hne : s ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hsub
    linarith
  rw [siegelG, dslope_of_ne _ hne, slope, vsub_eq_sub, norm_smul, norm_inv]
  have hpos : 0 < ‖s - 1‖ := by linarith
  rw [inv_mul_le_iff₀ hpos]
  have hQ : 0 ≤ C * ((q₁ : ℝ) * q₂) ^ 2 := by positivity
  calc ‖siegelH χ₁ χ₂ s - siegelH χ₁ χ₂ 1‖ ≤ ‖siegelH χ₁ χ₂ s‖ + ‖siegelH χ₁ χ₂ 1‖ := norm_sub_le _ _
    _ ≤ C * ((q₁ : ℝ) * q₂) ^ 2 + C * ((q₁ : ℝ) * q₂) ^ 2 := add_le_add hHs hH1
    _ ≤ ‖s - 1‖ * (4 * C * ((q₁ : ℝ) * q₂) ^ 2) := by nlinarith

open scoped ComplexOrder in

theorem iteratedDeriv_siegelF_two {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (h₁ : χ₁ ^ 2 = 1) (h₂ : χ₂ ^ 2 = 1) :
    ∃ b : ℕ → ℝ, (∀ m, 0 ≤ b m) ∧ 1 ≤ b 0 ∧
      ∀ m : ℕ, iteratedDeriv m (siegelF χ₁ χ₂) 2 = (-1) ^ m * (m.factorial : ℂ) * (b m : ℂ) := by
  set a : ℕ → ℂ := fun n => siegelCoeff χ₁ χ₂ n with ha
  have ha0 : 0 ≤ a := fun n => siegelCoeff_nonneg h₁ h₂ n
  have habs : LSeries.abscissaOfAbsConv a < ((2 : ℝ) : EReal) :=
    lt_of_le_of_lt (abscissa_siegelCoeff_le χ₁ χ₂) (by norm_cast)
  have halt : ∀ m, 0 ≤ (-1) ^ m * iteratedDeriv m (LSeries a) ((2 : ℝ) : ℂ) :=
    fun m => LSeries.iteratedDeriv_alternating ha0 habs m
  have hopen : IsOpen {s : ℂ | 1 < s.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
  have heq : Set.EqOn (siegelF χ₁ χ₂) (LSeries a) {s : ℂ | 1 < s.re} :=
    fun s hs => (LSeries_siegelCoeff χ₁ χ₂ hs).symm
  have h2mem : ((2 : ℝ) : ℂ) ∈ {s : ℂ | 1 < s.re} := by
    simp
  have hid : ∀ m, iteratedDeriv m (siegelF χ₁ χ₂) 2
      = iteratedDeriv m (LSeries a) ((2 : ℝ) : ℂ) := fun m => by
    have := heq.iteratedDeriv_of_isOpen hopen m h2mem
    simpa using this
  refine ⟨fun m => ((-1) ^ m * iteratedDeriv m (LSeries a) ((2 : ℝ) : ℂ)).re / m.factorial,
    fun m => ?_, ?_, fun m => ?_⟩
  · have := (Complex.nonneg_iff.mp (halt m)).1
    positivity
  · have hsum : LSeriesSummable a ((2 : ℝ) : ℂ) :=
      LSeriesSummable_siegelCoeff χ₁ χ₂ (by simp)
    have hle : LSeries.term a ((2 : ℝ) : ℂ) 1 ≤ LSeries a ((2 : ℝ) : ℂ) :=
      le_hasSum hsum.LSeriesHasSum 1 (fun j _ => LSeries.term_nonneg (ha0 j) 2)
    have h1 : LSeries.term a ((2 : ℝ) : ℂ) 1 = 1 := by
      rw [LSeries.term_of_ne_zero one_ne_zero]
      simp [ha, siegelCoeff_one]
    rw [h1] at hle
    have hre := (Complex.le_def.mp hle).1
    simpa using hre
  · rw [hid m]
    beta_reduce
    have him := (Complex.nonneg_iff.mp (halt m)).2
    set z := (-1) ^ m * iteratedDeriv m (LSeries a) ((2 : ℝ) : ℂ) with hz
    have hz' : (z.re : ℂ) = z := by
      apply Complex.ext
      · simp
      · simpa using him
    have hmz : iteratedDeriv m (LSeries a) ((2 : ℝ) : ℂ) = (-1) ^ m * z := by
      rw [hz, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨m, rfl⟩, one_mul]
    have hfac : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    rw [hmz, ofReal_div, hz', ofReal_natCast]
    field_simp

theorem iteratedDeriv_const_div_sub_one (c : ℂ) (m : ℕ) :
    iteratedDeriv m (fun s : ℂ => c / (s - 1)) 2 = (-1) ^ m * (m.factorial : ℂ) * c := by
  have h1 : (fun s : ℂ => c / (s - 1)) = fun s : ℂ => c * (fun z : ℂ => Inv.inv (z - 1)) s := by
    funext s
    rw [div_eq_mul_inv]
  rw [h1, iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const, iteratedDeriv_eq_iterate]
  beta_reduce
  rw [iter_deriv_inv]
  norm_num
  ring

theorem iteratedDeriv_siegelG_two {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1) (h₁₂ : prodChar χ₁ χ₂ ≠ 1) {b : ℕ → ℝ}
    (hb : ∀ m : ℕ, iteratedDeriv m (siegelF χ₁ χ₂) 2 = (-1) ^ m * (m.factorial : ℂ) * (b m : ℂ))
    (m : ℕ) :
    iteratedDeriv m (siegelG χ₁ χ₂) 2
      = (-1) ^ m * (m.factorial : ℂ) * ((b m : ℂ) - siegelLam χ₁ χ₂) := by
  have hGd := differentiable_siegelG h₁ h₂ h₁₂
  have hopen : IsOpen {s : ℂ | s ≠ 1} := isOpen_ne
  have heq : Set.EqOn (siegelF χ₁ χ₂)
      (siegelG χ₁ χ₂ + fun s : ℂ => siegelLam χ₁ χ₂ / (s - 1)) {s : ℂ | s ≠ 1} := by
    intro s hs
    rw [Pi.add_apply, siegelG_of_ne_one χ₁ χ₂ hs]
    ring
  have h2 : (2 : ℂ) ∈ {s : ℂ | s ≠ 1} := by
    show (2 : ℂ) ≠ 1
    norm_num
  have hF := heq.iteratedDeriv_of_isOpen hopen m h2
  have hc1 : ContDiffAt ℂ m (siegelG χ₁ χ₂) 2 := hGd.contDiff.contDiffAt
  have hc2 : ContDiffAt ℂ m (fun s : ℂ => siegelLam χ₁ χ₂ / (s - 1)) 2 :=
    contDiffAt_const.div (contDiffAt_id.sub contDiffAt_const) (by norm_num)
  rw [iteratedDeriv_add hc1 hc2, iteratedDeriv_const_div_sub_one, hb m] at hF
  linear_combination -hF

theorem siegel_series : ∃ C : ℝ, 0 < C ∧ ∀ (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂),
    χ₁ ≠ 1 → χ₂ ≠ 1 → χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 → prodChar χ₁ χ₂ ≠ 1 →
    ∃ b : ℕ → ℝ, (∀ m, 0 ≤ b m) ∧ 1 ≤ b 0 ∧
      (∀ m : ℕ, ‖(b m : ℂ) - siegelLam χ₁ χ₂‖ ≤ C * ((q₁ : ℝ) * q₂) ^ 2 * (2 / 3) ^ m) ∧
      ∀ β : ℝ, β < 1 →
        HasSum (fun m : ℕ => ((b m : ℂ) - siegelLam χ₁ χ₂) * ((2 - β : ℝ) : ℂ) ^ m)
          (siegelF χ₁ χ₂ β - siegelLam χ₁ χ₂ / ((β : ℂ) - 1)) := by
  obtain ⟨C, hC, hG⟩ := norm_siegelG_le
  refine ⟨C, hC, fun q₁ q₂ _ _ χ₁ χ₂ h₁ h₂ hs₁ hs₂ h₁₂ => ?_⟩
  obtain ⟨b, hb, hb0, hbF⟩ := iteratedDeriv_siegelF_two hs₁ hs₂
  have hGd := differentiable_siegelG h₁ h₂ h₁₂
  have hder := iteratedDeriv_siegelG_two h₁ h₂ h₁₂ hbF
  refine ⟨b, hb, hb0, fun m => ?_, fun β hβ => ?_⟩
  · have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
      (by norm_num : (0 : ℝ) < 3 / 2) (hGd.diffContOnCl (s := Metric.ball (2 : ℂ) (3 / 2)))
      (hG q₁ q₂ χ₁ χ₂ h₁ h₂ h₁₂)
    rw [hder m, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast] at hcauchy
    have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    have h3 : ((m.factorial : ℝ) * (C * ((q₁ : ℝ) * q₂) ^ 2) / (3 / 2) ^ m)
        = m.factorial * (C * ((q₁ : ℝ) * q₂) ^ 2 * (2 / 3) ^ m) := by
      rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, inv_pow]
      field_simp
    rw [h3] at hcauchy
    exact le_of_mul_le_mul_left hcauchy hfac
  · have hβne : (β : ℂ) ≠ 1 := by
      intro h
      have : β = 1 := by exact_mod_cast h
      linarith
    have hT := Complex.hasSum_taylorSeries_of_entire hGd 2 (β : ℂ)
    rw [siegelG_of_ne_one χ₁ χ₂ hβne] at hT
    have hfun : (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • ((β : ℂ) - 2) ^ n •
          iteratedDeriv n (siegelG χ₁ χ₂) 2)
        = fun m : ℕ => ((b m : ℂ) - siegelLam χ₁ χ₂) * ((2 - β : ℝ) : ℂ) ^ m := by
      funext n
      have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      have hpow : ((2 - β : ℝ) : ℂ) ^ n = ((β : ℂ) - 2) ^ n * (-1) ^ n := by
        rw [← mul_pow]
        push_cast
        ring
      rw [hder n, smul_eq_mul, smul_eq_mul, hpow]
      field_simp
    rw [hfun] at hT
    exact hT

theorem estermann_real_core (C : ℝ) (hC : 1 ≤ C) : ∃ K : ℝ, 0 < K ∧
    ∀ (Q : ℝ) (lam : ℂ) (b : ℕ → ℝ) (β : ℝ) (S : ℂ), 1 ≤ Q → (∀ m, 0 ≤ b m) → 1 ≤ b 0 →
      (∀ m : ℕ, ‖(b m : ℂ) - lam‖ ≤ C * Q ^ 2 * (2 / 3) ^ m) → 7 / 8 ≤ β → β < 1 →
      HasSum (fun m : ℕ => ((b m : ℂ) - lam) * ((2 - β : ℝ) : ℂ) ^ m) S →
        1 / 2 - K * ‖lam‖ * Q ^ (8 * (1 - β)) / (1 - β) ≤ S.re - lam.re / (1 - β) := by
  refine ⟨Real.exp (1 / 4) * (8 * C), by positivity, ?_⟩
  intro Q lam b β S hQ hb hb0 hbd hβ hβ1 hS
  have hQ0 : 0 < Q := by linarith
  have hδ : 0 < 1 - β := by linarith
  have hδ8 : 1 - β ≤ 1 / 8 := by linarith
  set y : ℝ := 2 - β with hy
  have hy1 : 1 < y := by rw [hy]; linarith
  have hy0 : 0 < y := by linarith
  have hy98 : y ≤ 9 / 8 := by rw [hy]; linarith
  set D : ℝ := C * Q ^ 2 with hD
  have hD1 : 1 ≤ D := by
    have : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
    exact one_le_mul_of_one_le_of_one_le hC this

  set L : ℝ := Real.log (8 * D) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  set M : ℕ := ⌈4 * L⌉₊ + 1 with hM
  have hM_lb : 4 * L ≤ M := by
    rw [hM]
    push_cast
    have := Nat.le_ceil (4 * L)
    linarith
  have hM_ub : (M : ℝ) ≤ 4 * L + 2 := by
    rw [hM]
    push_cast
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * L)
    linarith

  have hA : 8 * D * (3 / 4) ^ M ≤ 1 := by
    have h34 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
      have := Real.add_one_le_exp (-(1 / 4) : ℝ)
      linarith
    have h1 : (3 / 4 : ℝ) ^ M ≤ Real.exp (-(1 / 4)) ^ M :=
      pow_le_pow_left₀ (by norm_num) h34 M
    have h2 : Real.exp (-(1 / 4)) ^ M = Real.exp (-(M / 4)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h3 : Real.exp (-(M / 4 : ℝ)) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp (-L) = (8 * D)⁻¹ := by
      rw [Real.exp_neg, hL, Real.exp_log (by linarith)]
    have h5 : (3 / 4 : ℝ) ^ M ≤ (8 * D)⁻¹ := by
      rw [h2] at h1
      rw [← h4]
      exact h1.trans h3
    calc 8 * D * (3 / 4) ^ M ≤ 8 * D * (8 * D)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by linarith)

  have hB : y ^ M ≤ Real.exp (1 / 4) * (8 * C) * Q ^ (8 * (1 - β)) := by
    have hy_exp : y ≤ Real.exp (1 - β) := by
      have := Real.add_one_le_exp (1 - β)
      rw [hy]
      linarith
    have h1 : y ^ M ≤ Real.exp (1 - β) ^ M := pow_le_pow_left₀ hy0.le hy_exp M
    have h2 : Real.exp (1 - β) ^ M = Real.exp (M * (1 - β)) := by
      rw [← Real.exp_nat_mul]
    have h3 : (M : ℝ) * (1 - β) ≤ 1 / 4 + 4 * (1 - β) * L := by
      calc (M : ℝ) * (1 - β) ≤ (4 * L + 2) * (1 - β) := mul_le_mul_of_nonneg_right hM_ub hδ.le
        _ = 4 * (1 - β) * L + 2 * (1 - β) := by ring
        _ ≤ 1 / 4 + 4 * (1 - β) * L := by linarith
    have h4 : Real.exp (1 / 4 + 4 * (1 - β) * L)
        = Real.exp (1 / 4) * ((8 * C) ^ (4 * (1 - β)) * Q ^ (8 * (1 - β))) := by
      rw [Real.exp_add]
      congr 1
      rw [Real.rpow_def_of_pos (by linarith : 0 < 8 * C), Real.rpow_def_of_pos hQ0,
        ← Real.exp_add]
      congr 1
      rw [hL, hD, show 8 * (C * Q ^ 2) = (8 * C) * Q ^ 2 by ring,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      ring
    have h5 : (8 * C) ^ (4 * (1 - β)) ≤ 8 * C := by
      calc (8 * C) ^ (4 * (1 - β)) ≤ (8 * C) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = 8 * C := Real.rpow_one _
    have hQpos : 0 < Q ^ (8 * (1 - β)) := Real.rpow_pos_of_pos hQ0 _
    calc y ^ M ≤ Real.exp (M * (1 - β)) := h2 ▸ h1
      _ ≤ Real.exp (1 / 4 + 4 * (1 - β) * L) := Real.exp_le_exp.mpr h3
      _ = Real.exp (1 / 4) * ((8 * C) ^ (4 * (1 - β)) * Q ^ (8 * (1 - β))) := h4
      _ ≤ Real.exp (1 / 4) * (8 * C * Q ^ (8 * (1 - β))) := by gcongr
      _ = Real.exp (1 / 4) * (8 * C) * Q ^ (8 * (1 - β)) := by ring

  set r : ℝ := lam.re with hr
  set t : ℕ → ℝ := fun m => (b m - r) * y ^ m with ht
  have hre : HasSum t S.re := by
    have h := Complex.hasSum_re hS
    have e : (fun m : ℕ => (((b m : ℂ) - lam) * ((y : ℝ) : ℂ) ^ m).re) = t := by
      funext m
      rw [← ofReal_pow, re_mul_ofReal, sub_re, ofReal_re]
    rwa [e] at h
  have htb : ∀ m, |t m| ≤ D * (3 / 4) ^ m := by
    intro m
    have h1 : |b m - r| ≤ D * (2 / 3) ^ m := by
      have := Complex.abs_re_le_norm ((b m : ℂ) - lam)
      rw [sub_re, ofReal_re] at this
      exact this.trans (hbd m)
    have h2 : |t m| = |b m - r| * y ^ m := by
      rw [ht]
      beta_reduce
      rw [abs_mul, abs_pow, abs_of_pos hy0]
    rw [h2]
    calc |b m - r| * y ^ m ≤ D * (2 / 3) ^ m * (9 / 8) ^ m := by gcongr
      _ = D * (3 / 4) ^ m := by
        rw [mul_assoc, ← mul_pow]
        norm_num
  have htail : HasSum (fun m => t (m + M)) (S.re - ∑ i ∈ Finset.range M, t i) :=
    (hasSum_nat_add_iff' M).mpr hre
  have hgeo : HasSum (fun m : ℕ => -(D * (3 / 4) ^ M) * (3 / 4) ^ m)
      (-(D * (3 / 4) ^ M) * (1 - 3 / 4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : -(D * (3 / 4) ^ M) * (1 - 3 / 4)⁻¹ ≤ S.re - ∑ i ∈ Finset.range M, t i := by
    refine hasSum_le (fun m => ?_) hgeo htail
    have := (abs_le.mp (htb (m + M))).1
    rw [pow_add] at this
    linarith
  have hfin : ∑ i ∈ Finset.range M, t i
      = ∑ i ∈ Finset.range M, b i * y ^ i - r * ((y ^ M - 1) / (y - 1)) := by
    rw [← geom_sum_eq hy1.ne' M, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ht]
    ring
  have hb0' : 1 ≤ ∑ i ∈ Finset.range M, b i * y ^ i := by
    have h0 : (0 : ℕ) ∈ Finset.range M := Finset.mem_range.mpr (by rw [hM]; omega)
    have := Finset.single_le_sum (f := fun i => b i * y ^ i)
      (fun i _ => mul_nonneg (hb i) (pow_nonneg hy0.le i)) h0
    simp only [pow_zero, mul_one] at this
    linarith
  have hy1' : y - 1 = 1 - β := by
    rw [hy]
    ring
  rw [hy1'] at hfin
  have h4 : (1 - 3 / 4 : ℝ)⁻¹ = 4 := by norm_num
  rw [h4] at hle
  have hmain : 1 / 2 - r * y ^ M / (1 - β) ≤ S.re - r / (1 - β) := by
    have : r * ((y ^ M - 1) / (1 - β)) = r * y ^ M / (1 - β) - r / (1 - β) := by ring
    linarith
  have hrn : r ≤ ‖lam‖ := Complex.re_le_norm lam
  have hfinal : r * y ^ M / (1 - β)
      ≤ Real.exp (1 / 4) * (8 * C) * ‖lam‖ * Q ^ (8 * (1 - β)) / (1 - β) := by
    apply div_le_div_of_nonneg_right _ hδ.le
    calc r * y ^ M ≤ ‖lam‖ * y ^ M := by gcongr
      _ ≤ ‖lam‖ * (Real.exp (1 / 4) * (8 * C) * Q ^ (8 * (1 - β))) := by gcongr
      _ = Real.exp (1 / 4) * (8 * C) * ‖lam‖ * Q ^ (8 * (1 - β)) := by ring
  linarith

theorem siegel_main_inequality : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂),
    χ₁ ≠ 1 → χ₂ ≠ 1 → χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 → prodChar χ₁ χ₂ ≠ 1 →
    ∀ β : ℝ, 7 / 8 ≤ β → β < 1 →
      1 / 2 - C₀ * ‖siegelLam χ₁ χ₂‖ * ((q₁ : ℝ) * q₂) ^ (8 * (1 - β)) / (1 - β)
        ≤ (siegelF χ₁ χ₂ β).re := by
  obtain ⟨C, hC, hser⟩ := siegel_series
  obtain ⟨K, hK, hcore⟩ := estermann_real_core (max C 1) (le_max_right _ _)
  refine ⟨K, hK, fun q₁ q₂ _ _ χ₁ χ₂ h₁ h₂ hs₁ hs₂ h₁₂ β hβ hβ1 => ?_⟩
  obtain ⟨b, hb, hb0, hbd, hsum⟩ := hser q₁ q₂ χ₁ χ₂ h₁ h₂ hs₁ hs₂ h₁₂
  have hQ : (1 : ℝ) ≤ (q₁ : ℝ) * q₂ := by
    have h1 : (1 : ℝ) ≤ q₁ := by exact_mod_cast NeZero.pos q₁
    have h2 : (1 : ℝ) ≤ q₂ := by exact_mod_cast NeZero.pos q₂
    nlinarith
  have hbd' : ∀ m : ℕ, ‖(b m : ℂ) - siegelLam χ₁ χ₂‖
      ≤ max C 1 * ((q₁ : ℝ) * q₂) ^ 2 * (2 / 3) ^ m := fun m =>
    (hbd m).trans (by gcongr; exact le_max_left _ _)
  have h := hcore _ _ b β _ hQ hb hb0 hbd' hβ hβ1 (hsum β hβ1)
  have hβ' : (1 : ℝ) - β ≠ 0 := by linarith
  have hre : (siegelF χ₁ χ₂ β - siegelLam χ₁ χ₂ / ((β : ℂ) - 1)).re
      - (siegelLam χ₁ χ₂).re / (1 - β) = (siegelF χ₁ χ₂ β).re := by
    have h1 : ((β : ℂ) - 1) = ((β - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [sub_re, h1, div_ofReal_re]
    have : β - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hre] at h
  exact h

end BHB.SW
end
end Src_BHB_SW_SiegelEstermann

section Src_BHB_SW_Siegel

open Complex

noncomputable section

namespace BHB.SW

theorem LFunction_im_eq_zero_of_sq_eq_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) (x : ℝ) : (χ.LFunction x).im = 0 := by
  have hinv : χ⁻¹ = χ := inv_eq_of_mul_eq_one_left (by rw [← sq]; exact hsq)
  have h := BHB.LFacts.LFunction_conj hχ (x : ℂ)
  rw [hinv, Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

theorem LFunction_re_pos_of_no_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) {β : ℝ} (hβ : β ≤ 1)
    (h : ∀ x : ℝ, β ≤ x → x < 1 → χ.LFunction x ≠ 0) : 0 < (χ.LFunction β).re := by
  set f : ℝ → ℝ := fun x => (χ.LFunction (x : ℂ)).re with hf
  have hcont : Continuous f := Complex.continuous_re.comp
    ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal)
  have hne : ∀ x : ℝ, β ≤ x → f x ≠ 0 := by
    intro x hx h0
    have him := LFunction_im_eq_zero_of_sq_eq_one hχ hsq x
    have hz : χ.LFunction x = 0 := Complex.ext h0 him
    by_cases hx1 : x < 1
    · exact h x hx hx1 hz
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ)
        (by simpa using not_lt.mp hx1) hz
  have h2 : 0 < f 2 := by
    have h := BHB.LFacts.norm_LFunction_sub_one_le (χ := χ) (s := ((2:ℝ):ℂ)) (by simp)
    have h' := Zeta23.RvM.pi_sq_div_six_sub_one_lt_one
    have hre : |(χ.LFunction ((2:ℝ):ℂ) - 1).re| ≤ ‖χ.LFunction ((2:ℝ):ℂ) - 1‖ :=
      Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.one_re] at hre
    have := abs_lt.mp (lt_of_le_of_lt (hre.trans h) h')
    show 0 < (χ.LFunction ((2:ℝ):ℂ)).re
    linarith [this.1]
  by_contra hneg
  have hneg : f β ≤ 0 := not_lt.mp hneg
  have hβ2 : β ≤ 2 := by linarith
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hβ2 hcont.continuousOn ⟨hneg, h2.le⟩
  exact hne x hx.1 hx0

theorem riemannZeta_real_neg {β : ℝ} (h1 : 1 / 2 ≤ β) (h2 : β < 1) :
    (riemannZeta β).im = 0 ∧ (riemannZeta β).re < 0 := by
  constructor
  · have h := riemannZeta_conj (β : ℂ)
    rw [Complex.conj_ofReal] at h
    exact Complex.conj_eq_iff_im.mp h.symm
  · have hσ : 0 < ((β : ℝ) : ℂ).re := by simp; linarith
    have hs : ((β : ℝ) : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hs0 : ((β : ℝ) : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hint := ZetaBnd_aux1b 1 le_rfl (σ := ((β : ℝ) : ℂ).re) (t := ((β : ℝ) : ℂ).im) hσ
    rw [re_add_im] at hint
    simp only [Nat.cast_one, Real.one_rpow] at hint
    rw [← Zeta0EqZeta (N := 1) one_pos hσ hs]
    simp only [riemannZeta0, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
      Complex.zero_cpow hs0, Nat.cast_one, Complex.one_cpow, div_one, div_zero, zero_add]
    set J := ∫ x in Set.Ioi (1 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) / (x : ℂ) ^ ((β : ℂ) + 1) with hJ
    have hJn : ‖J‖ ≤ 1 / β := by simpa using hint
    have hβ0 : 0 < β := by linarith
    have hsJ : ((β : ℂ) * J).re ≤ 1 := by
      calc ((β : ℂ) * J).re ≤ ‖(β : ℂ) * J‖ := Complex.re_le_norm _
        _ = β * ‖J‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
        _ ≤ β * (1 / β) := by gcongr
        _ = 1 := by field_simp
    have e : (-1 / (1 - (β : ℂ))).re = -1 / (1 - β) := by
      have : (-1 / (1 - (β : ℂ))) = ((-1 / (1 - β) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    simp only [Complex.add_re, Complex.one_re, e]
    have e2 : ((-1 : ℂ) / 2).re = -1 / 2 := by norm_num
    rw [e2]
    have hb : 2 ≤ 1 / (1 - β) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have : -1 / (1 - β) = -(1 / (1 - β)) := by ring
    linarith

theorem siegelF_re_neg {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] {χ₁ : DirichletCharacter ℂ q₁}
    {χ₂ : DirichletCharacter ℂ q₂} (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1) (hs₁ : χ₁ ^ 2 = 1)
    (hs₂ : χ₂ ^ 2 = 1) (h₁₂ : prodChar χ₁ χ₂ ≠ 1) {β : ℝ} (hβ : 1 / 2 ≤ β) (hβ1 : β < 1)
    (hz₁ : ∀ x : ℝ, β ≤ x → x < 1 → χ₁.LFunction x ≠ 0)
    (hz₂ : ∀ x : ℝ, β ≤ x → x < 1 → χ₂.LFunction x ≠ 0)
    (hz₁₂ : ∀ x : ℝ, β ≤ x → x < 1 → (prodChar χ₁ χ₂).LFunction x ≠ 0) :
    (siegelF χ₁ χ₂ β).re < 0 := by
  obtain ⟨hz_im, hz_re⟩ := riemannZeta_real_neg hβ hβ1
  have i1 := LFunction_im_eq_zero_of_sq_eq_one h₁ hs₁ β
  have i2 := LFunction_im_eq_zero_of_sq_eq_one h₂ hs₂ β
  have i3 := LFunction_im_eq_zero_of_sq_eq_one h₁₂ (prodChar_sq hs₁ hs₂) β
  have p1 := LFunction_re_pos_of_no_zero h₁ hs₁ hβ1.le hz₁
  have p2 := LFunction_re_pos_of_no_zero h₂ hs₂ hβ1.le hz₂
  have p3 := LFunction_re_pos_of_no_zero h₁₂ (prodChar_sq hs₁ hs₂) hβ1.le hz₁₂
  unfold siegelF
  simp only [Complex.mul_re, Complex.mul_im, hz_im, i1, i2, i3, mul_zero, zero_mul, sub_zero,
    add_zero]
  have hpos : 0 < (χ₁.LFunction β).re * (χ₂.LFunction β).re
      * ((prodChar χ₁ χ₂).LFunction β).re := by positivity
  nlinarith

theorem prod_primeFactors_one_sub_inv_ge (δ : ℝ) (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧
    ∀ q : ℕ, 0 < q → c * (q : ℝ) ^ (-δ) ≤ ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
  set N : ℕ := ⌈(2 : ℝ) ^ (1 / δ)⌉₊ with hN
  refine ⟨(1 / 2 : ℝ) ^ N, by positivity, fun q hq => ?_⟩

  have hterm : ∀ p ∈ q.primeFactors,
      (if p < N then (1 / 2 : ℝ) else 1) * (p : ℝ) ^ (-δ) ≤ 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hhalf : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
      have : (p : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hp2
      linarith
    have hle1 : (p : ℝ) ^ (-δ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hpos : 0 ≤ (p : ℝ) ^ (-δ) := Real.rpow_nonneg hp0.le _
    split_ifs with hpN
    · nlinarith
    · rw [one_mul]
      refine le_trans ?_ hhalf
      have hNp : (2 : ℝ) ^ (1 / δ) ≤ p :=
        (Nat.le_ceil _).trans (by exact_mod_cast not_lt.mp hpN)
      have h2 : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
              rw [← Real.rpow_mul (by norm_num)]
              rw [one_div, inv_mul_cancel₀ hδ.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hNp hδ.le
      rw [Real.rpow_neg hp0.le, one_div]
      exact inv_anti₀ (by norm_num) h2
  have hprod : ∏ p ∈ q.primeFactors, ((if p < N then (1 / 2 : ℝ) else 1) * (p : ℝ) ^ (-δ))
      ≤ ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    refine Finset.prod_le_prod (fun p hp => ?_) hterm
    have : (0 : ℝ) ≤ (p : ℝ) ^ (-δ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    split_ifs <;> positivity
  refine le_trans ?_ hprod
  rw [Finset.prod_mul_distrib]
  have h1 : (1 / 2 : ℝ) ^ N ≤ ∏ p ∈ q.primeFactors, (if p < N then (1 / 2 : ℝ) else 1) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    calc (q.primeFactors.filter (· < N)).card ≤ (Finset.range N).card :=
          Finset.card_le_card (fun p hp => by
            simp only [Finset.mem_filter] at hp
            exact Finset.mem_range.mpr hp.2)
      _ = N := Finset.card_range N
  have h2 : (q : ℝ) ^ (-δ) ≤ ∏ p ∈ q.primeFactors, (p : ℝ) ^ (-δ) := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
    have hdvd : ∏ p ∈ q.primeFactors, p ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
    have hpos : 0 < ∏ p ∈ q.primeFactors, p :=
      Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    have hcast : ∏ p ∈ q.primeFactors, (p : ℝ) = ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast]
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hpos) (by exact_mod_cast hdvd)
      (by linarith)
  exact mul_le_mul h1 h2 (Real.rpow_nonneg (Nat.cast_nonneg q) _)
    (Finset.prod_nonneg (fun p _ => by split_ifs <;> positivity))

theorem char_prime_eq_zero_of_dvd {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime)
    (hpq : p ∣ q) : χ (p : ZMod q) = 0 :=
  MulChar.map_nonunit χ (fun hu => (ZMod.isUnit_prime_iff_not_dvd hp).mp hu hpq)

theorem norm_LFunction_one_ge_of_prodChar_eq_one {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂} (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1)
    (hs₁ : χ₁ ^ 2 = 1) (h₁₂ : prodChar χ₁ χ₂ = 1) :
    ‖χ₁.LFunction 1‖ * ∏ p ∈ q₂.primeFactors, (1 - (p : ℝ)⁻¹)
      ≤ 2 ^ q₁ * ‖χ₂.LFunction 1‖ := by
  have hd1 : q₁ ∣ q₁ * q₂ := Dvd.intro q₂ rfl
  have hd2 : q₂ ∣ q₁ * q₂ := Dvd.intro_left q₁ rfl
  have heq : DirichletCharacter.changeLevel hd2 χ₂ = DirichletCharacter.changeLevel hd1 χ₁ := by
    have h12 : DirichletCharacter.changeLevel hd1 χ₁ * DirichletCharacter.changeLevel hd2 χ₂ = 1 :=
      h₁₂
    have hsq : DirichletCharacter.changeLevel hd1 χ₁ * DirichletCharacter.changeLevel hd1 χ₁ = 1 := by
      rw [← sq, ← map_pow, hs₁, map_one]
    calc DirichletCharacter.changeLevel hd2 χ₂
        = (DirichletCharacter.changeLevel hd1 χ₁ * DirichletCharacter.changeLevel hd1 χ₁)
            * DirichletCharacter.changeLevel hd2 χ₂ := by rw [hsq, one_mul]
      _ = DirichletCharacter.changeLevel hd1 χ₁
            * (DirichletCharacter.changeLevel hd1 χ₁ * DirichletCharacter.changeLevel hd2 χ₂) :=
          mul_assoc _ _ _
      _ = DirichletCharacter.changeLevel hd1 χ₁ := by rw [h12, mul_one]
  have hL1 := DirichletCharacter.LFunction_changeLevel hd1 χ₁ (s := 1) (.inl h₁)
  have hL2 := DirichletCharacter.LFunction_changeLevel hd2 χ₂ (s := 1) (.inl h₂)
  rw [heq, hL1] at hL2
  have hn := congrArg norm hL2
  rw [norm_mul, norm_mul, norm_prod, norm_prod] at hn
  have hq₁ : q₁ ≠ 0 := NeZero.ne q₁
  have hq₂ : q₂ ≠ 0 := NeZero.ne q₂
  have hpf : (q₁ * q₂).primeFactors = q₁.primeFactors ∪ q₂.primeFactors :=
    Nat.primeFactors_mul hq₁ hq₂

  have hpinv : ∀ p : ℕ, p.Prime → ‖(p : ℂ) ^ (-(1 : ℂ))‖ = (p : ℝ)⁻¹ := by
    intro p _
    rw [Complex.cpow_neg_one, norm_inv, Complex.norm_natCast]
  have hlow : ∏ p ∈ q₂.primeFactors, (1 - (p : ℝ)⁻¹)
      ≤ ∏ p ∈ (q₁ * q₂).primeFactors, ‖1 - χ₁ (p : ZMod q₁) * (p : ℂ) ^ (-(1 : ℂ))‖ := by
    have e : ∏ p ∈ q₂.primeFactors, (1 - (p : ℝ)⁻¹)
        = ∏ p ∈ (q₁ * q₂).primeFactors,
            (if p ∈ q₂.primeFactors then (1 - (p : ℝ)⁻¹) else 1) := by
      rw [Finset.prod_ite_mem, hpf, Finset.union_inter_cancel_right]
    rw [e]
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hpp.one_le)
      split_ifs
      · linarith
      · exact zero_le_one
    · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hinv0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
      by_cases hp1 : p ∣ q₁
      · rw [char_prime_eq_zero_of_dvd χ₁ hpp hp1, zero_mul, sub_zero, norm_one]
        split_ifs
        · linarith
        · exact le_rfl
      · have hp2 : p ∈ q₂.primeFactors := by
          rw [hpf, Finset.mem_union] at hp
          rcases hp with hp | hp
          · exact absurd (Nat.dvd_of_mem_primeFactors hp) hp1
          · exact hp
        rw [if_pos hp2]
        have hnm : ‖χ₁ (p : ZMod q₁) * (p : ℂ) ^ (-(1 : ℂ))‖ ≤ (p : ℝ)⁻¹ := by
          rw [norm_mul, hpinv p hpp]
          exact mul_le_of_le_one_left hinv0 (DirichletCharacter.norm_le_one χ₁ _)
        have := norm_sub_norm_le (1 : ℂ) (χ₁ (p : ZMod q₁) * (p : ℂ) ^ (-(1 : ℂ)))
        rw [norm_one] at this
        linarith
  have hupp : ∏ p ∈ (q₁ * q₂).primeFactors, ‖1 - χ₂ (p : ZMod q₂) * (p : ℂ) ^ (-(1 : ℂ))‖
      ≤ 2 ^ q₁ := by
    have e : ∏ p ∈ (q₁ * q₂).primeFactors, (if p ∈ q₁.primeFactors then (2 : ℝ) else 1)
        = 2 ^ q₁.primeFactors.card := by
      rw [Finset.prod_ite_mem, hpf, Finset.union_comm, Finset.union_inter_cancel_right,
        Finset.prod_const]
    have hcard : q₁.primeFactors.card ≤ q₁ := by
      calc q₁.primeFactors.card ≤ (Finset.Icc 1 q₁).card :=
            Finset.card_le_card (fun p hp => Finset.mem_Icc.mpr
              ⟨(Nat.prime_of_mem_primeFactors hp).one_le, Nat.le_of_mem_primeFactors hp⟩)
        _ = q₁ := by simp
    calc ∏ p ∈ (q₁ * q₂).primeFactors, ‖1 - χ₂ (p : ZMod q₂) * (p : ℂ) ^ (-(1 : ℂ))‖
        ≤ ∏ p ∈ (q₁ * q₂).primeFactors, (if p ∈ q₁.primeFactors then (2 : ℝ) else 1) := by
          refine Finset.prod_le_prod (fun p _ => norm_nonneg _) (fun p hp => ?_)
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hinv0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
          have hinv1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hpp.one_le)
          by_cases hp2 : p ∣ q₂
          · rw [char_prime_eq_zero_of_dvd χ₂ hpp hp2, zero_mul, sub_zero, norm_one]
            split_ifs
            · norm_num
            · exact le_rfl
          · have hp1 : p ∈ q₁.primeFactors := by
              rw [hpf, Finset.mem_union] at hp
              rcases hp with hp | hp
              · exact hp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) hp2
            rw [if_pos hp1]
            have hnm : ‖χ₂ (p : ZMod q₂) * (p : ℂ) ^ (-(1 : ℂ))‖ ≤ (p : ℝ)⁻¹ := by
              rw [norm_mul, hpinv p hpp]
              exact mul_le_of_le_one_left hinv0 (DirichletCharacter.norm_le_one χ₂ _)
            have := norm_sub_le (1 : ℂ) (χ₂ (p : ZMod q₂) * (p : ℂ) ^ (-(1 : ℂ)))
            rw [norm_one] at this
            linarith
      _ = 2 ^ q₁.primeFactors.card := e
      _ ≤ 2 ^ q₁ := pow_le_pow_right₀ (by norm_num) hcard
  calc ‖χ₁.LFunction 1‖ * ∏ p ∈ q₂.primeFactors, (1 - (p : ℝ)⁻¹)
      ≤ ‖χ₁.LFunction 1‖
          * ∏ p ∈ (q₁ * q₂).primeFactors, ‖1 - χ₁ (p : ZMod q₁) * (p : ℂ) ^ (-(1 : ℂ))‖ :=
        mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
    _ = ‖χ₂.LFunction 1‖
          * ∏ p ∈ (q₁ * q₂).primeFactors, ‖1 - χ₂ (p : ZMod q₂) * (p : ℂ) ^ (-(1 : ℂ))‖ := hn
    _ ≤ ‖χ₂.LFunction 1‖ * 2 ^ q₁ := mul_le_mul_of_nonneg_left hupp (norm_nonneg _)
    _ = 2 ^ q₁ * ‖χ₂.LFunction 1‖ := mul_comm _ _

theorem siegel_pair_bound : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂),
    χ₁ ≠ 1 → χ₂ ≠ 1 → χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 → prodChar χ₁ χ₂ ≠ 1 →
    ∀ β : ℝ, 7 / 8 ≤ β → β < 1 → (siegelF χ₁ χ₂ β).re ≤ 0 →
      (1 - β) * ((q₁ : ℝ) * q₂) ^ (-(8 * (1 - β)))
        ≤ C₁ * Real.log (2 * q₁) * Real.log (2 * q₁ * q₂) * ‖χ₂.LFunction 1‖ := by
  obtain ⟨C₀, hC₀, hmain⟩ := siegel_main_inequality
  obtain ⟨C, hC, hup⟩ := norm_LFunction_one_le_log
  refine ⟨2 * C₀ * C ^ 2, by positivity,
    fun q₁ q₂ _ _ χ₁ χ₂ h₁ h₂ hs₁ hs₂ h₁₂ β hβ hβ1 hF => ?_⟩
  have hm := hmain q₁ q₂ χ₁ χ₂ h₁ h₂ hs₁ hs₂ h₁₂ β hβ hβ1
  have hq1 : (1 : ℝ) ≤ q₁ := by exact_mod_cast NeZero.pos q₁
  have hq2 : (1 : ℝ) ≤ q₂ := by exact_mod_cast NeZero.pos q₂
  have hQ : 0 < (q₁ : ℝ) * q₂ := by positivity
  have h1β : 0 < 1 - β := by linarith
  set e : ℝ := 8 * (1 - β) with he
  set lam : ℝ := ‖siegelLam χ₁ χ₂‖ with hlam
  set P : ℝ := ((q₁ : ℝ) * q₂) ^ e with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos hQ _
  have h3 : 1 / 2 ≤ C₀ * lam * P / (1 - β) := by linarith
  have h4 : 1 - β ≤ 2 * C₀ * lam * P := by
    rw [le_div_iff₀ h1β] at h3
    linarith
  have hpow : P * ((q₁ : ℝ) * q₂) ^ (-e) = 1 := by
    rw [hP, ← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero]
  have h5 : (1 - β) * ((q₁ : ℝ) * q₂) ^ (-e) ≤ 2 * C₀ * lam := by
    calc (1 - β) * ((q₁ : ℝ) * q₂) ^ (-e)
        ≤ 2 * C₀ * lam * P * ((q₁ : ℝ) * q₂) ^ (-e) :=
          mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hQ.le _)
      _ = 2 * C₀ * lam := by rw [mul_assoc, hpow, mul_one]
  have hl1 := hup q₁ χ₁ h₁
  have hl12 := hup (q₁ * q₂) (prodChar χ₁ χ₂) h₁₂
  have hcast : (2 : ℝ) * ((q₁ * q₂ : ℕ) : ℝ) = 2 * q₁ * q₂ := by push_cast; ring
  rw [hcast] at hl12
  have hlog1 : 0 ≤ Real.log (2 * q₁) := Real.log_nonneg (by linarith)
  have hlog12 : 0 ≤ Real.log (2 * q₁ * q₂) := Real.log_nonneg (by nlinarith)
  have hlam_le : lam ≤ (C * Real.log (2 * q₁)) * ‖χ₂.LFunction 1‖
      * (C * Real.log (2 * q₁ * q₂)) := by
    rw [hlam, siegelLam, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hl1 (norm_nonneg _)) hl12 (norm_nonneg _)
      (mul_nonneg (mul_nonneg hC.le hlog1) (norm_nonneg _))
  calc (1 - β) * ((q₁ : ℝ) * q₂) ^ (-e) ≤ 2 * C₀ * lam := h5
    _ ≤ 2 * C₀ * ((C * Real.log (2 * q₁)) * ‖χ₂.LFunction 1‖
          * (C * Real.log (2 * q₁ * q₂))) := mul_le_mul_of_nonneg_left hlam_le (by positivity)
    _ = 2 * C₀ * C ^ 2 * Real.log (2 * q₁) * Real.log (2 * q₁ * q₂) * ‖χ₂.LFunction 1‖ := by
        ring

theorem siegel_of_good_pair (ε : ℝ) (hε : 0 < ε) (q₁ : ℕ) [NeZero q₁]
    (χ₁ : DirichletCharacter ℂ q₁) (h₁ : χ₁ ≠ 1) (hs₁ : χ₁ ^ 2 = 1) (β : ℝ) (hβ : 7 / 8 ≤ β)
    (hβ1 : β < 1) (hβε : 8 * (1 - β) ≤ ε / 2)
    (hF : ∀ (q₂ : ℕ) [NeZero q₂] (χ₂ : DirichletCharacter ℂ q₂), χ₂ ≠ 1 → χ₂ ^ 2 = 1 →
      prodChar χ₁ χ₂ ≠ 1 → (siegelF χ₁ χ₂ β).re ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q₂ : ℕ) [NeZero q₂] (χ₂ : DirichletCharacter ℂ q₂),
      χ₂ ≠ 1 → χ₂ ^ 2 = 1 → c * (q₂ : ℝ) ^ (-ε) ≤ ‖χ₂.LFunction 1‖ := by
  obtain ⟨C₁, hC₁, hpair⟩ := siegel_pair_bound
  obtain ⟨c₅, hc₅, hprod⟩ := prod_primeFactors_one_sub_inv_ge ε hε
  have hq1 : (1 : ℝ) ≤ q₁ := by exact_mod_cast NeZero.pos q₁
  have hq10 : (0 : ℝ) < q₁ := by linarith
  have hL1 : 0 < ‖χ₁.LFunction 1‖ :=
    norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero h₁)
  have hlog1 : 0 < Real.log (2 * q₁) := Real.log_pos (by linarith)
  have h1β : 0 < 1 - β := by linarith
  set a : ℝ := ε / 2 with ha
  have ha0 : 0 < a := by positivity

  set D : ℝ := C₁ * Real.log (2 * q₁) * ((2 * q₁ : ℝ) ^ a / a) with hD
  set E : ℝ := (1 - β) * (q₁ : ℝ) ^ (-a) with hE
  have hD0 : 0 < D := by
    have : 0 < (2 * q₁ : ℝ) ^ a := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have hE0 : 0 < E := mul_pos h1β (Real.rpow_pos_of_pos hq10 _)
  set cA : ℝ := E / D with hcA
  set cB : ℝ := ‖χ₁.LFunction 1‖ * c₅ / 2 ^ q₁ with hcB
  have hcA0 : 0 < cA := div_pos hE0 hD0
  have hcB0 : 0 < cB := by positivity
  refine ⟨min cA cB, lt_min hcA0 hcB0, fun q₂ _ χ₂ h₂ hs₂ => ?_⟩
  have hq2 : (1 : ℝ) ≤ q₂ := by exact_mod_cast NeZero.pos q₂
  have hq20 : (0 : ℝ) < q₂ := by linarith
  have hqε : 0 < (q₂ : ℝ) ^ (-ε) := Real.rpow_pos_of_pos hq20 _
  by_cases h₁₂ : prodChar χ₁ χ₂ = 1
  ·
    have h6 := norm_LFunction_one_ge_of_prodChar_eq_one h₁ h₂ hs₁ h₁₂
    have h5 := hprod q₂ (NeZero.pos q₂)
    have h2pow : (0 : ℝ) < 2 ^ q₁ := by positivity
    calc min cA cB * (q₂ : ℝ) ^ (-ε) ≤ cB * (q₂ : ℝ) ^ (-ε) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hqε.le
      _ = ‖χ₁.LFunction 1‖ * (c₅ * (q₂ : ℝ) ^ (-ε)) / 2 ^ q₁ := by rw [hcB]; ring
      _ ≤ ‖χ₁.LFunction 1‖ * (∏ p ∈ q₂.primeFactors, (1 - (p : ℝ)⁻¹)) / 2 ^ q₁ := by
          gcongr
      _ ≤ ‖χ₂.LFunction 1‖ := by
          rw [div_le_iff₀ h2pow]
          linarith
  ·
    have h7 := hpair q₁ q₂ χ₁ χ₂ h₁ h₂ hs₁ hs₂ h₁₂ β hβ hβ1 (hF q₂ χ₂ h₂ hs₂ h₁₂)
    have hQ1 : (1 : ℝ) ≤ (q₁ : ℝ) * q₂ := by nlinarith

    have hleft : E * (q₂ : ℝ) ^ (-a) ≤ (1 - β) * ((q₁ : ℝ) * q₂) ^ (-(8 * (1 - β))) := by
      have h1 : ((q₁ : ℝ) * q₂) ^ (-a) ≤ ((q₁ : ℝ) * q₂) ^ (-(8 * (1 - β))) :=
        Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      have h2 : ((q₁ : ℝ) * q₂) ^ (-a) = (q₁ : ℝ) ^ (-a) * (q₂ : ℝ) ^ (-a) :=
        Real.mul_rpow hq10.le hq20.le
      calc E * (q₂ : ℝ) ^ (-a) = (1 - β) * (((q₁ : ℝ) * q₂) ^ (-a)) := by rw [hE, h2]; ring
        _ ≤ (1 - β) * ((q₁ : ℝ) * q₂) ^ (-(8 * (1 - β))) :=
          mul_le_mul_of_nonneg_left h1 h1β.le

    have hlog12 : Real.log (2 * q₁ * q₂) ≤ (2 * q₁ : ℝ) ^ a / a * (q₂ : ℝ) ^ a := by
      have h := Real.log_le_rpow_div (x := 2 * (q₁ : ℝ) * q₂) (by positivity) ha0
      rw [Real.mul_rpow (by positivity) hq20.le] at h
      calc Real.log (2 * q₁ * q₂) ≤ (2 * q₁ : ℝ) ^ a * (q₂ : ℝ) ^ a / a := h
        _ = (2 * q₁ : ℝ) ^ a / a * (q₂ : ℝ) ^ a := by ring
    have hright : C₁ * Real.log (2 * q₁) * Real.log (2 * q₁ * q₂) * ‖χ₂.LFunction 1‖
        ≤ D * (q₂ : ℝ) ^ a * ‖χ₂.LFunction 1‖ := by
      have : C₁ * Real.log (2 * q₁) * Real.log (2 * q₁ * q₂)
          ≤ C₁ * Real.log (2 * q₁) * ((2 * q₁ : ℝ) ^ a / a * (q₂ : ℝ) ^ a) :=
        mul_le_mul_of_nonneg_left hlog12 (by positivity)
      calc C₁ * Real.log (2 * q₁) * Real.log (2 * q₁ * q₂) * ‖χ₂.LFunction 1‖
          ≤ C₁ * Real.log (2 * q₁) * ((2 * q₁ : ℝ) ^ a / a * (q₂ : ℝ) ^ a)
              * ‖χ₂.LFunction 1‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = D * (q₂ : ℝ) ^ a * ‖χ₂.LFunction 1‖ := by rw [hD]; ring
    have hkey : E * (q₂ : ℝ) ^ (-a) ≤ D * (q₂ : ℝ) ^ a * ‖χ₂.LFunction 1‖ :=
      hleft.trans (h7.trans hright)
    have hqa : 0 < (q₂ : ℝ) ^ (-a) := Real.rpow_pos_of_pos hq20 _
    have hcancel : (q₂ : ℝ) ^ a * (q₂ : ℝ) ^ (-a) = 1 := by
      rw [← Real.rpow_add hq20, add_neg_cancel, Real.rpow_zero]
    have hdouble : (q₂ : ℝ) ^ (-a) * (q₂ : ℝ) ^ (-a) = (q₂ : ℝ) ^ (-ε) := by
      rw [← Real.rpow_add hq20]
      congr 1
      rw [ha]; ring
    have hkey2 : E * (q₂ : ℝ) ^ (-ε) ≤ D * ‖χ₂.LFunction 1‖ := by
      calc E * (q₂ : ℝ) ^ (-ε) = E * (q₂ : ℝ) ^ (-a) * (q₂ : ℝ) ^ (-a) := by
            rw [← hdouble]; ring
        _ ≤ D * (q₂ : ℝ) ^ a * ‖χ₂.LFunction 1‖ * (q₂ : ℝ) ^ (-a) :=
            mul_le_mul_of_nonneg_right hkey hqa.le
        _ = D * ‖χ₂.LFunction 1‖ * ((q₂ : ℝ) ^ a * (q₂ : ℝ) ^ (-a)) := by ring
        _ = D * ‖χ₂.LFunction 1‖ := by rw [hcancel, mul_one]
    calc min cA cB * (q₂ : ℝ) ^ (-ε) ≤ cA * (q₂ : ℝ) ^ (-ε) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hqε.le
      _ = E * (q₂ : ℝ) ^ (-ε) / D := by rw [hcA]; ring
      _ ≤ ‖χ₂.LFunction 1‖ := by
          rw [div_le_iff₀ hD0]
          linarith

theorem siegel (ε : ℝ) (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 → c * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖ := by
  set δ : ℝ := min (ε / 16) (1 / 8) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 / 8 := min_le_right _ _
  have hδ2 : δ ≤ ε / 16 := min_le_left _ _
  by_cases hA : ∃ (q₁ : ℕ) (_ : NeZero q₁) (χ₁ : DirichletCharacter ℂ q₁) (β : ℝ),
      χ₁ ≠ 1 ∧ χ₁ ^ 2 = 1 ∧ 1 - δ < β ∧ β < 1 ∧ χ₁.LFunction β = 0
  ·
    obtain ⟨q₁, _, χ₁, β, h₁, hs₁, hβ, hβ1, hzero⟩ := hA
    refine siegel_of_good_pair ε hε q₁ χ₁ h₁ hs₁ β (by linarith) hβ1 (by linarith) ?_
    intro q₂ _ χ₂ _ _ _
    have h0 : siegelF χ₁ χ₂ β = 0 := by simp [siegelF, hzero]
    rw [h0]
    simp
  · by_cases hB : ∃ (q₁ : ℕ) (_ : NeZero q₁) (χ₁ : DirichletCharacter ℂ q₁), χ₁ ≠ 1 ∧ χ₁ ^ 2 = 1
    ·
      obtain ⟨q₁, _, χ₁, h₁, hs₁⟩ := hB
      have hnz : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 →
          ∀ x : ℝ, 1 - δ < x → x < 1 → χ.LFunction x ≠ 0 := by
        intro q _ χ hχ hsq x hx hx1 h0
        exact hA ⟨q, inferInstance, χ, x, hχ, hsq, hx, hx1, h0⟩
      refine siegel_of_good_pair ε hε q₁ χ₁ h₁ hs₁ (1 - δ / 2) (by linarith) (by linarith)
        (by linarith) ?_
      intro q₂ _ χ₂ h₂ hs₂ h₁₂
      exact (siegelF_re_neg h₁ h₂ hs₁ hs₂ h₁₂ (by linarith) (by linarith)
        (fun x hx hx1 => hnz q₁ χ₁ h₁ hs₁ x (by linarith) hx1)
        (fun x hx hx1 => hnz q₂ χ₂ h₂ hs₂ x (by linarith) hx1)
        (fun x hx hx1 => hnz (q₁ * q₂) (prodChar χ₁ χ₂) h₁₂ (prodChar_sq hs₁ hs₂) x
          (by linarith) hx1)).le
    ·
      refine ⟨1, one_pos, fun q _ χ hχ hsq => ?_⟩
      exact absurd ⟨q, inferInstance, χ, hχ, hsq⟩ hB

end BHB.SW
end
end Src_BHB_SW_Siegel

section Src_BHB_SW_Perron

open Complex
open ArithmeticFunction (vonMangoldt)

noncomputable section

namespace BHB.SW

theorem perron_kernel {c : ℝ} (hc : 0 < c) {y : ℝ} (hy : 0 < y) :
    (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = ((max (1 - y⁻¹) 0 : ℝ) : ℂ) := by
  set g : ℝ → ℂ := fun u => (Set.Ioc (0:ℝ) 1).indicator (fun _ => (1:ℂ)) u
    - (Set.Ioc (0:ℝ) 1).indicator (fun t : ℝ => (t:ℂ) ^ (1:ℂ)) u with hg
  have hM : ∀ s : ℂ, 0 < s.re → HasMellin g s (1 / (s * (s + 1))) := by
    intro s hs
    have h1 := hasMellin_one_Ioc hs
    have h2 := hasMellin_cpow_Ioc 1 (s := s) (by simp; linarith)
    have h3 := hasMellin_sub h1.1 h2.1
    rw [h1.2, h2.2] at h3
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    have hs1 : s + 1 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have e : 1 / (s * (s + 1)) = 1 / s - 1 / (s + 1) := by
      field_simp
      ring
    rw [e]
    exact h3
  have hgx : ∀ u : ℝ, 0 < u → g u = ((max (1 - u) 0 : ℝ) : ℂ) := by
    intro u hu
    by_cases h1 : u ≤ 1
    · simp [hg, Set.indicator, Set.mem_Ioc, hu, h1]
    · have h1' : 1 - u ≤ 0 := by linarith [not_le.mp h1]
      simp [hg, Set.indicator, Set.mem_Ioc, hu, h1, max_eq_right h1']
  have hpos : 0 < y⁻¹ := inv_pos.mpr hy
  have hcont : ContinuousAt g y⁻¹ := by
    have h : g =ᶠ[nhds y⁻¹] fun u => ((max (1 - u) 0 : ℝ) : ℂ) := by
      filter_upwards [lt_mem_nhds hpos] with u hu using hgx u hu
    exact ContinuousAt.congr (by fun_prop) h.symm
  have hVI : Complex.VerticalIntegrable (mellin g) c := by
    unfold Complex.VerticalIntegrable
    have hfun : (fun t : ℝ => mellin g ((c : ℂ) + t * I))
        = fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
      funext t
      exact (hM _ (by simp [hc])).2
    rw [hfun]
    have hn1 : ∀ t : ℝ, ‖(c : ℂ) + t * I‖ = Real.sqrt (c ^ 2 + t ^ 2) := fun t => by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp
    have hn2 : ∀ t : ℝ, ‖(c : ℂ) + t * I + 1‖ = Real.sqrt ((c + 1) ^ 2 + t ^ 2) := fun t => by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp
    have hprod : ∀ t : ℝ, c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖ := fun t => by
      rw [hn1, hn2]
      have h0 : 0 ≤ c ^ 2 + t ^ 2 := by positivity
      calc c ^ 2 + t ^ 2 = Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2) :=
            (Real.mul_self_sqrt h0).symm
        _ ≤ Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt ((c + 1) ^ 2 + t ^ 2) := by
            gcongr
            nlinarith
    have hc2 : 0 < c ^ 2 := by positivity
    have hcont : Continuous fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
      apply Continuous.div continuous_const (by fun_prop)
      intro t h0
      have h1 := hprod t
      rw [← norm_mul, h0, norm_zero] at h1
      nlinarith [sq_nonneg t]
    refine MeasureTheory.Integrable.mono' (integrable_inv_one_add_sq.const_mul (max 1 (1 / c ^ 2)))
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    have hpos : 0 < c ^ 2 + t ^ 2 := by positivity
    have hK1 : (1 : ℝ) ≤ max 1 (1 / c ^ 2) := le_max_left _ _
    have hK2 : 1 / c ^ 2 ≤ max 1 (1 / c ^ 2) := le_max_right _ _
    have hK3 : 1 ≤ max 1 (1 / c ^ 2) * c ^ 2 := by
      calc (1 : ℝ) = 1 / c ^ 2 * c ^ 2 := by field_simp
        _ ≤ max 1 (1 / c ^ 2) * c ^ 2 := by gcongr
    rw [norm_div, norm_one, norm_mul]
    calc 1 / (‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖) ≤ 1 / (c ^ 2 + t ^ 2) := by
          gcongr
          exact hprod t
      _ ≤ max 1 (1 / c ^ 2) * (1 + t ^ 2)⁻¹ := by
          have h1t : 0 < 1 + t ^ 2 := by positivity
          have hmain : 1 + t ^ 2 ≤ max 1 (1 / c ^ 2) * (c ^ 2 + t ^ 2) := by
            nlinarith [sq_nonneg t]
          rw [div_le_iff₀ hpos]
          calc (1 : ℝ) = (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := (mul_inv_cancel₀ h1t.ne').symm
            _ ≤ (max 1 (1 / c ^ 2) * (c ^ 2 + t ^ 2)) * (1 + t ^ 2)⁻¹ := by gcongr
            _ = max 1 (1 / c ^ 2) * (1 + t ^ 2)⁻¹ * (c ^ 2 + t ^ 2) := by ring
  have key := mellinInv_mellin_eq c g hpos (hM c (by simpa using hc)).1 hVI hcont
  rw [hgx _ hpos] at key
  rw [← key, mellinInv]
  rw [Complex.real_smul]
  congr 1
  · push_cast; ring
  · congr 1
    funext t
    rw [(hM _ (by simp [hc])).2, smul_eq_mul]
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have e : ((y⁻¹ : ℝ) : ℂ) ^ (-((c : ℂ) + t * I)) = (y : ℂ) ^ ((c : ℂ) + t * I) := by
      rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hy.le]; exact Real.pi_pos.ne), Complex.cpow_neg, inv_inv]
    rw [e]
    ring

namespace Perron

def twistLam {q : ℕ} (χ : DirichletCharacter ℂ q) : ℕ → ℂ :=
  (fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (vonMangoldt n : ℂ))

theorem twistLam_apply {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    twistLam χ n = χ n * (vonMangoldt n : ℂ) := rfl

theorem neg_logDeriv_LFunction_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    -(deriv χ.LFunction s / χ.LFunction s) = LSeries (twistLam χ) s := by
  unfold twistLam
  rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs, neg_div]

theorem LSeriesSummable_twistLam {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (twistLam χ) s :=
  DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs

theorem norm_term_twistLam_le {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) :
    ‖LSeries.term (twistLam χ) s n‖
      ≤ ‖LSeries.term (fun n : ℕ => (vonMangoldt n : ℂ)) (s.re : ℂ) n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with h
  · exact le_rfl
  · rw [Complex.ofReal_re, twistLam_apply, norm_mul]
    gcongr
    calc ‖(χ n : ℂ)‖ * ‖(vonMangoldt n : ℂ)‖ ≤ 1 * ‖(vonMangoldt n : ℂ)‖ := by
          gcongr
          exact DirichletCharacter.norm_le_one χ _
      _ = ‖(vonMangoldt n : ℂ)‖ := one_mul _

theorem twistLam_zero {q : ℕ} (χ : DirichletCharacter ℂ q) : twistLam χ 0 = 0 := by
  simp [twistLam_apply]

theorem re_line (c t : ℝ) : ((c : ℂ) + t * I).re = c := by simp

theorem line_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : (c : ℂ) + t * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [re_line] at this
  simp at this
  linarith

theorem line_add_one_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : (c : ℂ) + t * I + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

theorem sq_add_sq_le_norm_mul {c : ℝ} (hc : 0 < c) (t : ℝ) :
    c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖ := by
  have hn1 : ‖(c : ℂ) + t * I‖ = Real.sqrt (c ^ 2 + t ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp
  have hn2 : ‖(c : ℂ) + t * I + 1‖ = Real.sqrt ((c + 1) ^ 2 + t ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp
  rw [hn1, hn2]
  have h0 : 0 ≤ c ^ 2 + t ^ 2 := by positivity
  calc c ^ 2 + t ^ 2 = Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2) :=
        (Real.mul_self_sqrt h0).symm
    _ ≤ Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt ((c + 1) ^ 2 + t ^ 2) := by
        gcongr
        nlinarith

theorem norm_kernel_le {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ ≤ 1 / (c ^ 2 + t ^ 2) := by
  have hpos : 0 < c ^ 2 + t ^ 2 := by positivity
  rw [norm_div, norm_one, norm_mul]
  gcongr
  exact sq_add_sq_le_norm_mul hc t

theorem continuous_kernel {c : ℝ} (hc : 0 < c) :
    Continuous fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  apply Continuous.div continuous_const (by fun_prop)
  intro t
  exact mul_ne_zero (line_ne_zero hc t) (line_add_one_ne_zero hc t)

theorem integrable_kernel {c : ℝ} (hc : 0 < c) :
    MeasureTheory.Integrable fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  have hc2 : 0 < c ^ 2 := by positivity
  refine MeasureTheory.Integrable.mono' (integrable_inv_one_add_sq.const_mul (max 1 (1 / c ^ 2)))
    (continuous_kernel hc).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have hpos : 0 < c ^ 2 + t ^ 2 := by positivity
  have hK1 : (1 : ℝ) ≤ max 1 (1 / c ^ 2) := le_max_left _ _
  have hK2 : 1 / c ^ 2 ≤ max 1 (1 / c ^ 2) := le_max_right _ _
  have hK3 : 1 ≤ max 1 (1 / c ^ 2) * c ^ 2 := by
    calc (1 : ℝ) = 1 / c ^ 2 * c ^ 2 := by field_simp
      _ ≤ max 1 (1 / c ^ 2) * c ^ 2 := by gcongr
  refine (norm_kernel_le hc t).trans ?_
  have h1t : 0 < 1 + t ^ 2 := by positivity
  have hmain : 1 + t ^ 2 ≤ max 1 (1 / c ^ 2) * (c ^ 2 + t ^ 2) := by
    nlinarith [sq_nonneg t]
  rw [div_le_iff₀ hpos]
  calc (1 : ℝ) = (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := (mul_inv_cancel₀ h1t.ne').symm
    _ ≤ (max 1 (1 / c ^ 2) * (c ^ 2 + t ^ 2)) * (1 + t ^ 2)⁻¹ := by gcongr
    _ = max 1 (1 / c ^ 2) * (1 + t ^ 2)⁻¹ * (c ^ 2 + t ^ 2) := by ring

theorem integrable_cpow_mul_kernel {c : ℝ} (hc : 0 < c) {y : ℝ} (hy : 0 < y) (a : ℂ) :
    MeasureTheory.Integrable fun t : ℝ =>
      (y : ℂ) ^ ((c : ℂ) + t * I + a) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hcont : Continuous fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + t * I + a) :=
    Continuous.const_cpow (by fun_prop) (Or.inl hy0)
  have h := (integrable_kernel hc).bdd_mul (c := y ^ (c + a.re)) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
      simp)
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [mul_one_div]

theorem continuousOn_perronIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 0 < x) : ContinuousOn (perronIntegrand χ x) {s : ℂ | 1 < s.re} := by
  have hU : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hne1 : ∀ s ∈ {s : ℂ | 1 < s.re}, s ≠ 1 := by
    intro s hs h
    rw [h] at hs
    simp at hs
  have hL : DifferentiableOn ℂ χ.LFunction {s : ℂ | 1 < s.re} := fun s hs =>
    (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl (hne1 s hs))).differentiableWithinAt
  have hL' : DifferentiableOn ℂ (deriv χ.LFunction) {s : ℂ | 1 < s.re} := hL.deriv hU
  have hnz : ∀ s ∈ {s : ℂ | 1 < s.re}, χ.LFunction s ≠ 0 := fun s hs =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr (hne1 s hs)) (le_of_lt hs)
  have hden : ∀ s ∈ {s : ℂ | 1 < s.re}, s * (s + 1) ≠ 0 := by
    intro s hs
    have hs' : 1 < s.re := hs
    refine mul_ne_zero ?_ ?_
    · intro h
      rw [h] at hs'
      simp at hs'
      linarith
    · intro h
      have := congrArg Complex.re h
      simp at this
      linarith
  have hcpow : ContinuousOn (fun s : ℂ => (x : ℂ) ^ (s + 1)) {s : ℂ | 1 < s.re} :=
    (Continuous.const_cpow (by fun_prop) (Or.inl hx0)).continuousOn
  have hid : ContinuousOn (fun s : ℂ => s * (s + 1)) {s : ℂ | 1 < s.re} := by fun_prop
  exact (((hL'.continuousOn.div hL.continuousOn hnz).neg).mul hcpow).div hid hden

end Perron

open Perron

theorem norm_logDeriv_LFunction_le_of_one_lt : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ), 1 < s.re →
      ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ (s.re - 1)⁻¹ + C := by
  obtain ⟨C, hC, hζ⟩ := triv_bound_zeta
  refine ⟨C + 1, by linarith, fun q _ χ s hs => ?_⟩
  have hσ : 1 < ((s.re : ℝ) : ℂ).re := by simpa using hs
  have hsumΛ : LSeriesSummable (fun n : ℕ => (vonMangoldt n : ℂ)) (s.re : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hσ
  have hsumχ := LSeriesSummable_twistLam χ hs

  have hterm : ∀ n : ℕ, LSeries.term (fun n : ℕ => (vonMangoldt n : ℂ)) (s.re : ℂ) n
      = ((‖LSeries.term (fun n : ℕ => (vonMangoldt n : ℂ)) (s.re : ℂ) n‖ : ℝ) : ℂ) := by
    intro n
    rw [LSeries.norm_term_eq, LSeries.term_def]
    split_ifs with h
    · simp
    · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [Complex.ofReal_re, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.ofReal_div,
        Complex.ofReal_cpow hn]
      simp
  have hreal : LSeries (fun n : ℕ => (vonMangoldt n : ℂ)) (s.re : ℂ)
      = ((∑' n : ℕ, ‖LSeries.term (fun n : ℕ => (vonMangoldt n : ℂ)) (s.re : ℂ) n‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, LSeries]
    exact tsum_congr hterm
  have h1 : ‖deriv χ.LFunction s / χ.LFunction s‖ = ‖LSeries (twistLam χ) s‖ := by
    rw [← neg_logDeriv_LFunction_eq_LSeries χ hs, norm_neg]
  have h2 : ‖LSeries (twistLam χ) s‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => (vonMangoldt n : ℂ)) (s.re : ℂ) n‖ := by
    rw [LSeries]
    refine (norm_tsum_le_tsum_norm hsumχ.norm).trans ?_
    exact Summable.tsum_le_tsum (norm_term_twistLam_le χ s) hsumχ.norm hsumΛ.norm
  have h3 : ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => (vonMangoldt n : ℂ)) (s.re : ℂ) n‖
      = ‖LSeries (fun n : ℕ => (vonMangoldt n : ℂ)) (s.re : ℂ)‖ := by
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg]
    exact tsum_nonneg fun n => norm_nonneg _
  have h4 := hζ s.re 0 hs
  rw [show ((s.re : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = (s.re : ℂ) by simp,
    ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσ] at h4
  rw [h1]
  linarith

theorem integrable_perronIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x c : ℝ}
    (hx : 0 < x) (hc : 1 < c) :
    MeasureTheory.Integrable (fun t : ℝ => perronIntegrand χ x ((c : ℂ) + t * I)) := by
  obtain ⟨C, hC, hbd⟩ := norm_logDeriv_LFunction_le_of_one_lt
  have hc0 : 0 < c := by linarith
  have hcont : Continuous fun t : ℝ => perronIntegrand χ x ((c : ℂ) + t * I) := by
    refine (continuousOn_perronIntegrand χ hx).comp_continuous (by fun_prop) fun t => ?_
    show 1 < ((c : ℂ) + t * I).re
    rw [re_line]
    exact hc
  refine MeasureTheory.Integrable.mono'
    ((integrable_kernel hc0).norm.const_mul (((c - 1)⁻¹ + C) * x ^ (c + 1)))
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have h1 := hbd q χ ((c : ℂ) + t * I) (by rw [re_line]; exact hc)
  rw [re_line] at h1
  have hre : ((c : ℂ) + t * I + 1).re = c + 1 := by simp
  have hxc : 0 ≤ x ^ (c + 1) := Real.rpow_nonneg hx.le _
  unfold perronIntegrand
  rw [norm_div, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre, one_div, norm_inv,
    ← div_eq_mul_inv]
  gcongr

theorem psi1_eq_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x c : ℝ}
    (hx : 0 < x) (hc : 1 < c) :
    psi1 χ x = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, perronIntegrand χ x ((c : ℂ) + t * I) := by
  have hc0 : 0 < c := by linarith
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  set k : ℝ → ℂ := fun t =>
    (x : ℂ) ^ ((c : ℂ) + t * I + 1) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) with hk
  set F : ℕ → ℝ → ℂ := fun n t => LSeries.term (twistLam χ) ((c : ℂ) + t * I) n * k t with hF
  have hsum : LSeriesSummable (twistLam χ) (c : ℂ) := LSeriesSummable_twistLam χ (by simpa using hc)
  have hkint : MeasureTheory.Integrable k := integrable_cpow_mul_kernel hc0 hx 1

  have hP : ∀ t : ℝ, perronIntegrand χ x ((c : ℂ) + t * I) = ∑' n : ℕ, F n t := by
    intro t
    have hs : 1 < ((c : ℂ) + t * I).re := by rw [re_line]; exact hc
    simp only [hF]
    rw [tsum_mul_right]
    unfold perronIntegrand
    rw [neg_logDeriv_LFunction_eq_LSeries χ hs, mul_div_assoc]
    rfl
  have hnormterm : ∀ (n : ℕ) (t : ℝ),
      ‖LSeries.term (twistLam χ) ((c : ℂ) + t * I) n‖ = ‖LSeries.term (twistLam χ) (c : ℂ) n‖ := by
    intro n t
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, re_line, Complex.ofReal_re]
  have hnorm : ∀ (n : ℕ) (t : ℝ), ‖F n t‖ = ‖LSeries.term (twistLam χ) (c : ℂ) n‖ * ‖k t‖ := by
    intro n t
    simp only [hF]
    rw [norm_mul, hnormterm]
  have hFint : ∀ n : ℕ, MeasureTheory.Integrable (F n) := by
    intro n
    have hcont : Continuous fun t : ℝ => LSeries.term (twistLam χ) ((c : ℂ) + t * I) n := by
      simp only [LSeries.term_def₀ (twistLam_zero χ)]
      exact continuous_const.mul (Continuous.const_cpow (by fun_prop)
        (Or.inr fun t => neg_ne_zero.mpr (line_ne_zero hc0 t)))
    exact hkint.bdd_mul (c := ‖LSeries.term (twistLam χ) (c : ℂ) n‖) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (hnormterm n t).le)
  have hFsum : Summable fun n : ℕ => ∫ t : ℝ, ‖F n t‖ := by
    simp_rw [hnorm, MeasureTheory.integral_const_mul]
    exact hsum.norm.mul_right _
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hFint hFsum

  have hint : ∀ n : ℕ, ∫ t : ℝ, F n t = (2 * Real.pi : ℂ) *
      (if n ∈ Finset.Icc 1 ⌊x⌋₊ then (vonMangoldt n : ℂ) * χ n * ((x : ℂ) - n) else 0) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hF]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hy : 0 < x / n := div_pos hx hn0
      have hker := perron_kernel hc0 hy
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hFn : ∀ t : ℝ, F n t = (twistLam χ n * x) *
          (((x / n : ℝ) : ℂ) ^ ((c : ℂ) + t * I)
            / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) := by
        intro t
        simp only [hF, hk]
        rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_add _ _ hx0, Complex.cpow_one,
          Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx.le hn0.le, Complex.ofReal_natCast]
        ring
      have hval : ∫ t : ℝ, ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + t * I)
            / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
          = (2 * Real.pi : ℂ) * ((max (1 - (x / n)⁻¹) 0 : ℝ) : ℂ) := by
        have h2pi : (2 * Real.pi : ℂ) * (1 / (2 * Real.pi)) = 1 := by field_simp
        rw [← hker, ← mul_assoc, h2pi, one_mul]
      simp_rw [hFn]
      rw [MeasureTheory.integral_const_mul, hval]
      split_ifs with hmem
      · have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp (Finset.mem_Icc.mp hmem).2
        have hmax : max (1 - (x / n)⁻¹) 0 = 1 - n / x := by
          rw [inv_div, max_eq_left]
          rw [sub_nonneg, div_le_one hx]
          exact hnx
        rw [hmax, twistLam_apply]
        push_cast
        field_simp
      · have hnx : x ≤ n := by
          by_contra h
          rw [not_le] at h
          exact hmem (Finset.mem_Icc.mpr ⟨hn, (Nat.le_floor_iff hx.le).mpr h.le⟩)
        have hmax : max (1 - (x / n)⁻¹) 0 = 0 := by
          rw [inv_div, max_eq_right]
          rw [sub_nonpos, one_le_div hx]
          exact hnx
        rw [hmax]
        simp
  rw [show (fun t : ℝ => perronIntegrand χ x ((c : ℂ) + t * I)) = fun t => ∑' n : ℕ, F n t
    from funext hP, ← hswap]
  simp_rw [hint]
  rw [tsum_mul_left, ← mul_assoc]
  have hpi : (1 / (2 * Real.pi) : ℂ) * (2 * Real.pi) = 1 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  rw [hpi, one_mul, tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) (fun n hn => if_neg hn)]
  unfold psi1
  exact Finset.sum_congr rfl fun n hn => (if_pos hn).symm

end BHB.SW
end
end Src_BHB_SW_Perron

section Src_BHB_SW_Contour

open Complex

noncomputable section

namespace BHB.SW

theorem one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem rpow_perron_line {x c : ℝ} (hx : 1 < x) (hc : c = 1 + (Real.log x)⁻¹) :
    x ^ (c + 1) = Real.exp 1 * x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx
  rw [Real.rpow_def_of_pos hx0, hc]
  have e : Real.log x * (1 + (Real.log x)⁻¹ + 1) = 1 + ((2 : ℕ) : ℝ) * Real.log x := by
    field_simp
    push_cast
    ring
  rw [e, Real.exp_add, Real.exp_nat_mul, Real.exp_log hx0]

theorem sq_im_le_norm_mul (s : ℂ) : s.im ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
  have h1 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have h2 : |s.im| ≤ ‖s + 1‖ := by simpa using Complex.abs_im_le_norm (s + 1)
  calc s.im ^ 2 = |s.im| * |s.im| := by rw [← sq, sq_abs]
    _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)

theorem quarter_add_sq_le_norm_mul {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    1 / 4 + s.im ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
  have h1 : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h2 : ‖s + 1‖ ^ 2 = (s.re + 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
    ring
  have h3 : ‖s‖ ≤ ‖s + 1‖ := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, h1, h2]
    nlinarith
  calc 1 / 4 + s.im ^ 2 ≤ s.re ^ 2 + s.im ^ 2 := by nlinarith
    _ = ‖s‖ * ‖s‖ := by rw [← h1]; ring
    _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)

theorem norm_perronIntegrand_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 0 < x) {s : ℂ} {M D : ℝ}
    (hM : ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ M) (hD : 0 < D) (hDs : D ≤ ‖s‖ * ‖s + 1‖) :
    ‖perronIntegrand χ x s‖ ≤ M * x ^ (s.re + 1) / D := by
  have hxp : 0 ≤ x ^ (s.re + 1) := Real.rpow_nonneg hx.le _
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hre : (s + 1).re = s.re + 1 := by simp
  unfold perronIntegrand
  rw [norm_div, norm_mul, norm_neg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre]
  calc ‖deriv χ.LFunction s / χ.LFunction s‖ * x ^ (s.re + 1) / (‖s‖ * ‖s + 1‖)
      ≤ M * x ^ (s.re + 1) / (‖s‖ * ‖s + 1‖) := by
        apply div_le_div_of_nonneg_right _ (hD.le.trans hDs)
        exact mul_le_mul_of_nonneg_right hM hxp
    _ ≤ M * x ^ (s.re + 1) / D := div_le_div_of_nonneg_left (mul_nonneg hM0 hxp) hD hDs

theorem norm_setIntegral_Ioi_le {g : ℝ → ℂ} {K T : ℝ} (hT : 0 < T)
    (hg : ∀ t, T < t → ‖g t‖ ≤ K / t ^ 2) : ‖∫ t in Set.Ioi T, g t‖ ≤ K / T := by
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => K * t ^ (-2 : ℝ)) (Set.Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hT).const_mul K
  have hle : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi T)), ‖g t‖ ≤ K * t ^ (-2 : ℝ) := by
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := hT.trans ht
    have h := hg t ht
    rw [Real.rpow_neg ht0.le, Real.rpow_two, ← div_eq_mul_inv]
    exact h
  calc ‖∫ t in Set.Ioi T, g t‖ ≤ ∫ t in Set.Ioi T, K * t ^ (-2 : ℝ) :=
        MeasureTheory.norm_integral_le_of_norm_le hint hle
    _ = K / T := by
        rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hT]
        have e : (-2 : ℝ) + 1 = -1 := by norm_num
        rw [e, Real.rpow_neg_one]
        field_simp

theorem differentiableOn_perronIntegrand {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {x : ℝ} (hx : 0 < x) {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b) (hT : 0 ≤ T)
    (hL : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| ≤ T → χ.LFunction s ≠ 0) :
    DifferentiableOn ℂ (perronIntegrand χ x) (Set.uIcc a b ×ℂ Set.uIcc (-T) T) := by
  intro s hs
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by linarith : -T ≤ T), Complex.mem_reProdIm] at hs
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hs
  have hL' : χ.LFunction s ≠ 0 := hL s h1 h2 (abs_le.mpr ⟨h3, h4⟩)
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at h1
    linarith
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hdL : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ
  have hddL : DifferentiableAt ℂ (deriv χ.LFunction) s := hdL.deriv.differentiableAt
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hpow : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ (s + 1)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hx0)
  have hden : DifferentiableAt ℂ (fun s : ℂ => s * (s + 1)) s := by fun_prop
  apply DifferentiableAt.differentiableWithinAt
  unfold perronIntegrand
  exact DifferentiableAt.div (DifferentiableAt.mul
    (DifferentiableAt.neg (DifferentiableAt.div hddL hdL.differentiableAt hL')) hpow) hden
    (mul_ne_zero hs0 hs1)

theorem norm_perron_tail_le : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (x T : ℝ), 3 ≤ x → 1 ≤ T →
      ‖(∫ t : ℝ, perronIntegrand χ x (((1 + (Real.log x)⁻¹ : ℝ) : ℂ) + t * I))
        - ∫ t in (-T)..T, perronIntegrand χ x (((1 + (Real.log x)⁻¹ : ℝ) : ℂ) + t * I)‖
        ≤ C * x ^ 2 * Real.log x / T := by
  obtain ⟨C, hC, hP2⟩ := norm_logDeriv_LFunction_le_of_one_lt
  refine ⟨2 * (Real.exp 1 * (1 + C)), by positivity, fun q _ χ x T hx hT => ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlog1 : 1 < Real.log x := one_lt_log_of_three_le hx
  have hlog : 0 < Real.log x := by linarith
  have hT0 : 0 < T := by linarith
  set c : ℝ := 1 + (Real.log x)⁻¹ with hc_def
  have hc : 1 < c := by
    have : 0 < (Real.log x)⁻¹ := inv_pos.mpr hlog
    linarith
  set f : ℝ → ℂ := fun t => perronIntegrand χ x ((c : ℂ) + t * I) with hf
  have hint : MeasureTheory.Integrable f := integrable_perronIntegrand χ hx0 hc
  set K : ℝ := (Real.log x + C) * (Real.exp 1 * x ^ 2) with hK
  have hbound : ∀ t : ℝ, t ≠ 0 → ‖f t‖ ≤ K / t ^ 2 := by
    intro t ht
    have hre : ((c : ℂ) + t * I).re = c := by simp
    have him : ((c : ℂ) + t * I).im = t := by simp
    have hM : ‖deriv χ.LFunction ((c : ℂ) + t * I) / χ.LFunction ((c : ℂ) + t * I)‖
        ≤ Real.log x + C := by
      have h := hP2 q χ ((c : ℂ) + t * I) (by rw [hre]; exact hc)
      rw [hre] at h
      have e : (c - 1)⁻¹ = Real.log x := by
        rw [hc_def, add_sub_cancel_left, inv_inv]
      rwa [e] at h
    have hD : 0 < t ^ 2 := by positivity
    have hDs : t ^ 2 ≤ ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖ := by
      have h := sq_im_le_norm_mul ((c : ℂ) + t * I)
      rwa [him] at h
    have h := norm_perronIntegrand_le χ hx0 hM hD hDs
    rw [hre, rpow_perron_line hx1 hc_def] at h
    exact h
  have h1 := intervalIntegral.integral_Iic_sub_Iic (hint.integrableOn (s := Set.Iic (-T)))
    (hint.integrableOn (s := Set.Iic T))
  have h2 := intervalIntegral.integral_Iic_add_Ioi (hint.integrableOn (s := Set.Iic T))
    (hint.integrableOn (s := Set.Ioi T))
  have h3 : ∫ t in Set.Iic (-T), f t = ∫ t in Set.Ioi T, f (-t) := (integral_comp_neg_Ioi T f).symm
  have e : (∫ t : ℝ, f t) - ∫ t in (-T)..T, f t
      = (∫ t in Set.Ioi T, f (-t)) + ∫ t in Set.Ioi T, f t := by
    rw [← h1, ← h2, h3]
    ring
  have b1 : ‖∫ t in Set.Ioi T, f (-t)‖ ≤ K / T := norm_setIntegral_Ioi_le hT0 fun t ht => by
    have h := hbound (-t) (by linarith)
    rwa [neg_sq] at h
  have b2 : ‖∫ t in Set.Ioi T, f t‖ ≤ K / T :=
    norm_setIntegral_Ioi_le hT0 fun t ht => hbound t (by linarith)
  have hK2 : K ≤ Real.exp 1 * (1 + C) * x ^ 2 * Real.log x := by
    have h : Real.log x + C ≤ (1 + C) * Real.log x := by nlinarith
    calc K = (Real.log x + C) * (Real.exp 1 * x ^ 2) := hK
      _ ≤ ((1 + C) * Real.log x) * (Real.exp 1 * x ^ 2) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = Real.exp 1 * (1 + C) * x ^ 2 * Real.log x := by ring
  rw [e]
  calc ‖(∫ t in Set.Ioi T, f (-t)) + ∫ t in Set.Ioi T, f t‖
      ≤ K / T + K / T := (norm_add_le _ _).trans (add_le_add b1 b2)
    _ = 2 * K / T := by ring
    _ ≤ 2 * (Real.exp 1 * (1 + C) * x ^ 2 * Real.log x) / T := by gcongr
    _ = 2 * (Real.exp 1 * (1 + C)) * x ^ 2 * Real.log x / T := by ring

theorem norm_perron_segment_le : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (x W T M : ℝ), 3 ≤ x → 0 < W → W ≤ 1 / 2 → 1 ≤ T →
      0 ≤ M →
      (∀ s : ℂ, 1 - W ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
        χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ M) →
      ‖∫ t in (-T)..T, perronIntegrand χ x (((1 + (Real.log x)⁻¹ : ℝ) : ℂ) + t * I)‖
        ≤ C * x ^ 2 * (M / T ^ 2 + M * x ^ (-W)) := by
  refine ⟨3 * Real.exp 1 + 4 * Real.pi, by positivity,
    fun q _ χ hχ x W T M hx hW hW' hT hM hreg => ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlog1 : 1 < Real.log x := one_lt_log_of_three_le hx
  have hlog : 0 < Real.log x := by linarith
  have hT0 : 0 < T := by linarith
  have hxW : 0 ≤ x ^ (-W) := Real.rpow_nonneg hx0.le _
  set c : ℝ := 1 + (Real.log x)⁻¹ with hc_def
  have hc1 : 1 < c := by
    have : 0 < (Real.log x)⁻¹ := inv_pos.mpr hlog
    linarith
  have hc2 : c ≤ 2 := by
    have : (Real.log x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlog1.le
    linarith
  have ha : 0 < 1 - W := by linarith
  have hac : 1 - W ≤ c := by linarith
  set f : ℂ → ℂ := perronIntegrand χ x with hf
  have H : DifferentiableOn ℂ f (Set.uIcc (1 - W) c ×ℂ Set.uIcc (-T) T) :=
    differentiableOn_perronIntegrand hχ hx0 ha hac hT0.le
      (fun s h1 h2 h3 => (hreg s h1 (h2.trans hc2) h3).1)

  have hrect : (∫ σ : ℝ in (1 - W)..c, f (σ + ((-T : ℝ) : ℂ) * I))
      - (∫ σ : ℝ in (1 - W)..c, f (σ + (T : ℂ) * I))
      + I • (∫ y : ℝ in (-T)..T, f ((c : ℂ) + y * I))
      - I • (∫ y : ℝ in (-T)..T, f (((1 - W : ℝ) : ℂ) + y * I)) = 0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨1 - W, -T⟩ ⟨c, T⟩ H

  set E : ℝ := M * (Real.exp 1 * x ^ 2) / T ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have hedge : ∀ σ τ : ℝ, 1 - W ≤ σ → σ ≤ c → |τ| = T → ‖f ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ E := by
    intro σ τ h1 h2 h3
    have hre : ((σ : ℂ) + τ * I).re = σ := by simp
    have him : ((σ : ℂ) + τ * I).im = τ := by simp
    have hMs := (hreg ((σ : ℂ) + τ * I) (by rw [hre]; exact h1) (by rw [hre]; linarith)
      (by rw [him, h3])).2
    have hDs : T ^ 2 ≤ ‖(σ : ℂ) + τ * I‖ * ‖(σ : ℂ) + τ * I + 1‖ := by
      have h := sq_im_le_norm_mul ((σ : ℂ) + τ * I)
      rwa [him, ← sq_abs, h3] at h
    have h := norm_perronIntegrand_le χ hx0 hMs (by positivity : 0 < T ^ 2) hDs
    rw [hre] at h
    refine h.trans ?_
    have hmono : x ^ (σ + 1) ≤ x ^ (c + 1) :=
      Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    rw [rpow_perron_line hx1 hc_def] at hmono
    rw [hE]
    gcongr
  have hlen : |c - (1 - W)| ≤ 3 / 2 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hhor : ∀ τ : ℝ, |τ| = T →
      ‖∫ σ : ℝ in (1 - W)..c, f (σ + (τ : ℂ) * I)‖ ≤ E * (3 / 2) := by
    intro τ hτ
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - W) (b := c) (C := E)
      (f := fun σ : ℝ => f (σ + (τ : ℂ) * I)) (fun σ hσ => by
        rw [Set.uIoc_of_le hac] at hσ
        exact hedge σ τ hσ.1.le hσ.2 hτ)
    exact h.trans (mul_le_mul_of_nonneg_left hlen hE0)
  have hA := hhor (-T) (by rw [abs_neg, abs_of_pos hT0])
  have hB := hhor T (abs_of_pos hT0)

  set P : ℝ := M * (x ^ 2 * x ^ (-W)) with hP
  have hP0 : 0 ≤ P := by positivity
  have hleft_pt : ∀ y : ℝ, |y| ≤ T →
      ‖f (((1 - W : ℝ) : ℂ) + y * I)‖ ≤ P * 4 * (1 + y ^ 2)⁻¹ := by
    intro y hy
    have hre : (((1 - W : ℝ) : ℂ) + y * I).re = 1 - W := by simp
    have him : (((1 - W : ℝ) : ℂ) + y * I).im = y := by simp
    have hMs := (hreg (((1 - W : ℝ) : ℂ) + y * I) (by rw [hre]) (by rw [hre]; linarith)
      (by rw [him]; exact hy)).2
    have hDs : 1 / 4 + y ^ 2 ≤ ‖((1 - W : ℝ) : ℂ) + y * I‖ * ‖((1 - W : ℝ) : ℂ) + y * I + 1‖ := by
      have h := quarter_add_sq_le_norm_mul (s := ((1 - W : ℝ) : ℂ) + y * I)
        (by rw [hre]; linarith)
      rwa [him] at h
    have h := norm_perronIntegrand_le χ hx0 hMs (by positivity : (0 : ℝ) < 1 / 4 + y ^ 2) hDs
    rw [hre] at h
    have hpow : x ^ (1 - W + 1) = x ^ 2 * x ^ (-W) := by
      rw [show 1 - W + 1 = (2 : ℝ) + -W by ring, Real.rpow_add hx0, Real.rpow_two]
    rw [hpow] at h
    refine h.trans ?_
    have h1y : 0 < 1 + y ^ 2 := by positivity
    have hq : 0 < 1 / 4 + y ^ 2 := by positivity
    rw [div_le_iff₀ hq]
    calc M * (x ^ 2 * x ^ (-W)) = P * ((1 + y ^ 2) * (1 + y ^ 2)⁻¹) := by
          rw [mul_inv_cancel₀ h1y.ne', mul_one]
      _ ≤ P * ((4 * (1 / 4 + y ^ 2)) * (1 + y ^ 2)⁻¹) := by
          gcongr
          nlinarith [sq_nonneg y]
      _ = P * 4 * (1 + y ^ 2)⁻¹ * (1 / 4 + y ^ 2) := by ring
  have hgint : MeasureTheory.Integrable (fun y : ℝ => P * 4 * (1 + y ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (P * 4)
  have hL : ‖∫ y : ℝ in (-T)..T, f (((1 - W : ℝ) : ℂ) + y * I)‖ ≤ 4 * Real.pi * P := by
    have hTT : -T ≤ T := by linarith
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
      (f := fun y : ℝ => f (((1 - W : ℝ) : ℂ) + y * I))
      (g := fun y : ℝ => P * 4 * (1 + y ^ 2)⁻¹) hTT
      (Filter.Eventually.of_forall fun y hy => hleft_pt y (abs_le.mpr ⟨hy.1.le, hy.2⟩))
      hgint.intervalIntegrable
    refine h.trans ?_
    rw [intervalIntegral.integral_of_le hTT]
    have h0 : 0 ≤ᵐ[MeasureTheory.volume] fun y : ℝ => P * 4 * (1 + y ^ 2)⁻¹ :=
      Filter.Eventually.of_forall fun y => by
        have : 0 < 1 + y ^ 2 := by positivity
        show 0 ≤ P * 4 * (1 + y ^ 2)⁻¹
        positivity
    refine (MeasureTheory.setIntegral_le_integral hgint h0).trans ?_
    rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]
    exact le_of_eq (by ring)

  set J₀ : ℂ := ∫ y : ℝ in (-T)..T, f ((c : ℂ) + y * I) with hJ₀
  set A : ℂ := ∫ σ : ℝ in (1 - W)..c, f (σ + ((-T : ℝ) : ℂ) * I) with hAdef
  set B : ℂ := ∫ σ : ℝ in (1 - W)..c, f (σ + (T : ℂ) * I) with hBdef
  set L : ℂ := ∫ y : ℝ in (-T)..T, f (((1 - W : ℝ) : ℂ) + y * I) with hLdef
  have hJ : I • J₀ = I • L - A + B := by linear_combination hrect
  have hnorm : ‖J₀‖ = ‖I • J₀‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hnormL : ‖I • L‖ = ‖L‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hpi : 0 < Real.pi := Real.pi_pos
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hMT : 0 ≤ M / T ^ 2 := by positivity
  have hMx : 0 ≤ M * x ^ (-W) := by positivity
  rw [hnorm, hJ]
  calc ‖I • L - A + B‖ ≤ ‖I • L‖ + ‖A‖ + ‖B‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ = ‖L‖ + ‖A‖ + ‖B‖ := by rw [hnormL]
    _ ≤ 4 * Real.pi * P + E * (3 / 2) + E * (3 / 2) := add_le_add (add_le_add hL hA) hB
    _ = 3 * Real.exp 1 * (x ^ 2 * (M / T ^ 2)) + 4 * Real.pi * (x ^ 2 * (M * x ^ (-W))) := by
        rw [hE, hP]
        ring
    _ ≤ (3 * Real.exp 1 + 4 * Real.pi) * (x ^ 2 * (M / T ^ 2))
        + (3 * Real.exp 1 + 4 * Real.pi) * (x ^ 2 * (M * x ^ (-W))) := by
        gcongr <;> linarith
    _ = (3 * Real.exp 1 + 4 * Real.pi) * x ^ 2 * (M / T ^ 2 + M * x ^ (-W)) := by ring

theorem norm_psi1_le_of_logDeriv_bound : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (x W T M : ℝ), 3 ≤ x → 0 < W → W ≤ 1 / 2 → 1 ≤ T →
      0 ≤ M →
      (∀ s : ℂ, 1 - W ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
        χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ M) →
      ‖psi1 χ x‖ ≤ C * x ^ 2 * (Real.log x / T + M / T ^ 2 + M * x ^ (-W)) := by
  obtain ⟨C₁, hC₁, htail⟩ := norm_perron_tail_le
  obtain ⟨C₂, hC₂, hseg⟩ := norm_perron_segment_le
  refine ⟨C₁ + C₂, by positivity, fun q _ χ hχ x W T M hx hW hW' hT hM hreg => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hc : 1 < 1 + (Real.log x)⁻¹ := by
    have : 0 < (Real.log x)⁻¹ := inv_pos.mpr hlog
    linarith
  have h1 := htail q χ x T hx hT
  have h2 := hseg q χ hχ x W T M hx hW hW' hT hM hreg
  rw [psi1_eq_integral χ hx0 hc]
  set J : ℂ := ∫ t : ℝ, perronIntegrand χ x (((1 + (Real.log x)⁻¹ : ℝ) : ℂ) + t * I) with hJ
  set J₀ : ℂ := ∫ t in (-T)..T, perronIntegrand χ x (((1 + (Real.log x)⁻¹ : ℝ) : ℂ) + t * I)
    with hJ₀
  have hJle : ‖J‖ ≤ C₁ * x ^ 2 * Real.log x / T + C₂ * x ^ 2 * (M / T ^ 2 + M * x ^ (-W)) := by
    calc ‖J‖ = ‖(J - J₀) + J₀‖ := by ring_nf
      _ ≤ ‖J - J₀‖ + ‖J₀‖ := norm_add_le _ _
      _ ≤ _ := add_le_add h1 h2
  have hpi : ‖(1 / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h2' : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2', div_le_one (by positivity)]
    linarith
  have hT0 : 0 < T := by linarith
  have hxW : 0 ≤ x ^ (-W) := Real.rpow_nonneg hx0.le _
  have hA : 0 ≤ Real.log x / T := by positivity
  have hB : 0 ≤ M / T ^ 2 + M * x ^ (-W) := by positivity
  calc ‖(1 / (2 * Real.pi) : ℂ) * J‖ = ‖(1 / (2 * Real.pi) : ℂ)‖ * ‖J‖ := norm_mul _ _
    _ ≤ 1 * ‖J‖ := by gcongr
    _ = ‖J‖ := one_mul _
    _ ≤ C₁ * x ^ 2 * Real.log x / T + C₂ * x ^ 2 * (M / T ^ 2 + M * x ^ (-W)) := hJle
    _ = C₁ * x ^ 2 * (Real.log x / T) + C₂ * x ^ 2 * (M / T ^ 2 + M * x ^ (-W)) := by ring
    _ ≤ (C₁ + C₂) * x ^ 2 * (Real.log x / T) + (C₁ + C₂) * x ^ 2 * (M / T ^ 2 + M * x ^ (-W)) := by
        gcongr <;> linarith
    _ = (C₁ + C₂) * x ^ 2 * (Real.log x / T + M / T ^ 2 + M * x ^ (-W)) := by ring

end BHB.SW
end
end Src_BHB_SW_Contour

section Src_BHB_SW_Range

open Complex

noncomputable section

namespace BHB.SW

theorem ell_le_in_range {A B : ℝ} (hB : 0 < B) {x : ℝ} (hx : 16 ≤ x) {q : ℕ}
    [NeZero q] (hq : (q : ℝ) ≤ Real.log x ^ A) {t : ℝ} (ht : |t| ≤ Real.log x ^ B) :
    ell q t ≤ (A + B + 2) * Real.log (Real.log x) := by
  set L := Real.log x with hL
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hL2 : 2 ≤ L := by
    have h16 : Real.log 16 ≤ L := Real.log_le_log (by norm_num) hx
    have e : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast
      ring
    linarith
  have hL0 : 0 < L := by linarith
  have hLB : 1 ≤ L ^ B := Real.one_le_rpow (by linarith) hB.le
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hbound : (q : ℝ) * (|t| + 2) ≤ L ^ (A + B + 2) := by
    have e : L ^ (A + B + 2) = L ^ A * (L ^ B * L ^ 2) := by
      rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_two]
      ring
    rw [e]
    have h4 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
    have h5 : L ^ B * 4 ≤ L ^ B * L ^ 2 := mul_le_mul_of_nonneg_left h4 (by linarith)
    have h1 : |t| + 2 ≤ L ^ B * L ^ 2 := by linarith
    have h0 : 0 ≤ |t| + 2 := by positivity
    exact mul_le_mul hq h1 h0 hLA.le
  unfold ell
  calc Real.log ((q : ℝ) * (|t| + 2)) ≤ Real.log (L ^ (A + B + 2)) :=
        Real.log_le_log (by positivity) hbound
    _ = (A + B + 2) * Real.log L := Real.log_rpow hL0 _

open Asymptotics in

theorem eventually_range_ineq (D θ : ℝ) (hθ : 0 < θ) (k : ℕ) : ∃ x₀ : ℝ, 16 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → D * Real.log (Real.log x) ^ k ≤ Real.log x ^ θ := by
  have hD : (0 : ℝ) < 1 / (|D| + 1) := by positivity
  have ho : (fun x : ℝ => Real.log (Real.log x) ^ (k : ℝ)) =o[Filter.atTop]
      fun x : ℝ => Real.log x ^ θ :=
    (isLittleO_log_rpow_rpow_atTop (k : ℝ) hθ).comp_tendsto Real.tendsto_log_atTop
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp (ho.bound hD)
  refine ⟨max x₁ 16, le_max_right _ _, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hx
  have hb := hx₁ x (le_trans (le_max_left _ _) hx)
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hP : 0 < Real.log x ^ θ := Real.rpow_pos_of_pos hL θ
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hP] at hb
  calc D * Real.log (Real.log x) ^ k ≤ |D * Real.log (Real.log x) ^ k| := le_abs_self _
    _ = |D| * |Real.log (Real.log x) ^ k| := abs_mul _ _
    _ ≤ |D| * (1 / (|D| + 1) * Real.log x ^ θ) := by gcongr
    _ = |D| / (|D| + 1) * Real.log x ^ θ := by ring
    _ ≤ 1 * Real.log x ^ θ := by
        gcongr
        rw [div_le_one (by positivity)]
        linarith
    _ = Real.log x ^ θ := one_mul _

theorem logDeriv_bound_in_range (A B : ℝ) (hA : 0 < A) (hB : 0 < B) : ∃ x₀ : ℝ, 16 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ s : ℂ,
        1 - Real.log x ^ (-(1 / 2 : ℝ)) ≤ s.re → s.re ≤ 2 → |s.im| ≤ Real.log x ^ B →
          χ.LFunction s ≠ 0 ∧
            ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ Real.log x ^ (1 / 2 : ℝ) := by
  obtain ⟨cS, hcS, hsiegel⟩ := siegel (1 / (8 * A)) (by positivity)
  obtain ⟨c, C, hc, hc1, hC, hR3⟩ := logDeriv_LFunction_bound
  have hm0 : 0 < min 1 cS := lt_min one_pos hcS
  have hm1 : min 1 cS ≤ 1 := min_le_left _ _
  have hmS : min 1 cS ≤ cS := min_le_right _ _
  generalize min 1 cS = m at hm0 hm1 hmS
  have hAB : 0 < A + B + 2 := by linarith
  obtain ⟨x₁, hx₁, h1⟩ :=
    eventually_range_ineq ((A + B + 2) ^ 12 / (c * m)) (3 / 8) (by norm_num) 12
  obtain ⟨x₂, hx₂, h2⟩ :=
    eventually_range_ineq (C * (A + B + 2) ^ 12 / m) (3 / 8) (by norm_num) 12
  refine ⟨max x₁ x₂, le_trans hx₁ (le_max_left _ _), ?_⟩
  intro x hx q _ hq χ hχ s hs hs2 hst
  have hxx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hxx₂ : x₂ ≤ x := le_trans (le_max_right _ _) hx
  have hx16 : 16 ≤ x := le_trans hx₁ hxx₁
  have h1' := h1 x hxx₁
  have h2' := h2 x hxx₂
  have hℓle := ell_le_in_range (A := A) hB hx16 hq hst
  have hℓ1 : 1 < ell q s.im := one_lt_ell hχ s.im
  have hR : ∀ η : ℝ, 0 < η → η ≤ 1 → (χ ^ 2 = 1 → η ≤ ‖χ.LFunction 1‖) →
      1 - c * η / ell q s.im ^ 12 ≤ s.re → s.re ≤ 2 →
        χ.LFunction s ≠ 0 ∧
          ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ C * ell q s.im ^ 12 / η :=
    fun η h0 h1 hr => hR3 q χ hχ η h0 h1 hr s
  have hL2 : 2 ≤ Real.log x := by
    have h16 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx16
    have e : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast
      ring
    have := Real.log_two_gt_d9
    linarith
  generalize Real.log x = L at *
  generalize ell q s.im = ℓ at *
  have hL0 : 0 < L := by linarith
  have hLL : 0 < Real.log L := Real.log_pos (by linarith)
  have hℓ0 : 0 < ℓ := by linarith
  have hpow12 : ℓ ^ 12 ≤ ((A + B + 2) * Real.log L) ^ 12 := pow_le_pow_left₀ hℓ0.le hℓle 12
  rw [mul_pow] at hpow12
  have hP8 : 0 < L ^ (-(1 / 8 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hP8le : L ^ (-(1 / 8 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hP38 : 0 < L ^ (3 / 8 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hP18 : 0 < L ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hPm12 : 0 < L ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have e12 : L ^ (-(1 / 2 : ℝ)) * L ^ (3 / 8 : ℝ) = L ^ (-(1 / 8 : ℝ)) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have e12' : L ^ (3 / 8 : ℝ) * L ^ (1 / 8 : ℝ) = L ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have e8 : L ^ (-(1 / 8 : ℝ)) * L ^ (1 / 8 : ℝ) = 1 := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hη0 : 0 < m * L ^ (-(1 / 8 : ℝ)) := by positivity
  have hη1 : m * L ^ (-(1 / 8 : ℝ)) ≤ 1 := by
    calc m * L ^ (-(1 / 8 : ℝ)) ≤ 1 * 1 := mul_le_mul hm1 hP8le hP8.le zero_le_one
      _ = 1 := one_mul 1
  have hreal : χ ^ 2 = 1 → m * L ^ (-(1 / 8 : ℝ)) ≤ ‖χ.LFunction 1‖ := by
    intro hsq
    have hS := hsiegel q χ hχ hsq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have hε : 0 < 1 / (8 * A) := by positivity
    have hle : L ^ (-(1 / 8 : ℝ)) ≤ (q : ℝ) ^ (-(1 / (8 * A))) := by
      calc L ^ (-(1 / 8 : ℝ)) = (L ^ A) ^ (-(1 / (8 * A))) := by
            rw [← Real.rpow_mul hL0.le]
            congr 1
            field_simp
        _ ≤ (q : ℝ) ^ (-(1 / (8 * A))) := Real.rpow_le_rpow_of_nonpos hq0 hq (by linarith)
    calc m * L ^ (-(1 / 8 : ℝ)) ≤ cS * (q : ℝ) ^ (-(1 / (8 * A))) :=
          mul_le_mul hmS hle hP8.le hcS.le
      _ ≤ ‖χ.LFunction 1‖ := hS
  have hcm : 0 < c * m := by positivity
  have h1'' : (A + B + 2) ^ 12 * Real.log L ^ 12 ≤ c * m * L ^ (3 / 8 : ℝ) := by
    calc (A + B + 2) ^ 12 * Real.log L ^ 12
        = c * m * ((A + B + 2) ^ 12 / (c * m) * Real.log L ^ 12) := by field_simp
      _ ≤ c * m * L ^ (3 / 8 : ℝ) := by gcongr
  have h2'' : C * ((A + B + 2) ^ 12 * Real.log L ^ 12) ≤ m * L ^ (3 / 8 : ℝ) := by
    calc C * ((A + B + 2) ^ 12 * Real.log L ^ 12)
        = m * (C * (A + B + 2) ^ 12 / m * Real.log L ^ 12) := by field_simp
      _ ≤ m * L ^ (3 / 8 : ℝ) := by gcongr
  have hregion : 1 - c * (m * L ^ (-(1 / 8 : ℝ))) / ℓ ^ 12 ≤ s.re := by
    have hkey : L ^ (-(1 / 2 : ℝ)) ≤ c * (m * L ^ (-(1 / 8 : ℝ))) / ℓ ^ 12 := by
      rw [le_div_iff₀ (by positivity)]
      calc L ^ (-(1 / 2 : ℝ)) * ℓ ^ 12
          ≤ L ^ (-(1 / 2 : ℝ)) * ((A + B + 2) ^ 12 * Real.log L ^ 12) := by gcongr
        _ ≤ L ^ (-(1 / 2 : ℝ)) * (c * m * L ^ (3 / 8 : ℝ)) := by gcongr
        _ = c * m * (L ^ (-(1 / 2 : ℝ)) * L ^ (3 / 8 : ℝ)) := by ring
        _ = c * (m * L ^ (-(1 / 8 : ℝ))) := by rw [e12]; ring
    linarith
  obtain ⟨hne, hbd⟩ := hR (m * L ^ (-(1 / 8 : ℝ))) hη0 hη1 hreal hregion hs2
  refine ⟨hne, le_trans hbd ?_⟩
  rw [div_le_iff₀ hη0]
  calc C * ℓ ^ 12 ≤ C * ((A + B + 2) ^ 12 * Real.log L ^ 12) := by gcongr
    _ ≤ m * L ^ (3 / 8 : ℝ) := h2''
    _ = m * L ^ (3 / 8 : ℝ) * (L ^ (-(1 / 8 : ℝ)) * L ^ (1 / 8 : ℝ)) := by rw [e8, mul_one]
    _ = L ^ (3 / 8 : ℝ) * L ^ (1 / 8 : ℝ) * (m * L ^ (-(1 / 8 : ℝ))) := by ring
    _ = L ^ (1 / 2 : ℝ) * (m * L ^ (-(1 / 8 : ℝ))) := by rw [e12']

theorem eventually_contour_ineq (K : ℝ) (hK : 0 < K) : ∃ x₀ : ℝ, 16 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    Real.log x ^ (1 / 2 : ℝ) * x ^ (-(Real.log x ^ (-(1 / 2 : ℝ)))) ≤ Real.log x ^ (-K) := by

  have _ := hK

  have ht : Filter.Tendsto (fun u : ℝ => u ^ (2 * K + 1) * Real.exp (-1 * u)) Filter.atTop
      (nhds 0) := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * K + 1) 1 one_pos
  have hu : Filter.Tendsto (fun x : ℝ => Real.log x ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
  have hev := (ht.comp hu).eventually (eventually_le_nhds (zero_lt_one' ℝ))
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max x₁ 16, le_max_right _ _, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hx
  have hb := hx₁ x (le_trans (le_max_left _ _) hx)
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  simp only [Function.comp_apply] at hb

  have e1 : x ^ (-(Real.log x ^ (-(1 / 2 : ℝ)))) = Real.exp (-1 * Real.log x ^ (1 / 2 : ℝ)) := by
    rw [Real.rpow_def_of_pos hx0]
    congr 1
    have h : Real.log x * Real.log x ^ (-(1 / 2 : ℝ)) = Real.log x ^ (1 / 2 : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one (Real.log x)]
      rw [← Real.rpow_add hL]
      norm_num
    linarith
  generalize Real.log x = L at *
  have e2 : (L ^ (1 / 2 : ℝ)) ^ (2 * K + 1) = L ^ (K + 1 / 2) := by
    rw [← Real.rpow_mul hL.le]
    congr 1
    ring
  have e3 : L ^ (1 / 2 : ℝ) = L ^ (-K) * L ^ (K + 1 / 2) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  have hP : 0 ≤ L ^ (-K) := (Real.rpow_pos_of_pos hL _).le
  rw [e1]
  calc L ^ (1 / 2 : ℝ) * Real.exp (-1 * L ^ (1 / 2 : ℝ))
      = L ^ (-K) * ((L ^ (1 / 2 : ℝ)) ^ (2 * K + 1) * Real.exp (-1 * L ^ (1 / 2 : ℝ))) := by
        rw [e2]
        nth_rewrite 1 [e3]
        ring
    _ ≤ L ^ (-K) * 1 := mul_le_mul_of_nonneg_left hb hP
    _ = L ^ (-K) := mul_one _

theorem norm_psi1_le (A K : ℝ) (hA : 0 < A) (hK : 0 < K) : ∃ C x₀ : ℝ, 0 < C ∧ 16 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖psi1 χ x‖ ≤ C * x ^ 2 / Real.log x ^ K := by
  obtain ⟨x₁, hx₁, hreg⟩ := logDeriv_bound_in_range A (K + 1) hA (by linarith)
  obtain ⟨x₂, hx₂, hcont⟩ := eventually_contour_ineq K hK
  obtain ⟨C, hC, hK4⟩ := norm_psi1_le_of_logDeriv_bound
  refine ⟨3 * C, max (max x₁ x₂) (Real.exp 4), by positivity,
    le_trans hx₁ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx q _ hq χ hχ
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₂ : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 4 ≤ x := le_trans (le_max_right _ _) hx
  have hx16 : 16 ≤ x := le_trans hx₁ hxx₁
  have hx0 : 0 < x := by linarith
  have hL4 : 4 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 4) hxe
    rwa [Real.log_exp] at this
  have hreg' := hreg x hxx₁ q hq χ hχ
  have hcont' := hcont x hxx₂
  set L := Real.log x with hL
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hW0 : 0 < L ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hW : L ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
    calc L ^ (-(1 / 2 : ℝ)) ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hL4 (by norm_num)
      _ = 1 / 2 := by rw [Real.rpow_neg (by norm_num), h4]; norm_num
  have hT : 1 ≤ L ^ (K + 1) := Real.one_le_rpow hL1 (by linarith)
  have hM : 0 ≤ L ^ (1 / 2 : ℝ) := (Real.rpow_pos_of_pos hL0 _).le
  have h := hK4 q χ hχ x (L ^ (-(1 / 2 : ℝ))) (L ^ (K + 1)) (L ^ (1 / 2 : ℝ)) (by linarith) hW0
    hW hT hM hreg'
  have hLK : 0 < L ^ K := Real.rpow_pos_of_pos hL0 K
  have t1 : L / L ^ (K + 1) = L ^ (-K) := by
    rw [Real.rpow_add hL0, Real.rpow_one, Real.rpow_neg hL0.le]
    field_simp
  have t2 : L ^ (1 / 2 : ℝ) / (L ^ (K + 1)) ^ 2 ≤ L ^ (-K) := by
    rw [← Real.rpow_natCast (L ^ (K + 1)) 2, ← Real.rpow_mul hL0.le, ← Real.rpow_sub hL0]
    apply Real.rpow_le_rpow_of_exponent_le hL1
    push_cast
    linarith
  have hx2 : 0 ≤ C * x ^ 2 := by positivity
  calc ‖psi1 χ x‖ ≤ C * x ^ 2 * (L / L ^ (K + 1) + L ^ (1 / 2 : ℝ) / (L ^ (K + 1)) ^ 2
        + L ^ (1 / 2 : ℝ) * x ^ (-(L ^ (-(1 / 2 : ℝ))))) := h
    _ ≤ C * x ^ 2 * (L ^ (-K) + L ^ (-K) + L ^ (-K)) := by
        rw [t1]
        gcongr
    _ = 3 * C * x ^ 2 / L ^ K := by
        rw [Real.rpow_neg hL0.le]
        field_simp
        ring

end BHB.SW
end
end Src_BHB_SW_Range

section Src_BHB_SW_Main

open Complex
open ArithmeticFunction (vonMangoldt)

noncomputable section

namespace BHB.SW

theorem psi_mul_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    psi χ x * h = psi1 χ (x + h) - psi1 χ x
      - ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n) := by
  unfold psi psi1
  have hfl : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_le_floor (by linarith)
  have e1 : ∀ M : ℕ, Finset.Icc 1 M = Finset.Ioc 0 M := fun M => by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [e1, e1, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hfl]
  have h1 : ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n)
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n * ((x : ℂ) - n)
        + (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n) * h := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring
  rw [h1]
  ring

theorem norm_short_sum_le {q : ℕ} (χ : DirichletCharacter ℂ q) {x h : ℝ} (hx : 1 ≤ x)
    (hh : 0 ≤ h) :
    ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n)‖
      ≤ h * (h + 1) * Real.log (x + h) := by
  have hxh : 0 ≤ x + h := by linarith
  have hlog : 0 ≤ Real.log (x + h) := Real.log_nonneg (by linarith)
  have hterm : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊,
      ‖(vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n)‖ ≤ Real.log (x + h) * h := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn1 : x < n := Nat.lt_of_floor_lt hn.1
    have hn2 : (n : ℝ) ≤ x + h := le_trans (by exact_mod_cast hn.2) (Nat.floor_le hxh)
    have hnpos : (0 : ℝ) < n := by linarith
    have hΛ : ‖(vonMangoldt n : ℂ)‖ ≤ Real.log (x + h) := by
      rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hnpos hn2)
    have hχ : ‖χ n‖ ≤ 1 := χ.norm_le_one _
    have hd : ‖(((x + h : ℝ) : ℂ) - n)‖ ≤ h := by
      have : (((x + h : ℝ) : ℂ) - n) = ((x + h - n : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    calc ‖(vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n)‖
        = ‖(vonMangoldt n : ℂ)‖ * ‖χ n‖ * ‖(((x + h : ℝ) : ℂ) - n)‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ Real.log (x + h) * 1 * h := by gcongr
      _ = Real.log (x + h) * h := by ring
  have hcard : ((Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card : ℝ) ≤ h + 1 := by
    rw [Nat.card_Ioc]
    have hfl : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_le_floor (by linarith)
    rw [Nat.cast_sub hfl]
    have h1 : (⌊x + h⌋₊ : ℝ) ≤ x + h := Nat.floor_le hxh
    have h2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
    linarith
  calc ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n)‖
      ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊,
          ‖(vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, Real.log (x + h) * h := Finset.sum_le_sum hterm
    _ = (Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card * (Real.log (x + h) * h) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (h + 1) * (Real.log (x + h) * h) := by gcongr
    _ = h * (h + 1) * Real.log (x + h) := by ring

theorem norm_psi_le_of_psi1 {q : ℕ} (χ : DirichletCharacter ℂ q) {x h : ℝ} (hx : 1 ≤ x)
    (hh : 0 < h) :
    ‖psi χ x‖ ≤ (‖psi1 χ (x + h)‖ + ‖psi1 χ x‖) / h + (h + 1) * Real.log (x + h) := by
  have h1 := psi_mul_eq χ x hh.le
  have h2 := norm_short_sum_le χ hx hh.le
  set S : ℂ := ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊,
    (vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n) with hS
  have h3 : ‖psi χ x‖ * h = ‖psi χ x * h‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
  have h4 : ‖psi χ x‖ * h ≤ ‖psi1 χ (x + h)‖ + ‖psi1 χ x‖ + h * (h + 1) * Real.log (x + h) := by
    rw [h3, h1]
    calc ‖psi1 χ (x + h) - psi1 χ x - S‖ ≤ ‖psi1 χ (x + h) - psi1 χ x‖ + ‖S‖ := norm_sub_le _ _
      _ ≤ ‖psi1 χ (x + h)‖ + ‖psi1 χ x‖ + h * (h + 1) * Real.log (x + h) :=
        add_le_add (norm_sub_le _ _) h2
  rw [show (‖psi1 χ (x + h)‖ + ‖psi1 χ x‖) / h + (h + 1) * Real.log (x + h)
      = (‖psi1 χ (x + h)‖ + ‖psi1 χ x‖ + h * (h + 1) * Real.log (x + h)) / h by
    field_simp]
  rw [le_div_iff₀ hh]
  exact h4

theorem norm_psi_le_trivial {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 ≤ x) :
    ‖psi χ x‖ ≤ (Real.log 4 + 4) * x := by
  unfold psi
  calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖(vonMangoldt n : ℂ) * χ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n := by
        apply Finset.sum_le_sum
        intro n _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
    _ ≤ ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (Nat.zero_le 1))
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Chebyshev.psi x := (Chebyshev.psi_eq_sum_Icc x).symm
    _ ≤ (Real.log 4 + 4) * x := Chebyshev.psi_le_const_mul_self hx

theorem eventually_log_rpow_le (a : ℝ) : ∃ x₀ : ℝ, 16 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → 2 * Real.log x ^ a ≤ x := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := ⌈a⌉₊)).bound (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp h
  refine ⟨max x₁ 16, le_max_right _ _, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hx
  have hb := hx₁ x (le_trans (le_max_left _ _) hx)
  have hL1 : 1 ≤ Real.log x := by
    have h16 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx16
    have e : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast
      ring
    have := Real.log_two_gt_d9
    linarith
  have hle : Real.log x ^ a ≤ Real.log x ^ (⌈a⌉₊ : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil a)
  simp only [id, Real.norm_eq_abs] at hb
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)] at hb
  linarith

theorem siegelWalfisz_large (A : ℝ) (hA : 0 < A) : ∃ C x₀ : ℝ, 0 < C ∧ 16 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖psi χ x‖ ≤ C * x / Real.log x ^ A := by
  obtain ⟨C, x₁, hC, hx₁, hpsi1⟩ := norm_psi1_le A (2 * A + 1) hA (by linarith)
  obtain ⟨x₂, hx₂, hbig⟩ := eventually_log_rpow_le (A + 1)
  refine ⟨5 * C + 3, max x₁ x₂, by positivity, le_trans hx₁ (le_max_left _ _), ?_⟩
  intro x hx q _ hq χ hχ
  have hxx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hxx₂ : x₂ ≤ x := le_trans (le_max_right _ _) hx
  have hx16 : 16 ≤ x := le_trans hx₁ hxx₁
  have hx0 : 0 < x := by linarith
  have hbig' := hbig x hxx₂
  have e1 := hpsi1 x hxx₁ q hq χ hχ
  have hL1 : 1 ≤ Real.log x := by
    have h16 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx16
    have e : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast
      ring
    have := Real.log_two_gt_d9
    linarith
  set L := Real.log x with hL
  have hL0 : 0 < L := by linarith
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  have hLA1 : 0 < L ^ (A + 1) := Real.rpow_pos_of_pos hL0 _
  have hLA1' : 1 ≤ L ^ (A + 1) := Real.one_le_rpow hL1 (by linarith)
  have hsplit : L ^ (A + 1) = L ^ A * L := by rw [Real.rpow_add hL0, Real.rpow_one]
  have hsplit2 : L ^ (2 * A + 1) = L ^ A * (L ^ A * L) := by
    rw [show (2 * A + 1) = A + (A + 1) by ring, Real.rpow_add hL0, hsplit]
  set h : ℝ := x / L ^ (A + 1) with hh
  have hh0 : 0 < h := by positivity
  have hhx : h ≤ x := by
    rw [hh]
    exact div_le_self hx0.le hLA1'
  have hlogmono : L ≤ Real.log (x + h) := Real.log_le_log hx0 (by linarith)
  have hq' : (q : ℝ) ≤ Real.log (x + h) ^ A :=
    le_trans hq (Real.rpow_le_rpow hL0.le hlogmono hA.le)
  have e2 := hpsi1 (x + h) (by linarith) q hq' χ hχ
  have hK : 0 < L ^ (2 * A + 1) := Real.rpow_pos_of_pos hL0 _
  have hKmono : L ^ (2 * A + 1) ≤ Real.log (x + h) ^ (2 * A + 1) :=
    Real.rpow_le_rpow hL0.le hlogmono (by linarith)
  have e2' : ‖psi1 χ (x + h)‖ ≤ 4 * C * x ^ 2 / L ^ (2 * A + 1) := by
    calc ‖psi1 χ (x + h)‖ ≤ C * (x + h) ^ 2 / Real.log (x + h) ^ (2 * A + 1) := e2
      _ ≤ C * (2 * x) ^ 2 / L ^ (2 * A + 1) := by
          gcongr
          linarith
      _ = 4 * C * x ^ 2 / L ^ (2 * A + 1) := by ring
  have e3 := norm_psi_le_of_psi1 χ (by linarith : (1 : ℝ) ≤ x) hh0
  have hlog2x : Real.log (x + h) ≤ 2 * L := by
    calc Real.log (x + h) ≤ Real.log (x * x) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * L := by
          rw [Real.log_mul hx0.ne' hx0.ne']
          ring
  have key1 : (‖psi1 χ (x + h)‖ + ‖psi1 χ x‖) / h ≤ 5 * C * x / L ^ A := by
    calc (‖psi1 χ (x + h)‖ + ‖psi1 χ x‖) / h
        ≤ (4 * C * x ^ 2 / L ^ (2 * A + 1) + C * x ^ 2 / L ^ (2 * A + 1)) / h := by
          gcongr
      _ = 5 * C * x / L ^ A := by
          rw [hh, hsplit2, hsplit]
          field_simp
          ring
  have key2 : (h + 1) * Real.log (x + h) ≤ 3 * x / L ^ A := by
    have hhL : h * L = x / L ^ A := by
      rw [hh, hsplit]
      field_simp
    have h2L : 2 * L ≤ x / L ^ A := by
      rw [le_div_iff₀ hLA]
      calc 2 * L * L ^ A = 2 * L ^ (A + 1) := by rw [hsplit]; ring
        _ ≤ x := hbig'
    calc (h + 1) * Real.log (x + h) ≤ (h + 1) * (2 * L) := by gcongr
      _ = 2 * (h * L) + 2 * L := by ring
      _ = 2 * (x / L ^ A) + 2 * L := by rw [hhL]
      _ ≤ 2 * (x / L ^ A) + x / L ^ A := by linarith
      _ = 3 * x / L ^ A := by ring
  calc ‖psi χ x‖ ≤ (‖psi1 χ (x + h)‖ + ‖psi1 χ x‖) / h + (h + 1) * Real.log (x + h) := e3
    _ ≤ 5 * C * x / L ^ A + 3 * x / L ^ A := add_le_add key1 key2
    _ = (5 * C + 3) * x / L ^ A := by ring

end BHB.SW

theorem BHB.siegelWalfisz (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n‖ ≤ C * x / Real.log x ^ A := by
  obtain ⟨C₁, x₀, hC₁, hx₀, hlarge⟩ := BHB.SW.siegelWalfisz_large A hA
  have hlogx₀ : 0 < Real.log x₀ := Real.log_pos (by linarith)
  have hC₂ : 0 < (Real.log 4 + 4) * Real.log x₀ ^ A := by
    have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have := Real.rpow_pos_of_pos hlogx₀ A
    positivity
  refine ⟨max C₁ ((Real.log 4 + 4) * Real.log x₀ ^ A), lt_max_of_lt_left hC₁, ?_⟩
  intro x hx q hq hqx χ hχ
  have : NeZero q := ⟨hq.ne'⟩
  change ‖BHB.SW.psi χ x‖ ≤ _
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hpow : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hlogx A
  rcases le_or_gt x₀ x with h | h
  · calc ‖BHB.SW.psi χ x‖ ≤ C₁ * x / Real.log x ^ A := hlarge x h q hqx χ hχ
      _ ≤ max C₁ ((Real.log 4 + 4) * Real.log x₀ ^ A) * x / Real.log x ^ A := by
        gcongr
        exact le_max_left _ _
  · have h1 := BHB.SW.norm_psi_le_trivial χ hx0.le
    have h2 : Real.log x ^ A ≤ Real.log x₀ ^ A :=
      Real.rpow_le_rpow hlogx.le (Real.log_le_log hx0 h.le) hA.le
    have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    calc ‖BHB.SW.psi χ x‖ ≤ (Real.log 4 + 4) * x := h1
      _ = (Real.log 4 + 4) * x * Real.log x ^ A / Real.log x ^ A := by
        field_simp
      _ ≤ (Real.log 4 + 4) * x * Real.log x₀ ^ A / Real.log x ^ A := by
        gcongr
      _ = (Real.log 4 + 4) * Real.log x₀ ^ A * x / Real.log x ^ A := by ring
      _ ≤ max C₁ ((Real.log 4 + 4) * Real.log x₀ ^ A) * x / Real.log x ^ A := by
        gcongr
        exact le_max_right _ _
end
end Src_BHB_SW_Main

section Src_BHB_Arith_Basic

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace BHB.Arith

def eps (θ : ℝ) : ℝ := (1 - 2 * θ) / 40

def A0 (θ T : ℝ) : ℝ := T ^ (1 - 3 * eps θ)

def zcut (θ T : ℝ) : ℝ := T ^ (1 - θ - 8 * eps θ)

def c0 (θ T : ℝ) : ℝ := T ^ (θ + 5 * eps θ)

def X0 (θ T : ℝ) : ℝ := T ^ (1 + θ + 2 * eps θ)

def Wsc (θ T : ℝ) : ℝ := T ^ ((1 - θ) / 2 - eps θ)

def X1 (θ T : ℝ) : ℝ := T ^ (1 - 2 * eps θ)

def delta (n : ℕ) : ℝ := if n = 1 then 1 else 0

def lg (i n : ℕ) : ℝ := if n = 0 then 0 else Real.log n ^ i

def vm (i n : ℕ) : ℝ := Λ n * Real.log n ^ i

def cut (X : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ := if (n : ℝ) ≤ X then a n else 0

def cutgt (X : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ := if X < (n : ℝ) then a n else 0

def dconv (a b : ℕ → ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisorsAntidiagonal, a d.1 * b d.2

def convL : List (ℕ → ℝ) → ℕ → ℝ
  | [] => delta
  | f :: l => dconv f (convL l)

def rd (a : ℕ → ℝ) (g r : ℕ) (m : ℕ) : ℝ := if Nat.Coprime m r then a (g * m) else 0

def sml (i g D : ℕ) (x : ℕ) : ℝ :=
  if x ≠ 0 ∧ Nat.Coprime x D then Real.log ((g : ℝ) * x) ^ i else 0

def smoothConv (is : List ℕ) : ℕ → ℝ := convL (is.map lg)

def seqA (F : ℕ → ℝ) (is : List ℕ) (i : ℕ) : ℕ → ℝ := dconv (dconv F (smoothConv is)) (vm i)

def bT (θ T : ℝ) (k : ℕ) : ℝ := if k ∈ Krange θ T then bcoef θ T k else 0

def bTlog (θ T : ℝ) (k : ℕ) : ℝ := bT θ T k * Real.log k

def dtau : ℕ → ℕ → ℝ
  | 0, n => if n = 1 then 1 else 0
  | s + 1, n => ∑ d ∈ n.divisors, dtau s d

def DB (s : ℕ) (B : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, |a n| ≤ B * (1 + Real.log n) ^ s * dtau s n

def SuppLe (X : ℝ) (a : ℕ → ℝ) : Prop := ∀ n : ℕ, X < (n : ℝ) → a n = 0

def SuppGt (X : ℝ) (a : ℕ → ℝ) : Prop := ∀ n : ℕ, (n : ℝ) ≤ X → a n = 0

def IsRough (θ T B : ℝ) (f : ℕ → ℝ) : Prop := DB 2 B f ∧ SuppLe (zcut θ T) f

def IsSmooth (B : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ i g D : ℕ, i ≤ 2 ∧ 1 ≤ g ∧ 1 ≤ D ∧ f = sml i g D ∧ (1 + Real.log g) ^ 2 * dtau 2 D ≤ B

def wt (g r : ℕ) : ℝ := dtau 2 g ^ 16 * dtau 2 r ^ 8

structure Adm (H : ℝ → ℝ) : Prop where
  zero : H 0 = 0
  decay : ∀ K : ℕ, ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |H x| ≤ C / (1 + x) ^ K
  deriv : ∃ H' : ℝ → ℝ, (∀ x, HasDerivAt H (H' x) x) ∧ Continuous H' ∧
    ∀ K : ℕ, ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |H' x| ≤ C / (1 + x) ^ K
  mellin0 : ∃ G : ℝ → ℂ, Integrable G ∧ ∀ x : ℝ, 0 < x →
    (H x : ℂ) = ∫ t : ℝ, G t * Complex.exp (I * t * Real.log x)
  mellin2 : ∃ G : ℝ → ℂ, Integrable G ∧ ∀ x : ℝ, 0 < x →
    ((x ^ 2 * H x : ℝ) : ℂ) = ∫ t : ℝ, G t * Complex.exp (I * t * Real.log x)

def hside (h : ℝ → ℝ) (s : ℤ) (x : ℝ) : ℝ := h ((s : ℝ) * x)

def TW0 (H : ℝ → ℝ) (b : ℕ → ℝ) (c : ℝ) {q : ℕ} (ψ : DirichletCharacter ℂ q) : ℂ :=
  ∑' m : ℕ, (b m : ℂ) * ψ (m : ZMod q) * (H (c * m) : ℂ)

open scoped Classical in

def P0 (H : ℝ → ℝ) (b : ℕ → ℝ) (r : ℕ) (T : ℝ) (Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Ioc Q (2 * Q), ((q : ℝ) / (Nat.totient q : ℝ)) *
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
      ‖TW0 H b (2 * π / (q * r * T)) ψ‖

def LCB (θ : ℝ) (H : ℝ → ℝ) (T : ℝ) (g₀ : ℕ) (b : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ r Q : ℕ, 1 ≤ r → 1 ≤ Q → ((g₀ * r * Q : ℕ) : ℝ) ≤ T ^ θ →
    P0 H b r T Q ≤ K * (r * T * (Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ)))

def SCB (θ : ℝ) (H : ℝ → ℝ) (T A : ℝ) (g₀ : ℕ) (b : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ (r q : ℕ) (ψ : DirichletCharacter ℂ q), 1 ≤ r → 2 ≤ q → (q : ℝ) ≤ Real.log T ^ A →
    ((g₀ * r * q : ℕ) : ℝ) ≤ T ^ θ → ψ.IsPrimitive →
    ‖TW0 H b (2 * π / (q * r * T)) ψ‖ ≤ K * (q * r * T)

def LCU (θ : ℝ) (H : ℝ → ℝ) (T : ℝ) (a : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ g r Q : ℕ, 1 ≤ g → 1 ≤ r → 1 ≤ Q → ((g * r * Q : ℕ) : ℝ) ≤ T ^ θ →
    P0 H (rd a g r) r T Q
      ≤ K * wt g r * (r * T * (Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ)))

def SCU (θ : ℝ) (H : ℝ → ℝ) (T A : ℝ) (a : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ (g r q : ℕ) (ψ : DirichletCharacter ℂ q), 1 ≤ g → 1 ≤ r → 2 ≤ q →
    (q : ℝ) ≤ Real.log T ^ A → ((g * r * q : ℕ) : ℝ) ≤ T ^ θ → ψ.IsPrimitive →
    ‖TW0 H (rd a g r) (2 * π / (q * r * T)) ψ‖ ≤ K * wt g r * (q * r * T)

def cdev (k : ℕ) (s : ℤ) (u : ℕ) : ℂ := e ((s : ℝ) * u / k) - ((rmean k u : ℝ) : ℂ)

def Dev (h : ℝ → ℝ) (T : ℝ) (a : ℕ → ℝ) (k : ℕ) (s : ℤ) : ℂ :=
  ∑' u : ℕ, (a u : ℂ) * (cdev k s u * (h ((s : ℝ) * (2 * π * ((u : ℝ) / k) / T)) : ℂ))

def DevSum (h : ℝ → ℝ) (θ T : ℝ) (a : ℕ → ℝ) (s : ℤ) : ℝ :=
  ∑ k ∈ Krange θ T, (1 / (k : ℝ)) * ‖Dev h T a k s‖

end BHB.Arith
end
end Src_BHB_Arith_Basic

section Src_BHB_Arith_Divisor

open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace BHB.Arith

theorem dtau_zero_right (s : ℕ) : dtau s 0 = 0 := by
  cases s with
  | zero => simp [dtau]
  | succ s => simp [dtau]

theorem dtau_nonneg (s n : ℕ) : 0 ≤ dtau s n := by
  induction s generalizing n with
  | zero => unfold dtau; split_ifs <;> norm_num
  | succ s ih => unfold dtau; exact Finset.sum_nonneg fun d _ => ih d

theorem dtau_one_right (s : ℕ) : dtau s 1 = 1 := by
  induction s with
  | zero => simp [dtau]
  | succ s ih => simp [dtau, ih]

theorem dtau_succ (s n : ℕ) : dtau (s + 1) n = ∑ d ∈ n.divisors, dtau s d := by
  rw [dtau]

theorem dtau_zero_left (n : ℕ) : dtau 0 n = if n = 1 then 1 else 0 := by
  rw [dtau]

theorem dtau_eq_zeta_pow (s n : ℕ) :
    dtau s n
      = (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) ^ s) n := by
  induction s generalizing n with
  | zero => rw [dtau_zero_left, pow_zero, ArithmeticFunction.one_apply]
  | succ s ih =>
    rw [dtau_succ, pow_succ, ArithmeticFunction.coe_mul_zeta_apply]
    exact Finset.sum_congr rfl fun d _ => ih d

theorem dtau_one {n : ℕ} (hn : n ≠ 0) : dtau 1 n = 1 := by
  rw [dtau_succ]
  simp only [dtau_zero_left]
  rw [Finset.sum_ite_eq' n.divisors 1 (fun _ => (1 : ℝ))]
  simp [hn]

theorem dtau_two (n : ℕ) : dtau 2 n = n.divisors.card := by
  rw [dtau_succ,
    Finset.sum_congr rfl fun d hd => dtau_one (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]
  simp

theorem dtau_le_succ (s n : ℕ) : dtau s n ≤ dtau (s + 1) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [dtau_zero_right, dtau_zero_right]
  · rw [dtau_succ]
    exact Finset.single_le_sum (f := fun d => dtau s d) (fun d _ => dtau_nonneg s d)
      (Nat.mem_divisors_self n hn.ne')

theorem dtau_mono {s t : ℕ} (h : s ≤ t) (n : ℕ) : dtau s n ≤ dtau t n := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact ih.trans (dtau_le_succ t n)

theorem one_le_dtau {s : ℕ} (hs : 1 ≤ s) {n : ℕ} (hn : n ≠ 0) : 1 ≤ dtau s n := by
  rw [← dtau_one hn]
  exact dtau_mono hs n

theorem dtau_add (s t n : ℕ) :
    dtau (s + t) n = ∑ d ∈ n.divisorsAntidiagonal, dtau s d.1 * dtau t d.2 := by
  rw [dtau_eq_zeta_pow, pow_add, ArithmeticFunction.mul_apply]
  exact Finset.sum_congr rfl fun d _ => by rw [dtau_eq_zeta_pow, dtau_eq_zeta_pow]

theorem dtau_mul_le (s a b : ℕ) : dtau s (a * b) ≤ dtau s a * dtau s b := by
  induction s generalizing a b with
  | zero =>
    simp only [dtau_zero_left]
    by_cases ha : a = 1
    · subst ha; simp
    · have : a * b ≠ 1 := fun h => ha (Nat.eq_one_of_mul_eq_one_right h)
      simp [ha, this]
  | succ s ih =>
    rw [dtau_succ, dtau_succ, dtau_succ, Nat.divisors_mul, Finset.mul_def, Finset.sum_mul_sum,
      ← Finset.sum_product']
    refine (Finset.sum_image_le_of_nonneg fun u _ => dtau_nonneg s u).trans ?_
    exact Finset.sum_le_sum fun p _ => ih p.1 p.2

theorem dtau_dvd_le {s : ℕ} (hs : 1 ≤ s) {d n : ℕ} (h : d ∣ n) (hn : n ≠ 0) :
    dtau s d ≤ dtau s n := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [dtau_succ, dtau_succ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Nat.divisors_subset_of_dvd hn h)
    fun i _ _ => dtau_nonneg s i

theorem dtau_mul_dtau_le (s t n : ℕ) : dtau s n * dtau t n ≤ dtau (s * t) n := by
  induction t generalizing n with
  | zero =>
    rw [Nat.mul_zero, dtau_zero_left]
    split_ifs with h
    · subst h; rw [dtau_one_right, mul_one]
    · rw [mul_zero]
  | succ t ih =>
    rw [Nat.mul_succ, dtau_add (s * t) s, dtau_succ t n,
      ← Nat.sum_divisorsAntidiagonal (fun i _ => dtau t i),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpn, -⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    calc dtau s n * dtau t p.1 ≤ (dtau s p.1 * dtau s p.2) * dtau t p.1 := by
          rw [← hpn]
          exact mul_le_mul_of_nonneg_right (dtau_mul_le s p.1 p.2) (dtau_nonneg t p.1)
      _ = (dtau s p.1 * dtau t p.1) * dtau s p.2 := by ring
      _ ≤ dtau (s * t) p.1 * dtau s p.2 :=
          mul_le_mul_of_nonneg_right (ih p.1) (dtau_nonneg s p.2)

theorem dtau_succ_le_pow (s n : ℕ) : dtau (s + 1) n ≤ dtau 2 n ^ s := by
  induction s generalizing n with
  | zero =>
    rw [pow_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [dtau_zero_right]; exact zero_le_one
    · rw [dtau_one hn.ne']
  | succ s ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [dtau_zero_right]; exact pow_nonneg (dtau_nonneg 2 0) _
    · rw [dtau_succ]
      calc ∑ d ∈ n.divisors, dtau (s + 1) d ≤ ∑ _d ∈ n.divisors, dtau 2 n ^ s := by
            refine Finset.sum_le_sum fun d hd => (ih d).trans ?_
            exact pow_le_pow_left₀ (dtau_nonneg 2 d)
              (dtau_dvd_le (by norm_num) (Nat.dvd_of_mem_divisors hd) hn.ne') s
        _ = dtau 2 n ^ (s + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← dtau_two, pow_succ, mul_comm]

theorem dtau_pow_le (s e : ℕ) {n : ℕ} (hn : n ≠ 0) : dtau s n ^ e ≤ dtau (s ^ e) n := by
  induction e with
  | zero => rw [pow_zero, pow_zero, dtau_one hn]
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (mul_le_mul_of_nonneg_right ih (dtau_nonneg s n)).trans (dtau_mul_dtau_le (s ^ e) s n)

theorem sum_Icc_sum_antidiag_le (N : ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ d e, 0 ≤ F d e) :
    ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal, F p.1 p.2
      ≤ ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N, F d e := by
  have h : ∀ (n : ℕ) (p : ℕ × ℕ), n ∈ Finset.Icc 1 N ∧ p ∈ n.divisorsAntidiagonal ↔
      n ∈ ({p.1 * p.2} : Finset ℕ) ∧
        p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p => p.1 * p.2 ≤ N := by
    intro n p
    simp only [Finset.mem_Icc, Nat.mem_divisorsAntidiagonal, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨-, h2⟩, h3, h4⟩
      subst h3
      have hp1 : 0 < p.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul h4)
      have hp2 : 0 < p.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul h4)
      exact ⟨rfl, ⟨⟨hp1, (Nat.le_mul_of_pos_right _ hp2).trans h2⟩,
        ⟨hp2, (Nat.le_mul_of_pos_left _ hp1).trans h2⟩⟩, h2⟩
    · rintro ⟨rfl, ⟨⟨h1, -⟩, ⟨h2, -⟩⟩, h3⟩
      exact ⟨⟨Nat.mul_pos h1 h2, h3⟩, rfl, (Nat.mul_pos h1 h2).ne'⟩
  rw [Finset.sum_comm' h]
  simp only [Finset.sum_singleton]
  rw [← Finset.sum_product']
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => hF p.1 p.2

theorem sum_Icc_one_div_le_one_add_log (N : ℕ) :
    ∑ e ∈ Finset.Icc 1 N, (1 : ℝ) / e ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa only [one_div] using h

theorem one_add_log_natCast_nonneg (n : ℕ) : 0 ≤ 1 + Real.log n := by
  have := Real.log_natCast_nonneg n
  linarith

theorem one_le_one_add_log_natCast (n : ℕ) : 1 ≤ 1 + Real.log n := by
  have := Real.log_natCast_nonneg n
  linarith

theorem sum_dtau_div_le (s N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, dtau s n / n ≤ (1 + Real.log N) ^ s := by
  induction s with
  | zero =>
    rw [pow_zero]
    calc ∑ n ∈ Finset.Icc 1 N, dtau 0 n / n
        ≤ ∑ n ∈ Finset.Icc 1 N, if n = 1 then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [dtau_zero_left]
          split_ifs with h
          · subst h; simp
          · simp
      _ ≤ 1 := by
          rw [Finset.sum_ite_eq' (Finset.Icc 1 N) 1 (fun _ => (1 : ℝ))]
          split_ifs <;> norm_num
  | succ s ih =>
    calc ∑ n ∈ Finset.Icc 1 N, dtau (s + 1) n / n
        = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal,
            (dtau s p.1 / p.1) * (1 / p.2) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [dtau_succ, ← Nat.sum_divisorsAntidiagonal (fun i _ => dtau s i), Finset.sum_div]
          refine Finset.sum_congr rfl fun p hp => ?_
          obtain ⟨hpn, -⟩ := Nat.mem_divisorsAntidiagonal.mp hp
          rw [← hpn, Nat.cast_mul, div_mul_div_comm, mul_one]
      _ ≤ ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N, (dtau s d / d) * (1 / e) :=
          sum_Icc_sum_antidiag_le N (fun d e => (dtau s d / d) * (1 / e)) fun d e =>
            mul_nonneg (div_nonneg (dtau_nonneg s d) (Nat.cast_nonneg d))
              (div_nonneg zero_le_one (Nat.cast_nonneg e))
      _ = (∑ d ∈ Finset.Icc 1 N, dtau s d / d) * ∑ e ∈ Finset.Icc 1 N, (1 : ℝ) / e := by
          rw [Finset.sum_mul_sum]
      _ ≤ (1 + Real.log N) ^ s * (1 + Real.log N) :=
          mul_le_mul ih (sum_Icc_one_div_le_one_add_log N)
            (Finset.sum_nonneg fun e _ => div_nonneg zero_le_one (Nat.cast_nonneg e))
            (pow_nonneg (one_add_log_natCast_nonneg N) s)
      _ = (1 + Real.log N) ^ (s + 1) := (pow_succ _ _).symm

theorem sum_dtau_le (s N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, dtau s n ≤ N * (1 + Real.log N) ^ s := by
  calc ∑ n ∈ Finset.Icc 1 N, dtau s n ≤ ∑ n ∈ Finset.Icc 1 N, N * (dtau s n / n) := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
        have hnN : (n : ℝ) ≤ N := by exact_mod_cast h2
        rw [← mul_div_assoc, le_div_iff₀ hn0, mul_comm]
        exact mul_le_mul_of_nonneg_right hnN (dtau_nonneg s n)
    _ = N * ∑ n ∈ Finset.Icc 1 N, dtau s n / n := by rw [Finset.mul_sum]
    _ ≤ N * (1 + Real.log N) ^ s :=
        mul_le_mul_of_nonneg_left (sum_dtau_div_le s N) (Nat.cast_nonneg N)

theorem sum_dtau_pow_div_le (s e N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, dtau s n ^ e / n ≤ (1 + Real.log N) ^ (s ^ e) := by
  refine le_trans (Finset.sum_le_sum fun n hn => ?_) (sum_dtau_div_le (s ^ e) N)
  have h1 := (Finset.mem_Icc.mp hn).1
  exact div_le_div_of_nonneg_right (dtau_pow_le s e (by omega)) (Nat.cast_nonneg n)

theorem div_totient_le {r : ℕ} (hr : 1 ≤ r) : (r : ℝ) / (Nat.totient r : ℝ) ≤ dtau 2 r := by
  have hφ : 0 < Nat.totient r := Nat.totient_pos.mpr hr
  have h : r ≤ r.divisors.card * Nat.totient r := by
    calc r = ∑ d ∈ r.divisors, Nat.totient d := (Nat.sum_totient r).symm
      _ ≤ ∑ _d ∈ r.divisors, Nat.totient r :=
          Finset.sum_le_sum fun d hd =>
            Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = r.divisors.card * Nat.totient r := by rw [Finset.sum_const, smul_eq_mul]
  rw [dtau_two, div_le_iff₀ (by exact_mod_cast hφ)]
  exact_mod_cast h

theorem DB.zero {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) : a 0 = 0 := by
  have h0 := h 0
  rw [dtau_zero_right, mul_zero] at h0
  exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))

theorem DB.nonneg {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) : 0 ≤ B := by
  have h1 := h 1
  rw [dtau_one_right, Nat.cast_one, Real.log_one, add_zero, one_pow, mul_one, mul_one] at h1
  exact (abs_nonneg _).trans h1

theorem DB.abs_le_of_le {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) {n N : ℕ}
    (hnN : n ≤ N) : |a n| ≤ B * (1 + Real.log N) ^ s * dtau s n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [h.zero, abs_zero, dtau_zero_right, mul_zero]
  · refine (h n).trans ?_
    have hl : 1 + Real.log n ≤ 1 + Real.log N := by
      have := Real.log_le_log (by exact_mod_cast hn : (0 : ℝ) < n)
        (by exact_mod_cast hnN : (n : ℝ) ≤ N)
      linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (one_add_log_natCast_nonneg n) hl s) hB)
      (dtau_nonneg s n)

theorem DB.mono {s t : ℕ} {B B' : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hst : s ≤ t) (hB : B ≤ B')
    (hB0 : 0 ≤ B) : DB t B' a := by
  intro n
  have h0 := one_add_log_natCast_nonneg n
  have h1 := one_le_one_add_log_natCast n
  calc |a n| ≤ B * (1 + Real.log n) ^ s * dtau s n := h n
    _ ≤ B' * (1 + Real.log n) ^ t * dtau t n :=
        mul_le_mul (mul_le_mul hB (pow_le_pow_right₀ h1 hst) (pow_nonneg h0 s) (hB0.trans hB))
          (dtau_mono hst n) (dtau_nonneg s n) (mul_nonneg (hB0.trans hB) (pow_nonneg h0 t))

theorem DB.add {s : ℕ} {B B' : ℝ} {a b : ℕ → ℝ} (ha : DB s B a) (hb : DB s B' b) :
    DB s (B + B') (fun n => a n + b n) := by
  intro n
  have := abs_add_le (a n) (b n)
  have h1 := ha n
  have h2 := hb n
  have e : (B + B') * (1 + Real.log n) ^ s * dtau s n
      = B * (1 + Real.log n) ^ s * dtau s n + B' * (1 + Real.log n) ^ s * dtau s n := by ring
  rw [e]
  linarith

theorem DB.smul {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s B a) (c : ℝ) :
    DB s (|c| * B) (fun n => c * a n) := by
  intro n
  rw [abs_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using ha n) (abs_nonneg c)

theorem DB.cut {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) (X : ℝ) :
    DB s B (cut X a) := by
  intro n
  unfold BHB.Arith.cut
  split_ifs
  · exact h n
  · rw [abs_zero]
    have h1 := dtau_nonneg s n
    have h2 : 0 ≤ 1 + Real.log n := by
      have := Real.log_natCast_nonneg n
      linarith
    exact mul_nonneg (mul_nonneg hB (pow_nonneg h2 s)) h1

theorem DB.cutgt {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) (X : ℝ) :
    DB s B (cutgt X a) := by
  intro n
  unfold BHB.Arith.cutgt
  split_ifs
  · exact h n
  · rw [abs_zero]
    have h1 := dtau_nonneg s n
    have h2 : 0 ≤ 1 + Real.log n := by
      have := Real.log_natCast_nonneg n
      linarith
    exact mul_nonneg (mul_nonneg hB (pow_nonneg h2 s)) h1

theorem DB.dconv {s t : ℕ} {B B' : ℝ} {a b : ℕ → ℝ} (ha : DB s B a) (hb : DB t B' b)
    (hB : 0 ≤ B) (hB' : 0 ≤ B') : DB (s + t) (B * B') (dconv a b) := by
  intro n
  unfold BHB.Arith.dconv
  have hL := one_add_log_natCast_nonneg n
  calc |∑ p ∈ n.divisorsAntidiagonal, a p.1 * b p.2|
      ≤ ∑ p ∈ n.divisorsAntidiagonal, |a p.1 * b p.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal,
          (B * B' * (1 + Real.log n) ^ (s + t)) * (dtau s p.1 * dtau t p.2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hpn, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
        have hp1 : 0 < p.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hpn ▸ hn0))
        have hp2 : 0 < p.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hpn ▸ hn0))
        have h1 : p.1 ≤ n := hpn ▸ Nat.le_mul_of_pos_right _ hp2
        have h2 : p.2 ≤ n := hpn ▸ Nat.le_mul_of_pos_left _ hp1
        rw [abs_mul]
        calc |a p.1| * |b p.2|
            ≤ (B * (1 + Real.log n) ^ s * dtau s p.1)
                * (B' * (1 + Real.log n) ^ t * dtau t p.2) :=
              mul_le_mul (ha.abs_le_of_le hB h1) (hb.abs_le_of_le hB' h2) (abs_nonneg _)
                (mul_nonneg (mul_nonneg hB (pow_nonneg hL s)) (dtau_nonneg s p.1))
          _ = (B * B' * (1 + Real.log n) ^ (s + t)) * (dtau s p.1 * dtau t p.2) := by
              rw [pow_add]; ring
    _ = B * B' * (1 + Real.log n) ^ (s + t) * dtau (s + t) n := by
        rw [← Finset.mul_sum, dtau_add]

theorem DB.rd {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) {g : ℕ} (hg : 1 ≤ g)
    (r : ℕ) : DB s (B * ((1 + Real.log g) ^ s * dtau s g)) (rd a g r) := by
  intro m
  unfold BHB.Arith.rd
  have hg0 := Real.log_natCast_nonneg g
  have hm0 := Real.log_natCast_nonneg m
  have hRHS : 0 ≤ B * ((1 + Real.log g) ^ s * dtau s g) * (1 + Real.log m) ^ s * dtau s m :=
    mul_nonneg (mul_nonneg (mul_nonneg hB (mul_nonneg (pow_nonneg (one_add_log_natCast_nonneg g) s)
      (dtau_nonneg s g))) (pow_nonneg (one_add_log_natCast_nonneg m) s)) (dtau_nonneg s m)
  split_ifs with hc
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.mul_zero, h.zero, abs_zero]; exact hRHS
    · have hlog : Real.log ((g * m : ℕ) : ℝ) = Real.log g + Real.log m := by
        rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : g ≠ 0))
          (by exact_mod_cast hm.ne')]
      have h1 : 1 + Real.log ((g * m : ℕ) : ℝ) ≤ (1 + Real.log g) * (1 + Real.log m) := by
        rw [hlog]; nlinarith [mul_nonneg hg0 hm0]
      calc |a (g * m)| ≤ B * (1 + Real.log ((g * m : ℕ) : ℝ)) ^ s * dtau s (g * m) := h _
        _ ≤ B * ((1 + Real.log g) * (1 + Real.log m)) ^ s * (dtau s g * dtau s m) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (one_add_log_natCast_nonneg _) h1 s) hB)
              (dtau_mul_le s g m) (dtau_nonneg _ _)
              (mul_nonneg hB (pow_nonneg (mul_nonneg (one_add_log_natCast_nonneg g)
                (one_add_log_natCast_nonneg m)) s))
        _ = B * ((1 + Real.log g) ^ s * dtau s g) * (1 + Real.log m) ^ s * dtau s m := by
            rw [mul_pow]; ring
  · rw [abs_zero]; exact hRHS

theorem DB_lg {i : ℕ} (hi : i ≤ 2) : DB 2 1 (lg i) := by
  intro n
  unfold lg
  split_ifs with h
  · subst h; simp [dtau_zero_right]
  · have h0 := Real.log_natCast_nonneg n
    have h1 : 1 ≤ dtau 2 n := one_le_dtau (by norm_num) h
    rw [abs_of_nonneg (pow_nonneg h0 i), one_mul]
    calc Real.log n ^ i ≤ (1 + Real.log n) ^ i := pow_le_pow_left₀ h0 (by linarith) i
      _ ≤ (1 + Real.log n) ^ 2 := pow_le_pow_right₀ (by linarith) hi
      _ ≤ (1 + Real.log n) ^ 2 * dtau 2 n :=
          le_mul_of_one_le_right (pow_nonneg (by linarith) 2) h1

theorem DB_vm {i : ℕ} (hi : i ≤ 1) : DB 2 1 (vm i) := by
  intro n
  unfold vm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dtau_zero_right]
  · have h0 := Real.log_natCast_nonneg n
    have hΛ0 : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    have hΛ : Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    have h1 : 1 ≤ dtau 2 n := one_le_dtau (by norm_num) hn.ne'
    rw [abs_of_nonneg (mul_nonneg hΛ0 (pow_nonneg h0 i)), one_mul]
    calc Λ n * Real.log n ^ i ≤ (1 + Real.log n) * (1 + Real.log n) ^ i :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ h0 (by linarith) i) (pow_nonneg h0 i)
            (by linarith)
      _ = (1 + Real.log n) ^ (i + 1) := (pow_succ' _ _).symm
      _ ≤ (1 + Real.log n) ^ 2 := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ (1 + Real.log n) ^ 2 * dtau 2 n :=
          le_mul_of_one_le_right (pow_nonneg (by linarith) 2) h1

theorem DB_sml {i g : ℕ} (hi : i ≤ 2) (hg : 1 ≤ g) (D : ℕ) :
    DB 2 ((1 + Real.log g) ^ 2) (sml i g D) := by
  intro x
  unfold sml
  have hg0 := Real.log_natCast_nonneg g
  have hx0 := Real.log_natCast_nonneg x
  split_ifs with h
  · obtain ⟨hx, -⟩ := h
    have hlog : Real.log ((g : ℝ) * x) = Real.log g + Real.log x :=
      Real.log_mul (by exact_mod_cast (by omega : g ≠ 0)) (by exact_mod_cast hx)
    have hb0 : 0 ≤ Real.log ((g : ℝ) * x) := by rw [hlog]; linarith
    have hb1 : Real.log ((g : ℝ) * x) ≤ (1 + Real.log g) * (1 + Real.log x) := by
      rw [hlog]; nlinarith [mul_nonneg hg0 hx0]
    have hone : 1 ≤ (1 + Real.log g) * (1 + Real.log x) := by nlinarith [mul_nonneg hg0 hx0]
    have h1 : 1 ≤ dtau 2 x := one_le_dtau (by norm_num) hx
    rw [abs_of_nonneg (pow_nonneg hb0 i)]
    calc Real.log ((g : ℝ) * x) ^ i ≤ ((1 + Real.log g) * (1 + Real.log x)) ^ i :=
          pow_le_pow_left₀ hb0 hb1 i
      _ ≤ ((1 + Real.log g) * (1 + Real.log x)) ^ 2 := pow_le_pow_right₀ hone hi
      _ = (1 + Real.log g) ^ 2 * (1 + Real.log x) ^ 2 := mul_pow _ _ _
      _ ≤ (1 + Real.log g) ^ 2 * (1 + Real.log x) ^ 2 * dtau 2 x :=
          le_mul_of_one_le_right (by positivity) h1
  · rw [abs_zero]
    exact mul_nonneg (by positivity) (dtau_nonneg 2 x)

theorem DB_zero_delta : DB 0 1 delta := by
  intro n
  unfold delta
  rw [dtau_zero_left]
  split_ifs <;> simp

theorem DB_convL {B : ℝ} (hB : 1 ≤ B) (l : List (ℕ → ℝ)) (h : ∀ f ∈ l, DB 2 B f) :
    DB (2 * l.length) (B ^ l.length) (convL l) := by
  induction l with
  | nil => simpa [convL] using DB_zero_delta
  | cons f l ih =>
    have h1 := DB.dconv (h f List.mem_cons_self)
      (ih fun f' hf' => h f' (List.mem_cons_of_mem _ hf')) (by linarith)
      (pow_nonneg (by linarith) _)
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm, pow_succ']
    exact h1

theorem DB.sum_abs_le {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, |a n| ≤ B * N * (1 + Real.log N) ^ (2 * s) := by
  have hL := one_add_log_natCast_nonneg N
  calc ∑ n ∈ Finset.Icc 1 N, |a n|
      ≤ ∑ n ∈ Finset.Icc 1 N, B * (1 + Real.log N) ^ s * dtau s n :=
        Finset.sum_le_sum fun n hn => h.abs_le_of_le hB (Finset.mem_Icc.mp hn).2
    _ = B * (1 + Real.log N) ^ s * ∑ n ∈ Finset.Icc 1 N, dtau s n := by rw [Finset.mul_sum]
    _ ≤ B * (1 + Real.log N) ^ s * (N * (1 + Real.log N) ^ s) :=
        mul_le_mul_of_nonneg_left (sum_dtau_le s N) (mul_nonneg hB (pow_nonneg hL s))
    _ = B * N * (1 + Real.log N) ^ (2 * s) := by rw [two_mul, pow_add]; ring

theorem DB.sum_abs_div_le {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, |a n| / n ≤ B * (1 + Real.log N) ^ (2 * s) := by
  have hL := one_add_log_natCast_nonneg N
  calc ∑ n ∈ Finset.Icc 1 N, |a n| / n
      ≤ ∑ n ∈ Finset.Icc 1 N, B * (1 + Real.log N) ^ s * (dtau s n / n) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (h.abs_le_of_le hB (Finset.mem_Icc.mp hn).2)
          (Nat.cast_nonneg n)
    _ = B * (1 + Real.log N) ^ s * ∑ n ∈ Finset.Icc 1 N, dtau s n / n := by rw [Finset.mul_sum]
    _ ≤ B * (1 + Real.log N) ^ s * (1 + Real.log N) ^ s :=
        mul_le_mul_of_nonneg_left (sum_dtau_div_le s N) (mul_nonneg hB (pow_nonneg hL s))
    _ = B * (1 + Real.log N) ^ (2 * s) := by rw [two_mul, pow_add]; ring

theorem DB.sum_sq_le {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, a n ^ 2 ≤ B ^ 2 * N * (1 + Real.log N) ^ (2 * s + s * s) := by
  have hL := one_add_log_natCast_nonneg N
  calc ∑ n ∈ Finset.Icc 1 N, a n ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 N, B ^ 2 * (1 + Real.log N) ^ (2 * s) * dtau (s * s) n := by
        refine Finset.sum_le_sum fun n hn => ?_
        have h1 := h.abs_le_of_le hB (Finset.mem_Icc.mp hn).2
        calc a n ^ 2 = |a n| ^ 2 := (sq_abs _).symm
          _ ≤ (B * (1 + Real.log N) ^ s * dtau s n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = B ^ 2 * (1 + Real.log N) ^ (2 * s) * (dtau s n * dtau s n) := by
              rw [two_mul, pow_add]; ring
          _ ≤ B ^ 2 * (1 + Real.log N) ^ (2 * s) * dtau (s * s) n :=
              mul_le_mul_of_nonneg_left (dtau_mul_dtau_le s s n)
                (mul_nonneg (sq_nonneg B) (pow_nonneg hL _))
    _ = B ^ 2 * (1 + Real.log N) ^ (2 * s) * ∑ n ∈ Finset.Icc 1 N, dtau (s * s) n := by
        rw [Finset.mul_sum]
    _ ≤ B ^ 2 * (1 + Real.log N) ^ (2 * s) * (N * (1 + Real.log N) ^ (s * s)) :=
        mul_le_mul_of_nonneg_left (sum_dtau_le (s * s) N)
          (mul_nonneg (sq_nonneg B) (pow_nonneg hL _))
    _ = B ^ 2 * N * (1 + Real.log N) ^ (2 * s + s * s) := by
        rw [pow_add (1 + Real.log N) (2 * s) (s * s)]; ring

theorem decay_le_dyadic (K : ℕ) {X : ℝ} (hX : 0 < X) (n J : ℕ) (hn : (n : ℝ) ≤ 2 ^ J * X) :
    1 / (1 + (n : ℝ) / X) ^ K
      ≤ ∑ j ∈ Finset.range (J + 1),
          if (n : ℝ) ≤ 2 ^ j * X then (2 : ℝ) ^ K / 2 ^ (j * K) else 0 := by
  have hnX : 0 ≤ (n : ℝ) / X := div_nonneg (Nat.cast_nonneg n) hX.le
  induction J with
  | zero =>
    rw [Finset.sum_range_one, if_pos hn, Nat.zero_mul, pow_zero, div_one]
    have h1 : 1 ≤ (1 + (n : ℝ) / X) ^ K := one_le_pow₀ (by linarith)
    calc 1 / (1 + (n : ℝ) / X) ^ K ≤ 1 := by
          rw [div_le_one (by positivity)]; exact h1
      _ ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  | succ J ih =>
    rw [Finset.sum_range_succ]
    by_cases h : (n : ℝ) ≤ 2 ^ J * X
    · refine (ih h).trans (le_add_of_nonneg_right ?_)
      rw [if_pos hn]
      positivity
    · rw [not_le] at h
      rw [if_pos hn]
      refine le_trans ?_ (le_add_of_nonneg_left
        (Finset.sum_nonneg fun j _ => by split_ifs <;> positivity))
      have h2 : (2 : ℝ) ^ J ≤ 1 + n / X := by
        have : (2 : ℝ) ^ J < n / X := by rw [lt_div_iff₀ hX]; exact h
        linarith
      have e : (2 : ℝ) ^ K / 2 ^ ((J + 1) * K) = 1 / (2 ^ J) ^ K := by
        rw [Nat.succ_mul, pow_add, ← pow_mul]
        field_simp
      rw [e]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h2 K)

theorem sum_decay_le_dyadic (K : ℕ) {X : ℝ} (hX : 0 < X) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hf0 : f 0 = 0) (M J : ℕ) (hJ : (M : ℝ) ≤ 2 ^ J * X) :
    ∑ n ∈ Finset.range M, f n / (1 + (n : ℝ) / X) ^ K
      ≤ ∑ j ∈ Finset.range (J + 1),
          (2 : ℝ) ^ K / 2 ^ (j * K) * ∑ n ∈ Finset.Icc 1 ⌊(2 : ℝ) ^ j * X⌋₊, f n := by
  calc ∑ n ∈ Finset.range M, f n / (1 + (n : ℝ) / X) ^ K
      ≤ ∑ n ∈ Finset.range M, ∑ j ∈ Finset.range (J + 1),
          if (n : ℝ) ≤ 2 ^ j * X then (2 : ℝ) ^ K / 2 ^ (j * K) * f n else 0 := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnJ : (n : ℝ) ≤ 2 ^ J * X :=
          le_trans (by exact_mod_cast (Finset.mem_range.mp hn).le) hJ
        have h1 := mul_le_mul_of_nonneg_left (decay_le_dyadic K hX n J hnJ) (hf n)
        rw [Finset.mul_sum, mul_one_div] at h1
        refine h1.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        split_ifs
        · ring
        · ring
    _ = ∑ j ∈ Finset.range (J + 1), ∑ n ∈ Finset.range M,
          if (n : ℝ) ≤ 2 ^ j * X then (2 : ℝ) ^ K / 2 ^ (j * K) * f n else 0 := Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range (J + 1),
          (2 : ℝ) ^ K / 2 ^ (j * K) * ∑ n ∈ Finset.Icc 1 ⌊(2 : ℝ) ^ j * X⌋₊, f n := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hc : (0 : ℝ) ≤ 2 ^ K / 2 ^ (j * K) := by positivity
        rw [Finset.mul_sum, ← Finset.sum_filter,
          ← Finset.sum_erase _ (a := 0) (by rw [hf0, mul_zero])]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
          fun n _ _ => mul_nonneg hc (hf n)
        obtain ⟨hn0, hn1⟩ := Finset.mem_erase.mp hn
        have hn2 := (Finset.mem_filter.mp hn1).2
        exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0, Nat.le_floor hn2⟩

theorem log_floor_two_pow_mul_le {X : ℝ} (hX : 0 < X) (j : ℕ) :
    Real.log (⌊(2 : ℝ) ^ j * X⌋₊ : ℝ) ≤ j + |Real.log X| := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rcases Nat.eq_zero_or_pos ⌊(2 : ℝ) ^ j * X⌋₊ with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact add_nonneg hj (abs_nonneg _)
  · have hpos : (0 : ℝ) < 2 ^ j * X := by positivity
    have h1 : (⌊(2 : ℝ) ^ j * X⌋₊ : ℝ) ≤ 2 ^ j * X := Nat.floor_le hpos.le
    have h2 : Real.log (⌊(2 : ℝ) ^ j * X⌋₊ : ℝ) ≤ Real.log (2 ^ j * X) :=
      Real.log_le_log (by exact_mod_cast h) h1
    have h3 : Real.log ((2 : ℝ) ^ j * X) = j * Real.log 2 + Real.log X := by
      rw [Real.log_mul (by positivity) hX.ne', Real.log_pow]
    have h4 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h5 : (j : ℝ) * Real.log 2 ≤ j := by nlinarith
    have h6 := le_abs_self (Real.log X)
    linarith

theorem DB.sum_range_decay_le {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) (K : ℕ)
    {X : ℝ} (hX : 0 < X) (M J : ℕ) (hJ : (M : ℝ) ≤ 2 ^ J * X) :
    ∑ n ∈ Finset.range M, |a n| / (1 + (n : ℝ) / X) ^ K
      ≤ ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ K / 2 ^ (j * K) *
          (B * (2 ^ j * X) * ((1 + (j : ℝ)) * (1 + |Real.log X|)) ^ (2 * s)) := by
  refine (sum_decay_le_dyadic K hX (fun n => |a n|) (fun n => abs_nonneg _)
    (by simp [h.zero]) M J hJ).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  have hpos : (0 : ℝ) < 2 ^ j * X := by positivity
  have hN : (⌊(2 : ℝ) ^ j * X⌋₊ : ℝ) ≤ 2 ^ j * X := Nat.floor_le hpos.le
  have hlog := log_floor_two_pow_mul_le hX j
  have hL0 := one_add_log_natCast_nonneg ⌊(2 : ℝ) ^ j * X⌋₊
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hlog' : 1 + Real.log (⌊(2 : ℝ) ^ j * X⌋₊ : ℝ) ≤ (1 + (j : ℝ)) * (1 + |Real.log X|) := by
    nlinarith [mul_nonneg hj (abs_nonneg (Real.log X))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ n ∈ Finset.Icc 1 ⌊(2 : ℝ) ^ j * X⌋₊, |a n|
      ≤ B * (⌊(2 : ℝ) ^ j * X⌋₊ : ℝ) * (1 + Real.log (⌊(2 : ℝ) ^ j * X⌋₊ : ℝ)) ^ (2 * s) :=
        h.sum_abs_le hB _
    _ ≤ B * (2 ^ j * X) * ((1 + (j : ℝ)) * (1 + |Real.log X|)) ^ (2 * s) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hN hB) (pow_le_pow_left₀ hL0 hlog' _)
          (pow_nonneg hL0 _) (mul_nonneg hB hpos.le)

theorem DB.summable_decay {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ => |a n| / (1 + c * n) ^ 2 := by
  have hB : 0 ≤ B := h.nonneg
  have hX : 0 < 1 / c := by positivity
  have hS : Summable fun j : ℕ => (1 + (j : ℝ)) ^ (2 * s) * (1 / 2 : ℝ) ^ j := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (2 * s) (r := 1 / 2)
      (by rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num)]; norm_num)
    have h2 := ((summable_nat_add_iff 1).mpr h1).mul_left 2
    refine h2.congr fun j => ?_
    rw [pow_succ]
    push_cast
    ring
  have e : (fun n : ℕ => |a n| / (1 + c * n) ^ 2)
      = fun n : ℕ => |a n| / (1 + (n : ℝ) / (1 / c)) ^ 2 := by
    funext n
    rw [div_div_eq_mul_div, div_one, mul_comm (n : ℝ) c]
  rw [e]
  refine summable_of_sum_range_le
    (c := 4 * B * (1 / c) * (1 + |Real.log (1 / c)|) ^ (2 * s)
      * ∑' j : ℕ, (1 + (j : ℝ)) ^ (2 * s) * (1 / 2 : ℝ) ^ j)
    (fun n => by positivity) fun M => ?_
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt ((M : ℝ) / (1 / c)) one_lt_two
  have hJ' : (M : ℝ) ≤ 2 ^ J * (1 / c) := by
    rw [div_lt_iff₀ hX] at hJ
    exact hJ.le
  refine (h.sum_range_decay_le hB 2 hX M J hJ').trans ?_
  calc ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ 2 / 2 ^ (j * 2) *
        (B * (2 ^ j * (1 / c)) * ((1 + (j : ℝ)) * (1 + |Real.log (1 / c)|)) ^ (2 * s))
      = (4 * B * (1 / c) * (1 + |Real.log (1 / c)|) ^ (2 * s))
          * ∑ j ∈ Finset.range (J + 1), (1 + (j : ℝ)) ^ (2 * s) * (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, pow_mul, one_div, one_div, inv_pow]
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (hS.sum_le_tsum _ fun j _ => by positivity) (by positivity)

theorem DB.tsum_decay_le (s : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (a : ℕ → ℝ), 0 ≤ B → DB s B a →
    ∀ X : ℝ, 1 ≤ X → ∑' n : ℕ, |a n| / (1 + n / X) ^ (2 * s + 2)
      ≤ C * B * X * (1 + Real.log X) ^ (2 * s) := by
  refine ⟨2 ^ (2 * s + 3), by positivity, fun B a hB h X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun M => ?_
  have hJ : (M : ℝ) ≤ 2 ^ M * X := by
    have h1 : (M : ℝ) ≤ 2 ^ M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
    have h2 : (0 : ℝ) ≤ 2 ^ M := by positivity
    nlinarith
  refine (h.sum_range_decay_le hB (2 * s + 2) hX0 M M hJ).trans ?_
  rw [abs_of_nonneg hlogX]
  have hLX : 0 ≤ 1 + Real.log X := by linarith
  calc ∑ j ∈ Finset.range (M + 1), (2 : ℝ) ^ (2 * s + 2) / 2 ^ (j * (2 * s + 2)) *
        (B * (2 ^ j * X) * ((1 + (j : ℝ)) * (1 + Real.log X)) ^ (2 * s))
      ≤ ∑ j ∈ Finset.range (M + 1),
          (2 ^ (2 * s + 2) * B * X * (1 + Real.log X) ^ (2 * s)) * (1 / 2 : ℝ) ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hj : 1 + (j : ℝ) ≤ 2 ^ j := by
          have := Nat.lt_two_pow_self (n := j)
          exact_mod_cast (by omega : 1 + j ≤ 2 ^ j)
        have hj0 : (0 : ℝ) ≤ 1 + (j : ℝ) := by positivity
        have hpow : ((1 + (j : ℝ)) * (1 + Real.log X)) ^ (2 * s)
            ≤ ((2 : ℝ) ^ j) ^ (2 * s) * (1 + Real.log X) ^ (2 * s) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj0 hj _) (pow_nonneg hLX _)
        have e : (2 : ℝ) ^ (j * (2 * s + 2)) = ((2 : ℝ) ^ j) ^ (2 * s) * 2 ^ j * 2 ^ j := by
          have e' : j * (2 * s + 2) = j * (2 * s) + j + j := by ring
          rw [e', pow_add, pow_add, pow_mul]
        calc (2 : ℝ) ^ (2 * s + 2) / 2 ^ (j * (2 * s + 2)) *
              (B * (2 ^ j * X) * ((1 + (j : ℝ)) * (1 + Real.log X)) ^ (2 * s))
            ≤ (2 : ℝ) ^ (2 * s + 2) / 2 ^ (j * (2 * s + 2)) *
              (B * (2 ^ j * X) * (((2 : ℝ) ^ j) ^ (2 * s) * (1 + Real.log X) ^ (2 * s))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpow (mul_nonneg hB (by positivity))) (by positivity)
          _ = (2 ^ (2 * s + 2) * B * X * (1 + Real.log X) ^ (2 * s)) * (1 / 2 : ℝ) ^ j := by
              rw [e, one_div, inv_pow]
              field_simp
    _ = (2 ^ (2 * s + 2) * B * X * (1 + Real.log X) ^ (2 * s))
          * ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ (2 ^ (2 * s + 2) * B * X * (1 + Real.log X) ^ (2 * s)) * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = 2 ^ (2 * s + 3) * B * X * (1 + Real.log X) ^ (2 * s) := by ring

end BHB.Arith
end
end Src_BHB_Arith_Divisor

section Src_BHB_Arith_Weight

open MeasureTheory Complex
open scoped BigOperators Real FourierTransform SchwartzMap

noncomputable section

namespace BHB.Arith

namespace WeightAux

theorem abs_sign_mul {s : ℤ} (hs : s = 1 ∨ s = -1) (x : ℝ) : |(s : ℝ) * x| = |x| := by
  rcases hs with rfl | rfl
  · simp
  · simp

theorem schwartz_decay (F : 𝓢(ℝ, ℂ)) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖F x‖ ≤ C / (1 + |x|) ^ K := by
  refine ⟨2 ^ K * (Finset.Iic ((K, 0) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) F, by positivity, fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((K, 0) : ℕ × ℕ))
    (k := K) (n := 0) le_rfl le_rfl F x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h

theorem schwartz_re_hasDerivAt (F : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (F x).re) ((SchwartzMap.derivCLM ℝ ℂ F) x).re x := by
  have h1 : HasDerivAt (⇑F) (deriv (⇑F) x) x := F.differentiableAt.hasDerivAt
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1

theorem weight_eq_re (w : Weight) : ∃ H : 𝓢(ℝ, ℂ), w.h = fun x : ℝ => (H x).re := by
  obtain ⟨H, hH⟩ := w.exists_schwartz
  refine ⟨H, funext fun x => ?_⟩
  rw [hH, Complex.ofReal_re]

theorem weight_contDiff (w : Weight) (n : ℕ) : ContDiff ℝ n w.h := by
  obtain ⟨H, hH⟩ := weight_eq_re w
  rw [hH]
  exact Complex.reCLM.contDiff.comp (H.smooth n)

end WeightAux

open WeightAux

theorem hside_decay (w : Weight) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∀ K : ℕ, ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |hside w.h s x| ≤ C / (1 + x) ^ K := by
  intro K
  obtain ⟨C, hC⟩ := w.h_decay K
  refine ⟨C, fun x hx => ?_⟩
  have h := hC ((s : ℝ) * x)
  rw [abs_sign_mul hs, abs_of_nonneg hx] at h
  exact h

theorem weight_hasDerivAt (w : Weight) :
    ∃ h' : ℝ → ℝ, (∀ x, HasDerivAt w.h (h' x) x) ∧ Continuous h' ∧
      ∀ K : ℕ, ∃ C : ℝ, ∀ x : ℝ, |h' x| ≤ C / (1 + |x|) ^ K := by
  obtain ⟨H, hH⟩ := weight_eq_re w
  set H1 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℝ ℂ H with hH1
  refine ⟨fun x => (H1 x).re, fun x => ?_, ?_, fun K => ?_⟩
  · rw [hH]
    exact schwartz_re_hasDerivAt H x
  · exact Complex.continuous_re.comp H1.continuous
  · obtain ⟨C, -, hC⟩ := schwartz_decay H1 K
    exact ⟨C, fun x => (Complex.abs_re_le_norm _).trans (hC x)⟩

theorem weight_hasDerivAt_two (w : Weight) :
    ∃ h' h'' : ℝ → ℝ, (∀ x, HasDerivAt w.h (h' x) x) ∧ (∀ x, HasDerivAt h' (h'' x) x) ∧
      Continuous h'' ∧ ∀ K : ℕ, ∃ C : ℝ, ∀ x : ℝ, |h' x| + |h'' x| ≤ C / (1 + |x|) ^ K := by
  obtain ⟨H, hH⟩ := weight_eq_re w
  set H1 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℝ ℂ H with hH1
  set H2 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℝ ℂ H1 with hH2
  refine ⟨fun x => (H1 x).re, fun x => (H2 x).re, fun x => ?_, fun x => ?_, ?_, fun K => ?_⟩
  · rw [hH]
    exact schwartz_re_hasDerivAt H x
  · exact schwartz_re_hasDerivAt H1 x
  · exact Complex.continuous_re.comp H2.continuous
  · obtain ⟨C1, -, hC1⟩ := schwartz_decay H1 K
    obtain ⟨C2, -, hC2⟩ := schwartz_decay H2 K
    refine ⟨C1 + C2, fun x => ?_⟩
    rw [add_div]
    exact add_le_add ((Complex.abs_re_le_norm _).trans (hC1 x))
      ((Complex.abs_re_le_norm _).trans (hC2 x))

namespace WeightAux

theorem fourier_continuous_of_integrable {g : ℝ → ℂ} (h0 : Integrable g) : Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ h0

theorem norm_fourier_le_integral_norm (g : ℝ → ℂ) (ξ : ℝ) : ‖𝓕 g ξ‖ ≤ ∫ v, ‖g v‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

theorem fourier_integrable_of_contDiff_two {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (h0 : Integrable g)
    (h1 : Integrable (deriv g)) (h2 : Integrable (deriv (deriv g))) : Integrable (𝓕 g) := by
  have hd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg1 : ContDiff ℝ 1 (deriv g) := by
    have h : ContDiff ℝ (1 + 1) g := by
      norm_num
      exact hg
    exact h.deriv'
  have hd1 : Differentiable ℝ (deriv g) := hg1.differentiable (by norm_num)
  have e1 := Real.fourier_deriv h0 hd h1
  have e2 := Real.fourier_deriv h1 hd1 h2
  set A : ℝ := ∫ v, ‖g v‖ with hA
  set B : ℝ := ∫ v, ‖deriv (deriv g) v‖ with hB
  have hA0 : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  have hbound : ∀ ξ : ℝ, ‖𝓕 g ξ‖ ≤ (A + B) * (1 + ξ ^ 2)⁻¹ := by
    intro ξ
    have b1 : ‖𝓕 g ξ‖ ≤ A := norm_fourier_le_integral_norm g ξ
    have b2 : ‖𝓕 (deriv (deriv g)) ξ‖ ≤ B := norm_fourier_le_integral_norm _ ξ
    have e3 : 𝓕 (deriv (deriv g)) ξ = (2 * π * I * ξ) • ((2 * π * I * ξ) • 𝓕 g ξ) := by
      rw [e2, e1]
    rw [e3, norm_smul, norm_smul] at b2
    have n1 : ‖(2 * π * I * ξ : ℂ)‖ = 2 * π * |ξ| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num
    rw [n1] at b2
    have h4 : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.pi_gt_three]
    have hx : ξ ^ 2 * ‖𝓕 g ξ‖ ≤ B := by
      have h5 : 2 * π * |ξ| * (2 * π * |ξ| * ‖𝓕 g ξ‖) = (2 * π) ^ 2 * (ξ ^ 2 * ‖𝓕 g ξ‖) := by
        rw [← sq_abs ξ]
        ring
      rw [h5] at b2
      exact (le_mul_of_one_le_left (by positivity) h4).trans b2
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith
  exact Integrable.mono' (integrable_inv_one_add_sq.const_mul (A + B))
    (fourier_continuous_of_integrable h0).aestronglyMeasurable (Filter.Eventually.of_forall hbound)

end WeightAux

theorem fourier_rep {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (h0 : Integrable g)
    (h1 : Integrable (deriv g)) (h2 : Integrable (deriv (deriv g))) :
    ∃ G : ℝ → ℂ, Integrable G ∧ ∀ v : ℝ, g v = ∫ t : ℝ, G t * Complex.exp (I * t * v) := by
  have hF : Integrable (𝓕 g) := fourier_integrable_of_contDiff_two hg h0 h1 h2
  have hpi : (0 : ℝ) < 2 * π := by positivity
  refine ⟨fun t => (1 / (2 * π) : ℂ) * 𝓕 g (t / (2 * π)), ?_, fun v => ?_⟩
  · exact (hF.comp_div hpi.ne').const_mul _
  · have h3 := h0.fourierInv_fourier_eq hF (hg.continuous.continuousAt (x := v))
    rw [← h3, Real.fourierInv_eq']
    have h4 := MeasureTheory.Measure.integral_comp_div
      (fun ξ : ℝ => Complex.exp ((↑(2 * π * inner ℝ ξ v) * Complex.I)) • 𝓕 g ξ) (2 * π)
    rw [abs_of_pos hpi] at h4
    have h5 : (∫ ξ : ℝ, Complex.exp ((↑(2 * π * inner ℝ ξ v) * Complex.I)) • 𝓕 g ξ)
        = (1 / (2 * π) : ℂ) * ∫ t : ℝ, Complex.exp ((↑(2 * π * inner ℝ (t / (2 * π)) v) * Complex.I))
          • 𝓕 g (t / (2 * π)) := by
      rw [h4, Complex.real_smul, ← mul_assoc]
      have h7 : (1 / (2 * π) : ℂ) * ((2 * π : ℝ) : ℂ) = 1 := by
        have : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast hpi.ne'
        push_cast
        field_simp
      rw [h7, one_mul]
    rw [h5, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [smul_eq_mul, Real.inner_apply]
    have h6 : (↑(2 * π * (t / (2 * π) * v)) : ℂ) * Complex.I = I * t * v := by
      push_cast
      field_simp
    rw [h6]
    ring

namespace WeightAux

def expAtom (s : ℝ) (m : ℕ) (φ : ℝ → ℝ) (v : ℝ) : ℝ := Real.exp v ^ m * φ (s * Real.exp v)

theorem expAtom_hasDerivAt (s : ℝ) (m : ℕ) {φ φ' : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (v : ℝ) :
    HasDerivAt (expAtom s m φ) (m * expAtom s m φ v + s * expAtom s (m + 1) φ' v) v := by
  have h1 : HasDerivAt (fun v => Real.exp v ^ m) (m * Real.exp v ^ m) v := by
    have h : HasDerivAt (fun v => Real.exp v ^ m) (m * Real.exp v ^ (m - 1) * Real.exp v) v :=
      (Real.hasDerivAt_exp v).pow m
    have hv : (m : ℝ) * Real.exp v ^ m = m * Real.exp v ^ (m - 1) * Real.exp v := by
      cases m with
      | zero => simp
      | succ n =>
        rw [Nat.add_sub_cancel]
        ring
    rw [hv]
    exact h
  have h2 : HasDerivAt (fun v => φ (s * Real.exp v)) (φ' (s * Real.exp v) * (s * Real.exp v)) v :=
    (hφ _).comp v ((Real.hasDerivAt_exp v).const_mul s)
  have h3 : HasDerivAt (expAtom s m φ) (m * Real.exp v ^ m * φ (s * Real.exp v)
      + Real.exp v ^ m * (φ' (s * Real.exp v) * (s * Real.exp v))) v := h1.mul h2
  have hv : (m : ℝ) * expAtom s m φ v + s * expAtom s (m + 1) φ' v
      = m * Real.exp v ^ m * φ (s * Real.exp v)
        + Real.exp v ^ m * (φ' (s * Real.exp v) * (s * Real.exp v)) := by
    unfold expAtom
    ring
  rw [hv]
  exact h3

theorem expAtom_continuous (s : ℝ) (m : ℕ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (expAtom s m φ) := by
  unfold expAtom
  fun_prop

theorem integrable_exp_neg_abs : Integrable (fun v : ℝ => Real.exp (-|v|)) := by
  have hb : ∀ v : ℝ, ‖Real.exp (-|v|)‖ ≤ 2 * (1 + v ^ 2)⁻¹ := by
    intro v
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv,
      inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg v)
    rw [sq_abs] at h1
    have h2 : (1 + v ^ 2) / 2 ≤ 1 + |v| + v ^ 2 / 2 := by
      linarith [abs_nonneg v]
    exact h2.trans h1
  exact Integrable.mono' (integrable_inv_one_add_sq.const_mul 2)
    (by fun_prop : Continuous fun v : ℝ => Real.exp (-|v|)).aestronglyMeasurable
    (Filter.Eventually.of_forall hb)

theorem expAtom_integrable {s : ℝ} {m : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) {C : ℝ}
    (hb : ∀ v, |expAtom s m φ v| ≤ C * Real.exp (-|v|)) : Integrable (expAtom s m φ) :=
  Integrable.mono' (integrable_exp_neg_abs.const_mul C)
    (expAtom_continuous s m hφ).aestronglyMeasurable (Filter.Eventually.of_forall hb)

theorem pow_div_le_inv {X : ℝ} (hX : 0 < X) (m : ℕ) : X ^ m / (1 + X) ^ (m + 1) ≤ X⁻¹ := by
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hX, ← pow_succ]
  exact pow_le_pow_left₀ hX.le (by linarith) _

theorem expAtom_le_of_nonneg {s : ℤ} (hs : s = 1 ∨ s = -1) {m : ℕ} {φ : ℝ → ℝ} {C : ℝ}
    (hφ : ∀ x, |φ x| ≤ C / (1 + |x|) ^ (m + 1)) {v : ℝ} (hv : 0 ≤ v) :
    |expAtom (s : ℝ) m φ v| ≤ C * Real.exp (-|v|) := by
  have hX : 0 < Real.exp v := Real.exp_pos v
  have hC : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hφ 0)
    rw [abs_zero, add_zero, one_pow, div_one] at h
    exact h
  have h1 := hφ ((s : ℝ) * Real.exp v)
  rw [abs_sign_mul hs, abs_of_pos hX] at h1
  unfold expAtom
  rw [abs_mul, abs_of_pos (pow_pos hX m), abs_of_nonneg hv, Real.exp_neg]
  calc Real.exp v ^ m * |φ ((s : ℝ) * Real.exp v)|
      ≤ Real.exp v ^ m * (C / (1 + Real.exp v) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left h1 (pow_pos hX m).le
    _ = C * (Real.exp v ^ m / (1 + Real.exp v) ^ (m + 1)) := by ring
    _ ≤ C * (Real.exp v)⁻¹ := mul_le_mul_of_nonneg_left (pow_div_le_inv hX m) hC

theorem expAtom_le_of_nonpos {s : ℝ} {m : ℕ} (hm : 1 ≤ m) {φ : ℝ → ℝ} {C : ℝ}
    (hφ : ∀ x, |φ x| ≤ C) {v : ℝ} (hv : v ≤ 0) :
    |expAtom s m φ v| ≤ C * Real.exp (-|v|) := by
  have hX : 0 < Real.exp v := Real.exp_pos v
  have hX1 : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr hv
  have hC : 0 ≤ C := (abs_nonneg _).trans (hφ 0)
  unfold expAtom
  rw [abs_mul, abs_of_pos (pow_pos hX m), abs_of_nonpos hv, neg_neg, mul_comm]
  exact mul_le_mul (hφ _) (pow_le_of_le_one hX.le hX1 (by omega)) (pow_pos hX m).le hC

theorem expAtom_integrable_of_decay {s : ℤ} (hs : s = 1 ∨ s = -1) {m : ℕ} (hm : 1 ≤ m) {φ : ℝ → ℝ}
    (hc : Continuous φ) (hφ : ∀ K : ℕ, ∃ C : ℝ, ∀ x, |φ x| ≤ C / (1 + |x|) ^ K) :
    Integrable (expAtom (s : ℝ) m φ) := by
  obtain ⟨C1, hC1⟩ := hφ 0
  obtain ⟨C2, hC2⟩ := hφ (m + 1)
  have hC1' : ∀ x, |φ x| ≤ C1 := fun x => by
    have h := hC1 x
    rwa [pow_zero, div_one] at h
  refine expAtom_integrable hc (C := max C1 C2) fun v => ?_
  have he : 0 ≤ Real.exp (-|v|) := (Real.exp_pos _).le
  rcases le_total v 0 with hv | hv
  · exact (expAtom_le_of_nonpos hm hC1' hv).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
  · exact (expAtom_le_of_nonneg hs hC2 hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he)

theorem weight_abs_le_mul (w : Weight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |w.h x| ≤ C * |x| := by
  obtain ⟨h', hd, -, hdec⟩ := weight_hasDerivAt w
  obtain ⟨C, hC⟩ := hdec 0
  have hC' : ∀ x, |h' x| ≤ C := fun x => by
    have h := hC x
    rwa [pow_zero, div_one] at h
  refine ⟨C, (abs_nonneg _).trans (hC' 0), fun x => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := w.h) (f' := h') (s := Set.univ)
    (C := C) (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hC' t) convex_univ
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ x)
  rw [w.h_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

theorem expAtom_weight_integrable (w : Weight) {s : ℤ} (hs : s = 1 ∨ s = -1) (m : ℕ) :
    Integrable (expAtom (s : ℝ) m w.h) := by
  obtain ⟨C1, hC10, hC1⟩ := weight_abs_le_mul w
  obtain ⟨C2, hC2⟩ := w.h_decay (m + 1)
  have hc : Continuous w.h := (weight_contDiff w 0).continuous
  refine expAtom_integrable hc (C := max C1 C2) fun v => ?_
  have he : 0 ≤ Real.exp (-|v|) := (Real.exp_pos _).le
  rcases le_total v 0 with hv | hv
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
    have hX : 0 < Real.exp v := Real.exp_pos v
    have hX1 : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr hv
    have h1 := hC1 ((s : ℝ) * Real.exp v)
    rw [abs_sign_mul hs, abs_of_pos hX] at h1
    unfold expAtom
    rw [abs_mul, abs_of_pos (pow_pos hX m), abs_of_nonpos hv, neg_neg]
    calc Real.exp v ^ m * |w.h ((s : ℝ) * Real.exp v)|
        ≤ 1 * (C1 * Real.exp v) :=
          mul_le_mul (pow_le_one₀ hX.le hX1) h1 (abs_nonneg _) zero_le_one
      _ = C1 * Real.exp v := one_mul _
  · exact (expAtom_le_of_nonneg hs hC2 hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he)

end WeightAux

theorem hside_exp_regular (w : Weight) {s : ℤ} (hs : s = 1 ∨ s = -1) {j : ℕ} (hj : j ≤ 2) :
    let g : ℝ → ℂ := fun v => ((Real.exp v ^ j * hside w.h s (Real.exp v) : ℝ) : ℂ)
    ContDiff ℝ 2 g ∧ Integrable g ∧ Integrable (deriv g) ∧ Integrable (deriv (deriv g)) := by
  intro g
  obtain ⟨h', h'', hd1, hd2, hc2, hdec⟩ := weight_hasDerivAt_two w
  have hc1 : Continuous h' := continuous_iff_continuousAt.2 fun x => (hd2 x).continuousAt
  have hdec1 : ∀ K : ℕ, ∃ C : ℝ, ∀ x, |h' x| ≤ C / (1 + |x|) ^ K := fun K => by
    obtain ⟨C, hC⟩ := hdec K
    exact ⟨C, fun x => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hC x)⟩
  have hdec2 : ∀ K : ℕ, ∃ C : ℝ, ∀ x, |h'' x| ≤ C / (1 + |x|) ^ K := fun K => by
    obtain ⟨C, hC⟩ := hdec K
    exact ⟨C, fun x => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hC x)⟩

  have i0 : Integrable (expAtom (s : ℝ) j w.h) := expAtom_weight_integrable w hs j
  have i1 : Integrable (expAtom (s : ℝ) (j + 1) h') :=
    expAtom_integrable_of_decay hs (by omega) hc1 hdec1
  have i2 : Integrable (expAtom (s : ℝ) (j + 1 + 1) h'') :=
    expAtom_integrable_of_decay hs (by omega) hc2 hdec2

  have hg : g = fun v => ((expAtom (s : ℝ) j w.h v : ℝ) : ℂ) := rfl
  set g1 : ℝ → ℝ := fun v => (j : ℝ) * expAtom (s : ℝ) j w.h v + (s : ℝ) * expAtom (s : ℝ) (j + 1) h' v
    with hg1
  set g2 : ℝ → ℝ := fun v => (j : ℝ) * g1 v + (s : ℝ) * (((j + 1 : ℕ) : ℝ) *
    expAtom (s : ℝ) (j + 1) h' v + (s : ℝ) * expAtom (s : ℝ) (j + 1 + 1) h'' v) with hg2
  have hD1 : ∀ v, HasDerivAt (expAtom (s : ℝ) j w.h) (g1 v) v := fun v => expAtom_hasDerivAt _ _ hd1 v
  have hD2 : ∀ v, HasDerivAt g1 (g2 v) v := fun v =>
    ((expAtom_hasDerivAt _ _ hd1 v).const_mul (j : ℝ)).add
      ((expAtom_hasDerivAt _ _ hd2 v).const_mul (s : ℝ))
  have e1 : deriv g = fun v => ((g1 v : ℝ) : ℂ) := by
    funext v
    rw [hg]
    exact (hD1 v).ofReal_comp.deriv
  have e2 : deriv (deriv g) = fun v => ((g2 v : ℝ) : ℂ) := by
    funext v
    rw [e1]
    exact (hD2 v).ofReal_comp.deriv
  have ig1 : Integrable g1 := (i0.const_mul _).add (i1.const_mul _)
  have ig2 : Integrable g2 := (ig1.const_mul _).add (((i1.const_mul _).add (i2.const_mul _)).const_mul _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hh : ContDiff ℝ 2 w.h := weight_contDiff w 2
    have h3 : ContDiff ℝ 2 (expAtom (s : ℝ) j w.h) := by
      unfold expAtom
      exact (Real.contDiff_exp.pow j).mul (hh.comp (contDiff_const.mul Real.contDiff_exp))
    rw [hg]
    exact Complex.ofRealCLM.contDiff.comp h3
  · rw [hg]
    exact i0.ofReal
  · rw [e1]
    exact ig1.ofReal
  · rw [e2]
    exact ig2.ofReal

theorem adm_hside (w : Weight) {s : ℤ} (hs : s = 1 ∨ s = -1) : Adm (hside w.h s) := by
  refine ⟨?_, hside_decay w hs, ?_, ?_, ?_⟩
  · unfold hside
    rw [mul_zero]
    exact w.h_zero
  · obtain ⟨h', hd, hc, hdec⟩ := weight_hasDerivAt w
    refine ⟨fun x => h' ((s : ℝ) * x) * (s : ℝ), fun x => ?_, by fun_prop, fun K => ?_⟩
    · have h1 : HasDerivAt (fun x : ℝ => (s : ℝ) * x) (s : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (s : ℝ)
      exact (hd _).comp x h1
    · obtain ⟨C, hC⟩ := hdec K
      refine ⟨C, fun x hx => ?_⟩
      have h := hC ((s : ℝ) * x)
      rw [abs_sign_mul hs, abs_of_nonneg hx] at h
      have h1 : |(s : ℝ)| = 1 := by
        have := abs_sign_mul hs 1
        simpa using this
      rw [abs_mul, h1, mul_one]
      exact h
  · obtain ⟨hcd, hi0, hi1, hi2⟩ := hside_exp_regular w hs (j := 0) (by norm_num)
    obtain ⟨G, hG, hrep⟩ := fourier_rep hcd hi0 hi1 hi2
    refine ⟨G, hG, fun x hx => ?_⟩
    rw [← hrep (Real.log x), Real.exp_log hx, pow_zero, one_mul]
  · obtain ⟨hcd, hi0, hi1, hi2⟩ := hside_exp_regular w hs (j := 2) le_rfl
    obtain ⟨G, hG, hrep⟩ := fourier_rep hcd hi0 hi1 hi2
    refine ⟨G, hG, fun x hx => ?_⟩
    rw [← hrep (Real.log x), Real.exp_log hx]

theorem Adm.abs_le_mul {H : ℝ → ℝ} (hH : Adm H) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
    |H x| ≤ C * x := by
  obtain ⟨H', hd, -, hdec⟩ := hH.deriv
  obtain ⟨C, hC⟩ := hdec 0
  have hC' : ∀ x ∈ Set.Ici (0 : ℝ), ‖H' x‖ ≤ C := fun x hx => by
    have h := hC x hx
    rwa [pow_zero, div_one] at h
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun x hx => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := H) (f' := H')
    (s := Set.Ici (0 : ℝ)) (C := C) (fun t _ => (hd t).hasDerivWithinAt) hC' (convex_Ici 0)
    (Set.self_mem_Ici) (Set.mem_Ici.mpr hx)
  rw [hH.zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)

theorem Adm.decay' {H : ℝ → ℝ} (hH : Adm H) (K : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
    |H x| ≤ C / (1 + x) ^ K := by
  obtain ⟨C, hC⟩ := hH.decay K
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun x hx => ?_⟩
  have h1 : (0 : ℝ) < (1 + x) ^ K := by positivity
  exact le_trans (hC x hx) (div_le_div_of_nonneg_right (le_max_left _ _) h1.le)

end BHB.Arith

end
end Src_BHB_Arith_Weight
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

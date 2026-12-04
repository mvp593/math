import ArtinPrimitiveRoots.Proofs.qs_c_p.C3HelpersPart006


/-!
Local cutoff facts for the C3 remainder estimates.
-/

set_option autoImplicit false
set_option maxHeartbeats 20000000

open scoped NumberField ComplexConjugate
open NumberField IsDedekindDomain
open ClassFieldTheory

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.qs_c_p

open ArtinPrimitiveRoots.A2

theorem qs_c3_residue_scale_mono (M B κ α : ℝ)
    (hM : 0 < M) (hB : 0 < B) (hBκ : B ≤ κ) (hα : 1 < α) :
    B ^ α * Real.sqrt (M / B) ≤ Real.sqrt M * κ ^ (α - 1 / 2) := by
  have hpow : 0 < α - 1 / 2 := by linarith
  have hκpos : 0 < κ := lt_of_lt_of_le hB hBκ
  have hsqrtM : Real.sqrt (M / B) = Real.sqrt M / Real.sqrt B :=
    Real.sqrt_div hM.le B
  have hsqrtB : Real.sqrt B = B ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow B
  have hscale : B ^ α * Real.sqrt (M / B) = Real.sqrt M * B ^ (α - 1 / 2) := by
    rw [hsqrtM, hsqrtB]
    calc
      B ^ α * (Real.sqrt M / B ^ (1 / 2 : ℝ)) =
          Real.sqrt M * (B ^ α / B ^ (1 / 2 : ℝ)) := by ring
      _ = Real.sqrt M * B ^ (α - 1 / 2) := by
          rw [← Real.rpow_sub hB α (1 / 2)]
  rw [hscale]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hB.le hBκ hpow.le) (Real.sqrt_nonneg M)


theorem qs_c3_sum3_comm {α β γ M : Type*} [AddCommMonoid M]
    (S : Finset α) (T : Finset β) (U : Finset γ)
    (f : α → β → γ → M) :
    (∑ a ∈ S, ∑ b ∈ T, ∑ c ∈ U, f a b c) =
      ∑ b ∈ T, ∑ c ∈ U, ∑ a ∈ S, f a b c := by
  classical
  calc
    _ = ∑ b ∈ T, ∑ a ∈ S, ∑ c ∈ U, f a b c := Finset.sum_comm
    _ = ∑ b ∈ T, ∑ c ∈ U, ∑ a ∈ S, f a b c := by
      apply Finset.sum_congr rfl
      intro b hb
      exact Finset.sum_comm


/-- The exponent hypothesis bounds every C2u matrix norm by the dyadic length envelope. -/
theorem qs_c3_norm_exp_envelope {K : Type} [Field K] [NumberField K]
    {m : ClassFieldTheory.RayClassModulus K} {qS : Ideal (𝓞 K)}
    (F : QSFamily m qS) (hrf : ∀ g h, F.rayFactor g h = 1)
    (α ε : ℝ) (hε : 0 < ε) (hexp : QSHasExponent F α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B n D : ℝ), 1 ≤ B → 1 ≤ n → 1 ≤ D → D ≤ 2 * n →
        qsNorm F (2 * B) (2 * n / D) ≤
          C * (n * B) ^ ε * (n / D + B ^ α) := by
  obtain ⟨C₀, hC₀, hbound⟩ := hexp ε hε
  let C : ℝ := C₀ * 4 ^ ε * (2 + 2 ^ α)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro B n D hB hn hD hD₂n
  have hDpos : 0 < D := by linarith
  have hnD : 1 ≤ 2 * n / D := (one_le_div₀ hDpos).2 hD₂n
  have htwoB : 1 ≤ 2 * B := by linarith
  have hscale : (2 * n / D) * (2 * B) ≤ 4 * (n * B) := by
    have hDmul : 4 * (n * B) ≤ 4 * (n * B) * D := by
      have := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 4 * (n * B))
      nlinarith
    have hdiv := (div_le_iff₀ hDpos).2 hDmul
    calc
      (2 * n / D) * (2 * B) = (4 * (n * B)) / D := by field_simp; ring
      _ ≤ 4 * (n * B) := hdiv
  have hscalePow : ((2 * n / D) * (2 * B)) ^ ε ≤ 4 ^ ε * (n * B) ^ ε := by
    calc
      ((2 * n / D) * (2 * B)) ^ ε ≤ (4 * (n * B)) ^ ε :=
        Real.rpow_le_rpow (by positivity) hscale hε.le
      _ = 4 ^ ε * (n * B) ^ ε := by
        rw [show 4 * (n * B) = 4 * (n * B) by rfl, Real.mul_rpow (by norm_num) (by positivity)]
  have hsum : (2 * n / D) + (2 * B) ^ α ≤ (2 + 2 ^ α) * (n / D + B ^ α) := by
    have hpow : (2 * B) ^ α = 2 ^ α * B ^ α :=
      Real.mul_rpow (by norm_num) (by positivity)
    have hdiv0 : 0 ≤ n / D := div_nonneg (by positivity) (by positivity)
    have hBpow0 : 0 ≤ B ^ α := Real.rpow_nonneg (by linarith) α
    have htwoPow0 : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) α
    rw [hpow, show 2 * n / D = 2 * (n / D) by ring]
    nlinarith
  rw [qs_norm_symm_M0 F hrf (2 * B) (2 * n / D)]
  calc
    qsNorm F (2 * n / D) (2 * B) ≤
        C₀ * ((2 * n / D) * (2 * B)) ^ ε *
          ((2 * n / D) + (2 * B) ^ α) :=
      hbound (2 * n / D) (2 * B) hnD htwoB
    _ ≤ C₀ * (4 ^ ε * (n * B) ^ ε) *
          ((2 + 2 ^ α) * (n / D + B ^ α)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hscalePow hC₀.le) hsum
        (by positivity) (by positivity)
    _ = C * (n * B) ^ ε * (n / D + B ^ α) := by
      dsimp [C]
      ring

/-- The product of two C2u matrix norms expands into the three standard dyadic terms. -/
theorem qs_c3_sqrt_norm_product_envelope {K : Type} [Field K] [NumberField K]
    {m : ClassFieldTheory.RayClassModulus K} {qS : Ideal (𝓞 K)}
    (F : QSFamily m qS) (hrf : ∀ g h, F.rayFactor g h = 1)
    (α ε : ℝ) (hε : 0 < ε) (_hα : 1 < α)
    (hexp : QSHasExponent F α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B n D₁ D₂ : ℝ), 1 ≤ B → 1 ≤ n → 1 ≤ D₁ → 1 ≤ D₂ →
        D₁ ≤ 2 * n → D₂ ≤ 2 * n →
          Real.sqrt (qsNorm F (2 * B) (2 * n / D₁) * qsNorm F (2 * B) (2 * n / D₂)) ≤
            C * (n * B) ^ ε *
              (n / Real.sqrt (D₁ * D₂) +
                Real.sqrt n * B ^ (α / 2) * (1 / Real.sqrt D₁ + 1 / Real.sqrt D₂) + B ^ α) := by
  obtain ⟨C, hC, hEnv⟩ := qs_c3_norm_exp_envelope F hrf α ε hε hexp
  refine ⟨C, hC, ?_⟩
  intro B n D₁ D₂ hB hn hD₁ hD₂ hD₁n hD₂n
  have hEnv₁ := hEnv B n D₁ hB hn hD₁ hD₁n
  have hEnv₂ := hEnv B n D₂ hB hn hD₂ hD₂n
  let X : ℝ := n / D₁
  let Y : ℝ := n / D₂
  let A : ℝ := B ^ α
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hN₁ : 0 ≤ qsNorm F (2 * B) (2 * n / D₁) := sq_nonneg _
  have hN₂ : 0 ≤ qsNorm F (2 * B) (2 * n / D₂) := sq_nonneg _
  have hN₁' : qsNorm F (2 * B) (2 * n / D₁) ≤ C * (n * B) ^ ε * (X + A) := by
    dsimp [X, A]
    exact hEnv₁
  have hN₂' : qsNorm F (2 * B) (2 * n / D₂) ≤ C * (n * B) ^ ε * (Y + A) := by
    dsimp [Y, A]
    exact hEnv₂
  have hprod :
      qsNorm F (2 * B) (2 * n / D₁) * qsNorm F (2 * B) (2 * n / D₂) ≤
        (C * (n * B) ^ ε) ^ 2 * ((X + A) * (Y + A)) := by
    have hcoeff : 0 ≤ C * (n * B) ^ ε := by positivity
    calc
      _ ≤ (C * (n * B) ^ ε * (X + A)) * (C * (n * B) ^ ε * (Y + A)) :=
        mul_le_mul hN₁' hN₂' hN₂ (by positivity)
      _ = _ := by ring
  have hcross :
      Real.sqrt ((X + A) * (Y + A)) ≤
        Real.sqrt (X * Y) + Real.sqrt (X * A) + Real.sqrt (A * Y) + A := by
    have hXsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX
    have hYsq : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hY
    have hAsq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
    have hxy : Real.sqrt (X * Y) = Real.sqrt X * Real.sqrt Y :=
      Real.sqrt_mul hX Y
    have hxa : Real.sqrt (X * A) = Real.sqrt X * Real.sqrt A :=
      Real.sqrt_mul hX A
    have hay : Real.sqrt (A * Y) = Real.sqrt A * Real.sqrt Y :=
      Real.sqrt_mul hA Y
    have hRnonneg : 0 ≤ Real.sqrt (X * Y) + Real.sqrt (X * A) +
        Real.sqrt (A * Y) + A := by positivity
    have hcompX : X + A ≤ (Real.sqrt X + Real.sqrt A) ^ 2 := by
      have hXsq' : (Real.sqrt X) ^ 2 = X := Real.sq_sqrt hX
      have hAsq' : (Real.sqrt A) ^ 2 = A := Real.sq_sqrt hA
      rw [add_sq]
      nlinarith [mul_nonneg (Real.sqrt_nonneg X) (Real.sqrt_nonneg A), hXsq', hAsq']
    have hcompY : Y + A ≤ (Real.sqrt Y + Real.sqrt A) ^ 2 := by
      have hYsq' : (Real.sqrt Y) ^ 2 = Y := Real.sq_sqrt hY
      have hAsq' : (Real.sqrt A) ^ 2 = A := Real.sq_sqrt hA
      rw [add_sq]
      nlinarith [mul_nonneg (Real.sqrt_nonneg Y) (Real.sqrt_nonneg A), hYsq', hAsq']
    have hcomp : (X + A) * (Y + A) ≤
        (Real.sqrt X + Real.sqrt A) ^ 2 * (Real.sqrt Y + Real.sqrt A) ^ 2 :=
      mul_le_mul hcompX hcompY (by positivity) (by positivity)
    have hsumLinear :
        Real.sqrt (X * Y) + Real.sqrt (X * A) + Real.sqrt (A * Y) + A =
          (Real.sqrt X + Real.sqrt A) * (Real.sqrt Y + Real.sqrt A) := by
      rw [hxy, hxa, hay]
      nlinarith [hAsq]
    have hsum : (X + A) * (Y + A) ≤
        (Real.sqrt (X * Y) + Real.sqrt (X * A) + Real.sqrt (A * Y) + A) ^ 2 := by
      calc
        _ ≤ (Real.sqrt X + Real.sqrt A) ^ 2 * (Real.sqrt Y + Real.sqrt A) ^ 2 := hcomp
        _ = ((Real.sqrt X + Real.sqrt A) * (Real.sqrt Y + Real.sqrt A)) ^ 2 := by ring
        _ = (Real.sqrt (X * Y) + Real.sqrt (X * A) + Real.sqrt (A * Y) + A) ^ 2 :=
          congrArg (fun t : ℝ => t ^ 2) hsumLinear.symm
    exact Real.sqrt_le_iff.mpr ⟨hRnonneg, hsum⟩
  have hfirst : Real.sqrt (X * Y) = n / Real.sqrt (D₁ * D₂) := by
    dsimp [X, Y]
    have hn0 : 0 ≤ n := by positivity
    have hD₁0 : 0 ≤ D₁ := by linarith
    have hD₂0 : 0 ≤ D₂ := by linarith
    have hD₁pos : 0 < D₁ := by linarith
    have hD₂pos : 0 < D₂ := by linarith
    rw [Real.sqrt_mul (div_nonneg hn0 hD₁0) (n / D₂),
      Real.sqrt_div hn0 D₁, Real.sqrt_div hn0 D₂,
      Real.sqrt_mul hD₁0 D₂]
    have hsqrtN : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0
    have hsqrtD₁ : Real.sqrt D₁ ≠ 0 := (Real.sqrt_pos.2 hD₁pos).ne'
    have hsqrtD₂ : Real.sqrt D₂ ≠ 0 := (Real.sqrt_pos.2 hD₂pos).ne'
    field_simp [hsqrtD₁, hsqrtD₂]
    rw [sq, hsqrtN]
  have hBpow : Real.sqrt (B ^ α) = B ^ (α / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ B) α (1 / 2)]
    congr 1 <;> ring
  have hcross₁ : Real.sqrt (X * A) =
      Real.sqrt n * B ^ (α / 2) / Real.sqrt D₁ := by
    dsimp [X, A]
    have hn0 : 0 ≤ n := by positivity
    calc
      Real.sqrt (n / D₁ * B ^ α) = Real.sqrt (n / D₁) * Real.sqrt (B ^ α) :=
        Real.sqrt_mul (div_nonneg hn0 (by positivity)) (B ^ α)
      _ = (Real.sqrt n / Real.sqrt D₁) * B ^ (α / 2) := by
        rw [Real.sqrt_div hn0 D₁, hBpow]
      _ = Real.sqrt n * B ^ (α / 2) / Real.sqrt D₁ := by ring
  have hcross₂ : Real.sqrt (A * Y) =
      Real.sqrt n * B ^ (α / 2) / Real.sqrt D₂ := by
    dsimp [Y, A]
    have hn0 : 0 ≤ n := by positivity
    calc
      Real.sqrt (B ^ α * (n / D₂)) = Real.sqrt (B ^ α) * Real.sqrt (n / D₂) :=
        Real.sqrt_mul (Real.rpow_nonneg (by positivity : 0 ≤ B) α) (n / D₂)
      _ = B ^ (α / 2) * (Real.sqrt n / Real.sqrt D₂) := by
        rw [hBpow, Real.sqrt_div hn0 D₂]
      _ = Real.sqrt n * B ^ (α / 2) / Real.sqrt D₂ := by ring
  have hmain :
      Real.sqrt (X + A) * Real.sqrt (Y + A) ≤
        Real.sqrt (X * Y) + Real.sqrt (X * A) + Real.sqrt (A * Y) + A := by
    calc
      _ = Real.sqrt ((X + A) * (Y + A)) :=
        (Real.sqrt_mul (add_nonneg hX hA) (Y + A)).symm
      _ ≤ _ := hcross
  calc
    _ ≤ Real.sqrt ((C * (n * B) ^ ε) ^ 2 * ((X + A) * (Y + A))) :=
      Real.sqrt_le_sqrt hprod
    _ = C * (n * B) ^ ε * Real.sqrt ((X + A) * (Y + A)) := by
      rw [Real.sqrt_mul (sq_nonneg (C * (n * B) ^ ε)) ((X + A) * (Y + A)),
        Real.sqrt_sq (by positivity)]
    _ ≤ C * (n * B) ^ ε *
        (Real.sqrt (X * Y) + Real.sqrt (X * A) + Real.sqrt (A * Y) + A) :=
      mul_le_mul_of_nonneg_left hcross (by positivity)
    _ = C * (n * B) ^ ε *
        (n / Real.sqrt (D₁ * D₂) +
          Real.sqrt n * B ^ (α / 2) * (1 / Real.sqrt D₁ + 1 / Real.sqrt D₂) + B ^ α) := by
      rw [hfirst, hcross₁, hcross₂]
      dsimp [A]
      ring



end ArtinPrimitiveRoots.Proofs.qs_c_p

import ArtinPrimitiveRoots.Proofs.qs_c_p.C3HelpersPart010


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


/-- Reindex the original high-divisor coefficient over the coprime q/c/d factors. -/
theorem qs_c3_highdiv_divisor_sum_reindex {K : Type} [Field K] [NumberField K]
    {m : ClassFieldTheory.RayClassModulus K} {qS : Ideal (𝓞 K)}
    {q c d : Ideal (𝓞 K)} (hq : Squarefree q) (hc : QSAdm (m := m) (qS := qS) c)
    (hd : QSAdm (m := m) (qS := qS) d)
    (hqc : IsCoprime q c) (hqd : IsCoprime q d) (hcd : IsCoprime c d)
    (T : ℝ) :
    (∑ e ∈ (qsDivisors (q * (c * d))).filter (fun e => T < qsN e),
        ((qsMu e : ℂ) / (qsN e : ℂ))) =
      ∑ eq ∈ qsDivisors q, ∑ ec ∈ qsDivisors c, ∑ ed ∈ qsDivisors d,
        (((qsMu eq : ℂ) * (qsMu (ec * ed) : ℂ)) /
          ((qsN eq : ℂ) * (qsN (ec * ed) : ℂ))) *
          (if T < qsN eq * qsN (ec * ed) then 1 else 0) := by
  classical
  have hq0 : q ≠ ⊥ := hq.ne_zero
  have hc0 : c ≠ ⊥ := QSC2.ne_bot_of_QSAdm hc
  have hd0 : d ≠ ⊥ := QSC2.ne_bot_of_QSAdm hd
  rw [Finset.sum_filter]
  rw [qs_c3_divisor_sum_reindex₃ hq0 hc0 hd0 hqc hqd hcd
    (fun e => if T < qsN e then ((qsMu e : ℂ) / (qsN e : ℂ)) else 0)]
  simp_rw [QSC2.qsN_mul]
  apply Finset.sum_congr rfl
  intro eq heq
  apply Finset.sum_congr rfl
  intro ec hec
  apply Finset.sum_congr rfl
  intro ed hed
  have hmu := qs_c3_qsMu_factor_three hq hc.1 hd.1 hqc hqd hcd heq hec hed
  simp only [hmu, Int.cast_mul]
  by_cases hcut : T < qsN eq * qsN (ec * ed) <;> simp [hcut]

/-- Expand one original high-divisor kernel using the q/c/d divisor factors. -/
theorem qs_c3_orig_highdiv_expand {K : Type} [Field K] [NumberField K]
    {m : ClassFieldTheory.RayClassModulus K} {qS : Ideal (𝓞 K)}
    (F : QSFamily m qS) (W : ℝ → ℝ) (M κ Λ : ℝ)
    (q c d : Ideal (𝓞 K)) (hq : Squarefree q)
    (hc : QSAdm m qS c) (hd : QSAdm m qS d)
    (hqc : IsCoprime q c) (hqd : IsCoprime q d) (hcd : IsCoprime c d) :
    qsOrigKernel (qsInnerHighDiv K) F W M κ Λ q c d =
      ∑ a ∈ qsSqfUpTo κ q,
        (qsPairChar F c d).idealValue a *
          ((qsResidueOne K : ℂ) * (Real.sqrt (M / qsN a) : ℂ) *
            mellin (fun y => (W (y ^ 2) : ℂ)) 1 *
            ∑ eq ∈ qsDivisors q, ∑ ec ∈ qsDivisors c, ∑ ed ∈ qsDivisors d,
              (((qsMu eq : ℂ) * (qsMu (ec * ed) : ℂ)) /
                ((qsN eq : ℂ) * (qsN (ec * ed) : ℂ))) *
                (if Λ * Real.sqrt (M / qsN a) < qsN eq * qsN (ec * ed)
                  then 1 else 0)) := by
  classical
  unfold qsOrigKernel
  simp only [qsInnerHighDiv]
  apply Finset.sum_congr rfl
  intro a ha
  rw [qs_c3_highdiv_divisor_sum_reindex hq hc hd hqc hqd hcd
    (Λ * Real.sqrt (M / qsN a))]

/-- Arithmetic envelope for one original high-divisor row and divisor shell. -/
theorem qs_c3_highdiv_shell_arith (M n B D₁ D₂ Λ Q α : ℝ)
    (hM : 0 < M) (hn : 1 ≤ n) (hB : 1 ≤ B) (hΛ : 1 ≤ Λ) (hQ : 1 ≤ Q)
    (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (h2B : 2 * B ≤ M)
    (hcut : Λ * Real.sqrt (M / (2 * B)) < Q * D₁ * D₂) :
    Real.sqrt (M / B) / (Q * (D₁ * D₂)) * Real.sqrt (D₁ * D₂) *
        (n / Real.sqrt (D₁ * D₂) +
          Real.sqrt n * B ^ (α / 2) * (1 / Real.sqrt D₁ + 1 / Real.sqrt D₂) + B ^ α) ≤
      4 * (n + B ^ α * Real.sqrt (M / B)) := by
  have hBpos : 0 < B := by linarith
  have hQpos : 0 < Q := by linarith
  have hD₁pos : 0 < D₁ := by linarith
  have hD₂pos : 0 < D₂ := by linarith
  have hDpos : 0 < D₁ * D₂ := mul_pos hD₁pos hD₂pos
  have hMB : 0 < M / B := div_pos hM hBpos
  have hMB2 : 0 < M / (2 * B) := by positivity
  let D : ℝ := D₁ * D₂
  let S : ℝ := Real.sqrt (M / B)
  let H : ℝ := B ^ α * S
  have hD1 : 1 ≤ D := by dsimp [D]; nlinarith [sq_nonneg (D₁ - 1), sq_nonneg (D₂ - 1)]
  have hS : 0 < S := Real.sqrt_pos.2 hMB
  have hSsq : S ^ 2 = M / B := Real.sq_sqrt hMB.le
  have hrootSq : (Real.sqrt (M / (2 * B))) ^ 2 = M / (2 * B) :=
    Real.sq_sqrt hMB2.le
  have hrootCut : Real.sqrt (M / (2 * B)) ≤ Q * D := by
    have hrootnon : 0 ≤ Real.sqrt (M / (2 * B)) := Real.sqrt_nonneg _
    have hle : Real.sqrt (M / (2 * B)) ≤ Λ * Real.sqrt (M / (2 * B)) := by
      simpa using mul_le_mul_of_nonneg_right hΛ hrootnon
    have hcut' : Λ * Real.sqrt (M / (2 * B)) < Q * (D₁ * D₂) := by
      simpa [mul_assoc] using hcut
    dsimp [D]
    exact hle.trans (le_of_lt hcut')
  have hrootSqle : (Real.sqrt (M / (2 * B))) ^ 2 ≤ (Q * D) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hrootCut 2
  have hMsplit : M / B = 2 * (M / (2 * B)) := by field_simp [hBpos.ne']
  have hSbound : S ^ 2 ≤ 2 * (Q * D) ^ 2 := by
    rw [hSsq, hMsplit, ← hrootSq]
    nlinarith [hrootSqle]
  have hSle : S ≤ Real.sqrt 2 * (Q * D) := by
    apply (sq_le_sq₀ hS.le (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    exact hSbound
  have hQD : 0 < Q * D := mul_pos hQpos (by dsimp [D]; exact hDpos)
  have hratio : S / (Q * D) ≤ Real.sqrt 2 :=
    (div_le_iff₀ hQD).2 hSle
  have hD₁sq : D₁ ≤ D₁ ^ 2 := by nlinarith [sq_nonneg (D₁ - 1)]
  have hD₂sq : D₂ ≤ D₂ ^ 2 := by nlinarith [sq_nonneg (D₂ - 1)]
  have hQsq : Q ≤ Q ^ 2 := by nlinarith [sq_nonneg (Q - 1)]
  have hden₁ : Q * D ≤ Q ^ 2 * D₁ ^ 2 * D₂ := by
    dsimp [D]
    calc
      Q * (D₁ * D₂) ≤ Q * (D₁ ^ 2 * D₂) := by
        apply mul_le_mul_of_nonneg_left
        · exact mul_le_mul_of_nonneg_right hD₁sq (by positivity)
        · exact hQpos.le
      _ ≤ Q ^ 2 * (D₁ ^ 2 * D₂) :=
        mul_le_mul_of_nonneg_right hQsq (by positivity)
      _ = Q ^ 2 * D₁ ^ 2 * D₂ := by ring
  have hden₂ : Q * D ≤ Q ^ 2 * D₁ * D₂ ^ 2 := by
    dsimp [D]
    calc
      Q * (D₁ * D₂) ≤ Q * (D₁ * D₂ ^ 2) := by
        apply mul_le_mul_of_nonneg_left
        · exact mul_le_mul_of_nonneg_left hD₂sq (by positivity)
        · exact hQpos.le
      _ ≤ Q ^ 2 * (D₁ * D₂ ^ 2) :=
        mul_le_mul_of_nonneg_right hQsq (by positivity)
      _ = Q ^ 2 * D₁ * D₂ ^ 2 := by ring
  have hcrossRatio₁ : S / (Q ^ 2 * D₁ ^ 2 * D₂) ≤ Real.sqrt 2 := by
    calc
      _ ≤ S / (Q * D) := by
        rw [div_le_div_iff₀ (by positivity) hQD]
        exact mul_le_mul_of_nonneg_left hden₁ hS.le
      _ ≤ Real.sqrt 2 := hratio
  have hcrossRatio₂ : S / (Q ^ 2 * D₁ * D₂ ^ 2) ≤ Real.sqrt 2 := by
    calc
      _ ≤ S / (Q * D) := by
        rw [div_le_div_iff₀ (by positivity) hQD]
        exact mul_le_mul_of_nonneg_left hden₂ hS.le
      _ ≤ Real.sqrt 2 := hratio
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  have hpow : (B ^ (α / 2)) ^ 2 = B ^ α := by
    calc
      (B ^ (α / 2)) ^ 2 = (B ^ (α / 2)) ^ (2 : ℝ) := by
        exact (Real.rpow_natCast (B ^ (α / 2)) 2).symm
      _ = B ^ ((α / 2) * 2) := (Real.rpow_mul hBpos.le (α / 2) 2).symm
      _ = B ^ α := by congr 1 <;> ring
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hHdef : H = B ^ α * S := rfl
  let T₁ : ℝ := S / (Q * D) * Real.sqrt D * Real.sqrt n * B ^ (α / 2) / Real.sqrt D₁
  let T₂ : ℝ := S / (Q * D) * Real.sqrt D * Real.sqrt n * B ^ (α / 2) / Real.sqrt D₂
  have hDroot : Real.sqrt D = Real.sqrt D₁ * Real.sqrt D₂ := by
    dsimp [D]
    exact Real.sqrt_mul hD₁pos.le D₂
  have hT₁sq : T₁ ^ 2 = n * H * (S / (Q ^ 2 * D₁ ^ 2 * D₂)) := by
    dsimp [T₁, H]
    rw [hDroot]
    simp only [div_pow, mul_pow]
    rw [Real.sq_sqrt (by positivity : 0 ≤ n), hpow,
      Real.sq_sqrt hD₁pos.le, Real.sq_sqrt hD₂pos.le]
    field_simp [hQpos.ne', hD₁pos.ne', hD₂pos.ne', hBpos.ne']
    dsimp [D]
    <;> ring
  have hT₂sq : T₂ ^ 2 = n * H * (S / (Q ^ 2 * D₁ * D₂ ^ 2)) := by
    dsimp [T₂, H]
    rw [hDroot]
    simp only [div_pow, mul_pow]
    rw [Real.sq_sqrt (by positivity : 0 ≤ n), hpow,
      Real.sq_sqrt hD₁pos.le, Real.sq_sqrt hD₂pos.le]
    field_simp [hQpos.ne', hD₁pos.ne', hD₂pos.ne', hBpos.ne']
    dsimp [D]
    <;> ring
  have hT₁non : 0 ≤ T₁ := by dsimp [T₁]; positivity
  have hT₂non : 0 ≤ T₂ := by dsimp [T₂]; positivity
  have hYoung : 2 * n * H ≤ (n + H) ^ 2 := by
    nlinarith [sq_nonneg (n - H)]
  have hT₁le : T₁ ≤ n + H := by
    apply (sq_le_sq₀ hT₁non (by positivity)).mp
    calc
      T₁ ^ 2 = n * H * (S / (Q ^ 2 * D₁ ^ 2 * D₂)) := hT₁sq
      _ ≤ 2 * n * H := by
        calc
          _ ≤ n * H * 2 := mul_le_mul_of_nonneg_left
            (hcrossRatio₁.trans hsqrt2) (mul_nonneg (by positivity) hH)
          _ = 2 * n * H := by ring
      _ ≤ (n + H) ^ 2 := hYoung
  have hT₂le : T₂ ≤ n + H := by
    apply (sq_le_sq₀ hT₂non (by positivity)).mp
    calc
      T₂ ^ 2 = n * H * (S / (Q ^ 2 * D₁ * D₂ ^ 2)) := hT₂sq
      _ ≤ 2 * n * H := by
        calc
          _ ≤ n * H * 2 := mul_le_mul_of_nonneg_left
            (hcrossRatio₂.trans hsqrt2) (mul_nonneg (by positivity) hH)
          _ = 2 * n * H := by ring
      _ ≤ (n + H) ^ 2 := hYoung
  have hfirst :
      S / (Q * D) * Real.sqrt D * (n / Real.sqrt D) = n * (S / (Q * D)) := by
    field_simp [Real.sqrt_ne_zero'.mpr hDpos]
    <;> ring
  have hlastCoeff : S / (Q * D) * Real.sqrt D ≤ S := by
    have hsimp : S / (Q * D) * Real.sqrt D = S / (Q * Real.sqrt D) := by
      rw [hDroot]
      field_simp [hQpos.ne', hD₁pos.ne', hD₂pos.ne']
      rw [Real.sq_sqrt hD₁pos.le, Real.sq_sqrt hD₂pos.le]
    rw [hsimp]
    have hroot1 : 1 ≤ Real.sqrt D := (Real.one_le_sqrt).2 hD1
    apply (div_le_iff₀ (mul_pos hQpos (Real.sqrt_pos.2 hDpos))).2
    calc
      S = S * 1 := by ring
      _ ≤ S * (Q * Real.sqrt D) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hS.le
  have hlast : S / (Q * D) * Real.sqrt D * B ^ α ≤ H := by
    have hBp : 0 ≤ B ^ α := Real.rpow_nonneg hBpos.le _
    calc
      _ ≤ S * B ^ α := mul_le_mul_of_nonneg_right hlastCoeff hBp
      _ = H := by rw [hHdef]; ring
  have hcross :
      S / (Q * D) * Real.sqrt D *
          (Real.sqrt n * B ^ (α / 2) *
            (1 / Real.sqrt D₁ + 1 / Real.sqrt D₂)) = T₁ + T₂ := by
    dsimp [T₁, T₂]
    ring
  calc
    _ = n * (S / (Q * D)) + T₁ + T₂ +
          S / (Q * D) * Real.sqrt D * B ^ α := by
      rw [mul_add, mul_add, hfirst, hcross]
      <;> ring
    _ ≤ 2 * n + (n + H) + (n + H) + H := by
      have hratio2 : S / (Q * D) ≤ 2 := hratio.trans hsqrt2
      have hn0 : 0 ≤ n := by linarith
      have hfirstle : n * (S / (Q * D)) ≤ 2 * n := by
        calc
          _ ≤ n * 2 := mul_le_mul_of_nonneg_left hratio2 hn0
          _ = 2 * n := by ring
      nlinarith [hT₁le, hT₂le, hlast, hfirstle]
    _ ≤ 4 * (n + H) := by nlinarith



end ArtinPrimitiveRoots.Proofs.qs_c_p

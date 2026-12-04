import ArtinPrimitiveRoots.Proofs.qs_c_p.C3HelpersPart005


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

/-- Arithmetic bound for one original residue dyad. -/

theorem qs_c3_orig_res_pairShell_expand {K : Type} [Field K] [NumberField K]
    [IsTotallyComplex K] {m : ClassFieldTheory.RayClassModulus K}
    {qS : Ideal (𝓞 K)} (F : QSFamily m qS) (W : ℝ → ℝ)
    (hrf : ∀ g h, F.rayFactor g h = 1) (hqS : qS ≠ ⊥)
    (M κ Λ n : ℝ) (q : Ideal (𝓞 K)) (cols : Finset (Ideal (𝓞 K)))
    (z : Ideal (𝓞 K) → ℂ) (hblock : QSBlockCols m qS q n cols)
    (hM : 0 < M) (hΛ : 0 < Λ) :
    qsPairSum cols z (qsOrigKernel (qsInnerRes K) F W M κ Λ q) =
      (qsResidueZero K (fun y => (W (y ^ 2) : ℂ))) *
        ∑ eq ∈ qsDivisors q,
          (qsMu eq : ℂ) *
            ∑ k ∈ Finset.range (Nat.log 2 ⌊κ⌋₊ + 1),
              ∑ l ∈ Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1),
                ∑ r ∈ Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1),
                  qsPairSum cols z (qsC3ResidueShellPairKernel F q eq κ Λ M k l r) := by
  classical
  rcases hblock with ⟨hq, hbad, hcol, hclass⟩
  have hker : ∀ c ∈ cols, ∀ d ∈ cols, IsCoprime c d →
      qsOrigKernel (qsInnerRes K) F W M κ Λ q c d =
        (qsResidueZero K (fun y => (W (y ^ 2) : ℂ))) *
          ∑ eq ∈ qsDivisors q,
            (qsMu eq : ℂ) *
            ∑ k ∈ Finset.range (Nat.log 2 ⌊κ⌋₊ + 1),
              ∑ l ∈ Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1),
                ∑ r ∈ Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1),
                  qsC3ResidueShellPairKernel F q eq κ Λ M k l r c d := by
    intro c hc d hd hcd
    have hc' := hcol c hc
    have hd' := hcol d hd
    have hExpanded := qs_c3_orig_res_shell_expand F W M κ Λ n q c d hq hc'.1 hd'.1
      hc'.2.1 hd'.2.1 hcd hc'.2.2.2 hd'.2.2.2 hΛ hM
    calc
      _ = (qsResidueZero K (fun y => (W (y ^ 2) : ℂ))) *
            ∑ eq ∈ qsDivisors q,
              (qsMu eq : ℂ) *
              ∑ k ∈ Finset.range (Nat.log 2 ⌊κ⌋₊ + 1),
                ∑ l ∈ Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1),
                  ∑ r ∈ Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1),
                    ∑ ec ∈ (qsDivisors c).filter (fun ec =>
                        (2 ^ l : ℝ) ≤ qsN ec ∧ qsN ec < 2 ^ (l + 1)),
                        ∑ ed ∈ (qsDivisors d).filter (fun ed =>
                          (2 ^ r : ℝ) ≤ qsN ed ∧ qsN ed < 2 ^ (r + 1)),
                          ∑ a ∈ (qsSqfUpTo κ q).filter (fun a =>
                            (2 ^ k : ℝ) ≤ qsN a ∧ qsN a < 2 ^ (k + 1)),
                            (qsPairChar F c d).idealValue a * (qsMu (ec * ed) : ℂ) *
                            (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0) :=
        hExpanded
      _ = (qsResidueZero K (fun y => (W (y ^ 2) : ℂ))) *
            ∑ eq ∈ qsDivisors q,
              (qsMu eq : ℂ) *
              ∑ k ∈ Finset.range (Nat.log 2 ⌊κ⌋₊ + 1),
                ∑ l ∈ Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1),
                  ∑ r ∈ Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1),
                    qsC3ResidueShellPairKernel F q eq κ Λ M k l r c d := by
        congr 1
        apply Finset.sum_congr rfl
        intro eq heq
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        apply Finset.sum_congr rfl
        intro l hl
        apply Finset.sum_congr rfl
        intro r hr
        let rowShell := (qsSqfUpTo κ q).filter (fun a =>
          (2 ^ k : ℝ) ≤ qsN a ∧ qsN a < 2 ^ (k + 1))
        let p₁ : Ideal (𝓞 K) → Prop := fun e =>
          (2 ^ l : ℝ) ≤ qsN e ∧ qsN e < 2 ^ (l + 1)
        let p₂ : Ideal (𝓞 K) → Prop := fun e =>
          (2 ^ r : ℝ) ≤ qsN e ∧ qsN e < 2 ^ (r + 1)
        have hrowShell : ∀ a ∈ rowShell, a ∈ qsSqfUpTo κ q := by
          intro a ha
          exact (Finset.mem_filter.mp ha).1
        have hrowrewrite := qs_c3_res_shell_row_rewrite F hrf q hqS hbad
          c d eq κ Λ M rowShell p₁ p₂ hc'.1 hd'.1 hcd hc'.2.1 hd'.2.1 hrowShell
        simpa [qsC3ResidueShellPairKernel, rowShell, p₁, p₂] using hrowrewrite.symm
  have hPair :
      qsPairSum cols z (qsOrigKernel (qsInnerRes K) F W M κ Λ q) =
        qsPairSum cols z (fun c d =>
          (qsResidueZero K (fun y => (W (y ^ 2) : ℂ))) *
            ∑ eq ∈ qsDivisors q,
              (qsMu eq : ℂ) *
                ∑ k ∈ Finset.range (Nat.log 2 ⌊κ⌋₊ + 1),
                  ∑ l ∈ Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1),
                    ∑ r ∈ Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1),
                      qsC3ResidueShellPairKernel F q eq κ Λ M k l r c d) := by
    unfold qsPairSum
    apply Finset.sum_congr rfl
    intro c hc
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hcd : IsCoprime c d
    · simp only [if_pos hcd]
      rw [hker c hc d hd hcd]
    · simp [hcd]
  rw [hPair]
  rw [qs_c2b_pairSum_const_mul cols z (qsResidueZero K (fun y => (W (y ^ 2) : ℂ)))]
  congr 1
  rw [qs_c3_pairSum_sum]
  apply Finset.sum_congr rfl
  intro eq heq
  rw [qs_c2b_pairSum_const_mul cols z (qsMu eq : ℂ)]
  congr 1
  rw [qs_c3_pairSum_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [qs_c3_pairSum_sum]
  apply Finset.sum_congr rfl
  intro l hl
  exact qs_c3_pairSum_sum cols z
    (Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1))
    (fun r => qsC3ResidueShellPairKernel F q eq κ Λ M k l r)

theorem qs_c3_residue_shell_arith (M n κ B D₁ D₂ Λ α : ℝ)
    (hM : 0 < M) (hn : 1 ≤ n) (hB : 1 ≤ B)
    (hBκ : B ≤ κ) (hκM : 2 * κ ≤ M)
    (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hΛ : 1 ≤ Λ)
    (hD : D₁ * D₂ ≤ Λ * Real.sqrt (M / B)) :
    Real.sqrt (D₁ * D₂) *
        (n / Real.sqrt (D₁ * D₂) +
          Real.sqrt n * B ^ (α / 2) * (1 / Real.sqrt D₁ + 1 / Real.sqrt D₂) + B ^ α) ≤
      4 * Real.sqrt Λ * (n + B ^ α * Real.sqrt (M / B)) := by
  have hBpos : 0 < B := by linarith
  have hD₁pos : 0 < D₁ := by linarith
  have hD₂pos : 0 < D₂ := by linarith
  have hDpos : 0 < D₁ * D₂ := mul_pos hD₁pos hD₂pos
  have hDroot : 0 < Real.sqrt (D₁ * D₂) := Real.sqrt_pos.2 hDpos
  have hD₁root : 0 < Real.sqrt D₁ := Real.sqrt_pos.2 hD₁pos
  have hD₂root : 0 < Real.sqrt D₂ := Real.sqrt_pos.2 hD₂pos
  have h2B : 2 * B ≤ M := by
    exact (mul_le_mul_of_nonneg_left hBκ (by norm_num)).trans hκM
  have hMB : 1 ≤ M / B := (one_le_div₀ hBpos).2 (by nlinarith)
  have hrootMB : 1 ≤ Real.sqrt (M / B) := (Real.one_le_sqrt).2 hMB
  have hrootMul : Real.sqrt (D₁ * D₂) = Real.sqrt D₁ * Real.sqrt D₂ :=
    Real.sqrt_mul hD₁pos.le D₂
  have hD₁factor : Real.sqrt (D₁ * D₂) / Real.sqrt D₁ = Real.sqrt D₂ := by
    rw [hrootMul]
    field_simp [hD₁root.ne']
  have hD₂factor : Real.sqrt (D₁ * D₂) / Real.sqrt D₂ = Real.sqrt D₁ := by
    rw [hrootMul]
    field_simp [hD₂root.ne']
  let H : ℝ := B ^ α * Real.sqrt (M / B)
  let T₁ : ℝ := Real.sqrt n * B ^ (α / 2) * Real.sqrt D₂
  let T₂ : ℝ := Real.sqrt n * B ^ (α / 2) * Real.sqrt D₁
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hT₁ : 0 ≤ T₁ := by dsimp [T₁]; positivity
  have hT₂ : 0 ≤ T₂ := by dsimp [T₂]; positivity
  have hBpow : (B ^ (α / 2)) ^ 2 = B ^ α := by
    calc
      (B ^ (α / 2)) ^ 2 = (B ^ (α / 2)) ^ (2 : ℝ) := by
        exact (Real.rpow_natCast (B ^ (α / 2)) 2).symm
      _ = B ^ ((α / 2) * 2) := (Real.rpow_mul hBpos.le (α / 2) 2).symm
      _ = B ^ α := by congr 1 <;> ring
  have hT₁sq : T₁ ^ 2 = n * B ^ α * D₂ := by
    dsimp [T₁]
    calc
      _ = (Real.sqrt n) ^ 2 * (B ^ (α / 2)) ^ 2 * (Real.sqrt D₂) ^ 2 := by ring
      _ = n * B ^ α * D₂ := by
        rw [Real.sq_sqrt (by positivity : 0 ≤ n), hBpow,
          Real.sq_sqrt hD₂pos.le]
  have hT₂sq : T₂ ^ 2 = n * B ^ α * D₁ := by
    dsimp [T₂]
    calc
      _ = (Real.sqrt n) ^ 2 * (B ^ (α / 2)) ^ 2 * (Real.sqrt D₁) ^ 2 := by ring
      _ = n * B ^ α * D₁ := by
        rw [Real.sq_sqrt (by positivity : 0 ≤ n), hBpow,
          Real.sq_sqrt hD₁pos.le]
  have hD₁le : D₁ ≤ D₁ * D₂ := by
    have := mul_le_mul_of_nonneg_left hD₂ (le_of_lt hD₁pos)
    nlinarith
  have hD₂le : D₂ ≤ D₁ * D₂ := by
    have := mul_le_mul_of_nonneg_right hD₁ (le_of_lt hD₂pos)
    nlinarith
  have hD₁upper : D₁ ≤ Λ * Real.sqrt (M / B) := hD₁le.trans hD
  have hD₂upper : D₂ ≤ Λ * Real.sqrt (M / B) := hD₂le.trans hD
  have hT₁boundSq : T₁ ^ 2 ≤ (Real.sqrt Λ * (n + H)) ^ 2 := by
    have hcross : T₁ ^ 2 ≤ Λ * (n * H) := by
      dsimp [H] at hD₂upper ⊢
      calc
        T₁ ^ 2 = n * B ^ α * D₂ := hT₁sq
        _ ≤ n * B ^ α * (Λ * Real.sqrt (M / B)) :=
          mul_le_mul_of_nonneg_left hD₂upper (by positivity)
        _ = Λ * (n * H) := by ring
    have hYoung : n * H ≤ (n + H) ^ 2 := by nlinarith [sq_nonneg (n - H)]
    calc
      T₁ ^ 2 ≤ Λ * (n * H) := hcross
      _ ≤ Λ * (n + H) ^ 2 := mul_le_mul_of_nonneg_left hYoung (by linarith)
      _ = (Real.sqrt Λ * (n + H)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ Λ)]
  have hT₂boundSq : T₂ ^ 2 ≤ (Real.sqrt Λ * (n + H)) ^ 2 := by
    have hcross : T₂ ^ 2 ≤ Λ * (n * H) := by
      dsimp [H] at hD₁upper ⊢
      calc
        T₂ ^ 2 = n * B ^ α * D₁ := hT₂sq
        _ ≤ n * B ^ α * (Λ * Real.sqrt (M / B)) :=
          mul_le_mul_of_nonneg_left hD₁upper (by positivity)
        _ = Λ * (n * H) := by ring
    have hYoung : n * H ≤ (n + H) ^ 2 := by nlinarith [sq_nonneg (n - H)]
    calc
      T₂ ^ 2 ≤ Λ * (n * H) := hcross
      _ ≤ Λ * (n + H) ^ 2 := mul_le_mul_of_nonneg_left hYoung (by linarith)
      _ = (Real.sqrt Λ * (n + H)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ Λ)]
  have hA : 0 ≤ Real.sqrt Λ * (n + H) := by positivity
  have hT₁bound : T₁ ≤ Real.sqrt Λ * (n + H) :=
    (sq_le_sq₀ hT₁ hA).mp hT₁boundSq
  have hT₂bound : T₂ ≤ Real.sqrt Λ * (n + H) :=
    (sq_le_sq₀ hT₂ hA).mp hT₂boundSq
  have hLastSq : (B ^ α * Real.sqrt (D₁ * D₂)) ^ 2 ≤
      (Real.sqrt Λ * H) ^ 2 := by
    have hsqrtMB : Real.sqrt (M / B) ≤ M / B :=
      (Real.sqrt_le_self_iff).2 (Or.inr hMB)
    have hDupper' : D₁ * D₂ ≤ Λ * (M / B) := by
      exact hD.trans (mul_le_mul_of_nonneg_left hsqrtMB (by linarith))
    have hHsq : H ^ 2 = (B ^ α) ^ 2 * (M / B) := by
      dsimp [H]
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ M / B)]
    calc
      (B ^ α * Real.sqrt (D₁ * D₂)) ^ 2 = (B ^ α) ^ 2 * (D₁ * D₂) := by
        rw [mul_pow, Real.sq_sqrt hDpos.le]
      _ ≤ (B ^ α) ^ 2 * (Λ * (M / B)) :=
        mul_le_mul_of_nonneg_left hDupper' (sq_nonneg _)
      _ = (Real.sqrt Λ * H) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ Λ), hHsq]
        ring
  have hLast : B ^ α * Real.sqrt (D₁ * D₂) ≤ Real.sqrt Λ * H :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hLastSq
  have hfirst : Real.sqrt (D₁ * D₂) * (n / Real.sqrt (D₁ * D₂)) = n := by
    field_simp [hDroot.ne']
  have hcrossTerms :
      Real.sqrt (D₁ * D₂) *
          (Real.sqrt n * B ^ (α / 2) *
            (1 / Real.sqrt D₁ + 1 / Real.sqrt D₂)) = T₁ + T₂ := by
    let X₀ : ℝ := Real.sqrt n * B ^ (α / 2)
    have hterm₁ : Real.sqrt (D₁ * D₂) * (X₀ / Real.sqrt D₁) = T₁ := by
      dsimp [X₀, T₁]
      calc
        _ = Real.sqrt n * B ^ (α / 2) *
              (Real.sqrt (D₁ * D₂) / Real.sqrt D₁) := by ring
        _ = _ := by rw [hD₁factor]
    have hterm₂ : Real.sqrt (D₁ * D₂) * (X₀ / Real.sqrt D₂) = T₂ := by
      dsimp [X₀, T₂]
      calc
        _ = Real.sqrt n * B ^ (α / 2) *
              (Real.sqrt (D₁ * D₂) / Real.sqrt D₂) := by ring
        _ = _ := by rw [hD₂factor]
    calc
      _ = Real.sqrt (D₁ * D₂) *
            (X₀ / Real.sqrt D₁ + X₀ / Real.sqrt D₂) := by
              dsimp [X₀]
              congr 1 <;> ring
      _ = Real.sqrt (D₁ * D₂) * (X₀ / Real.sqrt D₁) +
            Real.sqrt (D₁ * D₂) * (X₀ / Real.sqrt D₂) := by rw [mul_add]
      _ = T₁ + T₂ := by rw [hterm₁, hterm₂]
  have hmain :
      Real.sqrt (D₁ * D₂) *
          (n / Real.sqrt (D₁ * D₂) +
            Real.sqrt n * B ^ (α / 2) * (1 / Real.sqrt D₁ + 1 / Real.sqrt D₂) + B ^ α) =
        n + T₁ + T₂ + B ^ α * Real.sqrt (D₁ * D₂) := by
    calc
      _ = Real.sqrt (D₁ * D₂) * (n / Real.sqrt (D₁ * D₂)) +
            Real.sqrt (D₁ * D₂) *
              (Real.sqrt n * B ^ (α / 2) *
                (1 / Real.sqrt D₁ + 1 / Real.sqrt D₂)) +
            Real.sqrt (D₁ * D₂) * B ^ α := by ring
      _ = n + T₁ + T₂ + B ^ α * Real.sqrt (D₁ * D₂) := by
        rw [hfirst, hcrossTerms]
        ring
  have hYoungB : 1 ≤ Real.sqrt Λ := (Real.one_le_sqrt).2 hΛ
  have hTotal : n + T₁ + T₂ + B ^ α * Real.sqrt (D₁ * D₂) ≤
      4 * Real.sqrt Λ * (n + H) := by
    have h₁ := hT₁bound
    have h₂ := hT₂bound
    have h₃ := hLast
    have hN : n ≤ Real.sqrt Λ * (n + H) := by nlinarith [hA, hYoungB]
    nlinarith
  calc
    _ = n + T₁ + T₂ + B ^ α * Real.sqrt (D₁ * D₂) := hmain
    _ ≤ 4 * Real.sqrt Λ * (n + H) := hTotal



end ArtinPrimitiveRoots.Proofs.qs_c_p

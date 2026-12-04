import ArtinPrimitiveRoots.Proofs.qs_c_p.C3HelpersPart008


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

theorem qs_c3_orig_residue_shell_aggregate {K : Type} [Field K] [NumberField K]
    [IsTotallyComplex K] {m : ClassFieldTheory.RayClassModulus K}
    {qS : Ideal (𝓞 K)} (F : QSFamily m qS) (W : ℝ → ℝ)
    (hrf : ∀ g h, F.rayFactor g h = 1) (hqS : qS ≠ ⊥)
    (α ε : ℝ) (hε : 0 < ε) (hα : 1 < α) (hexp : QSHasExponent F α)
    :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M n κ Λ : ℝ), 0 < M → 1 ≤ n → 1 ≤ κ → 2 * κ ≤ M → 1 ≤ Λ →
        ∀ (q : Ideal (𝓞 K)) (cols : Finset (Ideal (𝓞 K)))
          (z : Ideal (𝓞 K) → ℂ), QSBlockCols m qS q n cols →
          ‖qsPairSum cols z (qsOrigKernel (qsInnerRes K) F W M κ Λ q)‖ ≤
            ‖qsResidueZero K (fun y => (W (y ^ 2) : ℂ))‖ *
              (qsDivisors q).card *
              (Finset.range (Nat.log 2 ⌊κ⌋₊ + 1)).card *
              (Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1)).card ^ 2 *
              C * (M * n) ^ (2 * ε) * 4 * Real.sqrt Λ *
                (n + Real.sqrt M * κ ^ (α - 1 / 2)) *
                ∑ c ∈ cols, ‖z c‖ ^ 2 := by
  classical
  obtain ⟨C₂, hC₂, hShell⟩ :=
    qs_c3_residue_shell_bound F hrf hqS α ε hε hα hexp
  refine ⟨C₂, hC₂, ?_⟩
  intro M n κ Λ hM hn hκ hκM hΛ q cols z hblock
  let S₀ := qsDivisors q
  let S₁ := Finset.range (Nat.log 2 ⌊κ⌋₊ + 1)
  let S₂ := Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1)
  let S₃ := Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1)
  let X : ℝ := M * n
  let E : ℝ := ∑ c ∈ cols, ‖z c‖ ^ 2
  let A : ℝ := C₂ * X ^ (2 * ε) * 4 * Real.sqrt Λ *
    (n + Real.sqrt M * κ ^ (α - 1 / 2)) * E
  have hX1 : 1 ≤ X := by dsimp [X]; nlinarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hκM' : κ ≤ M := by linarith
  have hterm : ∀ eq ∈ S₀, ∀ k ∈ S₁, ∀ l ∈ S₂, ∀ r ∈ S₃,
      ‖(qsMu eq : ℂ) * qsPairSum cols z
          (qsC3ResidueShellPairKernel F q eq κ Λ M k l r)‖ ≤ A := by
    intro eq heq k hk l hl r hr
    have hmu : ‖(qsMu eq : ℂ)‖ ≤ 1 := QSC2.norm_qsMu_le eq
    have hBnd := hShell M n κ Λ hM hn hκ hκM hΛ q cols z hblock eq heq k l r hk hl hr
    let B : ℝ := 2 ^ k
    have hB1 : 1 ≤ B := by dsimp [B]; exact one_le_pow₀ (by norm_num)
    have hBκ : B ≤ κ := by dsimp [B]; exact qs_c3_shell_scale_le κ hκ k hk
    have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
    have hBn : n * B ≤ X := by
      dsimp [X]
      calc
        n * B ≤ n * κ := mul_le_mul_of_nonneg_left hBκ (by linarith)
        _ ≤ M * n := by nlinarith
    have hpow : (n * B) ^ (2 * ε) ≤ X ^ (2 * ε) :=
      Real.rpow_le_rpow (by positivity) hBn (by positivity)
    have hscale := qs_c3_residue_scale_mono M B κ α hM hBpos hBκ hα
    have hshape : n + B ^ α * Real.sqrt (M / B) ≤
        n + Real.sqrt M * κ ^ (α - 1 / 2) := by linarith
    have hEnergy : ∑ c ∈ cols, ‖z c‖ ^ 2 = E := rfl
    calc
      _ ≤ ‖(qsMu eq : ℂ)‖ *
          ‖qsPairSum cols z (qsC3ResidueShellPairKernel F q eq κ Λ M k l r)‖ := norm_mul_le _ _
      _ ≤ 1 * (C₂ * (n * B) ^ (2 * ε) * 4 * Real.sqrt Λ *
          (n + B ^ α * Real.sqrt (M / B)) * E) := by gcongr
      _ ≤ A := by
        dsimp [A, X]
        have hprod : (n * B) ^ (2 * ε) *
            (n + B ^ α * Real.sqrt (M / B)) ≤
            (M * n) ^ (2 * ε) * (n + Real.sqrt M * κ ^ (α - 1 / 2)) :=
          mul_le_mul hpow hshape (by positivity) (by positivity)
        have hcoef : 0 ≤ C₂ * 4 * Real.sqrt Λ * E := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hprod hcoef]
  have hsum := qs_c3_norm_sum4_bound S₀ S₁ S₂ S₃
    (fun eq k l r => (qsMu eq : ℂ) * qsPairSum cols z
      (qsC3ResidueShellPairKernel F q eq κ Λ M k l r)) A hterm
  have hExpand := qs_c3_orig_res_pairShell_expand F W hrf hqS M κ Λ n q cols z
    hblock hM (by linarith)
  have hdist :
      (∑ eq ∈ S₀, (qsMu eq : ℂ) *
        ∑ k ∈ S₁, ∑ l ∈ S₂, ∑ r ∈ S₃,
          qsPairSum cols z (qsC3ResidueShellPairKernel F q eq κ Λ M k l r)) =
      ∑ eq ∈ S₀, ∑ k ∈ S₁, ∑ l ∈ S₂, ∑ r ∈ S₃,
        (qsMu eq : ℂ) * qsPairSum cols z
          (qsC3ResidueShellPairKernel F q eq κ Λ M k l r) := by
    apply Finset.sum_congr rfl
    intro eq heq
    simp_rw [Finset.mul_sum]
  have hnorm :
      ‖∑ eq ∈ S₀, (qsMu eq : ℂ) *
        ∑ k ∈ S₁, ∑ l ∈ S₂, ∑ r ∈ S₃,
          qsPairSum cols z (qsC3ResidueShellPairKernel F q eq κ Λ M k l r)‖ ≤
      (S₀.card : ℝ) * (S₁.card : ℝ) * (S₂.card : ℝ) * (S₃.card : ℝ) * A := by
    rw [hdist]
    exact hsum
  rw [hExpand]
  calc
    _ = ‖qsResidueZero K (fun y => (W (y ^ 2) : ℂ))‖ *
          ‖∑ eq ∈ S₀, (qsMu eq : ℂ) *
            ∑ k ∈ S₁, ∑ l ∈ S₂, ∑ r ∈ S₃,
              qsPairSum cols z (qsC3ResidueShellPairKernel F q eq κ Λ M k l r)‖ := by
        rw [norm_mul]
    _ ≤ ‖qsResidueZero K (fun y => (W (y ^ 2) : ℂ))‖ *
          ((S₀.card : ℝ) * (S₁.card : ℝ) * (S₂.card : ℝ) * (S₃.card : ℝ) * A) :=
        mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = _ := by dsimp [A, E, S₀, S₁, S₂, S₃, X]; ring

theorem qs_c3_orig_residue_C3a_bound {K : Type} [Field K] [NumberField K]
    [IsTotallyComplex K] {m : ClassFieldTheory.RayClassModulus K}
    {qS : Ideal (𝓞 K)} (F : QSFamily m qS)
    (hrf : ∀ g h, F.rayFactor g h = 1) (hqS : qS ≠ ⊥)
    (W : ℝ → ℝ) (hW : IsCapWeight W)
    (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2) (hexp : QSHasExponent F α)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (M n κ : ℝ) (q : Ideal (𝓞 K)) (cols : Finset (Ideal (𝓞 K)))
          (z : Ideal (𝓞 K) → ℂ),
          1 ≤ n → 1 ≤ κ → 2 * κ ≤ M → QSBlockCols m qS q n cols →
          ‖qsPairSum cols z (qsOrigKernel (qsInnerRes K) F W M κ ((M * n) ^ η) q)‖ ≤
            C * qsN q ^ 8 * (M * n) ^ δ * qsBlockShape M n κ α *
              ∑ c ∈ cols, ‖z c‖ ^ 2 := by
  classical
  let ε : ℝ := δ / 8
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨Cshell, hCshell, hAggregate⟩ :=
    qs_c3_orig_residue_shell_aggregate F W hrf hqS α ε hε hα1 hexp
  obtain ⟨Cdiv, hCdiv, hDiv⟩ := qs_divisor_bound_M1 (K := K) (1 : ℝ) (by norm_num)
  obtain ⟨Ccount, hCcount, hCount⟩ := qs_c3_shell_count_cube (δ / 2) (by positivity)
  refine ⟨δ / 4, by positivity, ?_⟩
  intro η hη hη₀
  let R₀ : ℂ := qsResidueZero K (fun y => (W (y ^ 2) : ℂ))
  let C : ℝ := 1 + ‖R₀‖ * Cdiv * Ccount * Cshell * 4
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro M n κ q cols z hn hκ hκM hblock
  rcases hblock with ⟨hq, hbad, hcol, hclass⟩
  have hq0 : q ≠ ⊥ := hq.ne_zero
  have hqN : 1 ≤ qsN q := by
    dsimp [qsN]
    have hnat : 1 ≤ Ideal.absNorm q := Nat.one_le_iff_ne_zero.mpr (by
      intro hzero
      exact hq0 (Ideal.absNorm_eq_zero_iff.mp hzero))
    exact_mod_cast hnat
  have hM : 0 < M := by linarith
  let X : ℝ := M * n
  have hX2 : 2 ≤ X := by dsimp [X]; nlinarith
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := le_trans (by norm_num) hX2
  let Λ : ℝ := X ^ η
  have hΛ : 1 ≤ Λ := by dsimp [Λ]; exact Real.one_le_rpow hX1 hη.le
  have hκX : κ ≤ X := by
    have hκM' : κ ≤ M := by linarith
    dsimp [X]
    nlinarith
  have h2nX : 2 * n ≤ X := by
    have hM2 : 2 ≤ M := by nlinarith
    dsimp [X]
    nlinarith
  have hfloorκ : ⌊κ⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono hκX
  have hfloor2n : ⌊2 * n⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono h2nX
  have hlogκ : Nat.log 2 ⌊κ⌋₊ ≤ Nat.log 2 ⌊X⌋₊ := Nat.log_mono_right hfloorκ
  have hlog2n : Nat.log 2 ⌊2 * n⌋₊ ≤ Nat.log 2 ⌊X⌋₊ := Nat.log_mono_right hfloor2n
  have hcardκ :
      ((Finset.range (Nat.log 2 ⌊κ⌋₊ + 1)).card : ℝ) ≤
        (Nat.log 2 ⌊X⌋₊ + 1 : ℝ) := by
    have hnat : (Finset.range (Nat.log 2 ⌊κ⌋₊ + 1)).card ≤ Nat.log 2 ⌊X⌋₊ + 1 := by
      simp only [Finset.card_range]
      omega
    exact_mod_cast hnat
  have hcard2n :
      ((Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1)).card : ℝ) ≤
        (Nat.log 2 ⌊X⌋₊ + 1 : ℝ) := by
    have hnat : (Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1)).card ≤ Nat.log 2 ⌊X⌋₊ + 1 := by
      simp only [Finset.card_range]
      omega
    exact_mod_cast hnat
  have hcardShells :
      ((Finset.range (Nat.log 2 ⌊κ⌋₊ + 1)).card : ℝ) *
        ((Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1)).card : ℝ) ^ 2 ≤
        Ccount * X ^ (δ / 2) := by
    have hprod :
        ((Finset.range (Nat.log 2 ⌊κ⌋₊ + 1)).card : ℝ) *
          ((Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1)).card : ℝ) ^ 2 ≤
          (Nat.log 2 ⌊X⌋₊ + 1 : ℝ) ^ 3 := by
      calc
        _ ≤ (Nat.log 2 ⌊X⌋₊ + 1 : ℝ) *
              (Nat.log 2 ⌊X⌋₊ + 1 : ℝ) ^ 2 := by gcongr
        _ = (Nat.log 2 ⌊X⌋₊ + 1 : ℝ) ^ 3 := by ring
    have hcount : (Nat.log 2 ⌊X⌋₊ + 1 : ℝ) ^ 3 ≤ Ccount * X ^ (δ / 2) := by
      have htmp := hCount X hX2
      norm_num at htmp
      exact htmp
    exact hprod.trans hcount
  have hqdiv : ((qsDivisors q).card : ℝ) ≤ Cdiv * qsN q := by
    have h := hDiv q hq0
    simpa [qsN, Real.rpow_one] using h
  have hqpow : qsN q ≤ qsN q ^ 8 := by
    calc
      qsN q = qsN q * 1 := by ring
      _ ≤ qsN q * qsN q ^ 7 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hqN) (by positivity)
      _ = qsN q ^ (7 + 1) := by
        calc
          qsN q * qsN q ^ 7 = qsN q ^ 7 * qsN q := by ring
          _ = qsN q ^ (7 + 1) := (pow_succ (qsN q) 7).symm
      _ = qsN q ^ 8 := by norm_num
  have hrootEq : Real.sqrt Λ = X ^ (η / 2) := by
    dsimp [Λ]
    rw [Real.sqrt_eq_rpow]
    calc
      (X ^ η) ^ (1 / 2 : ℝ) = X ^ (η * (1 / 2 : ℝ)) :=
        (Real.rpow_mul hXpos.le η (1 / 2 : ℝ)).symm
      _ = X ^ (η / 2) := by congr 1 <;> ring
  have hroot : Real.sqrt Λ ≤ X ^ (δ / 8) := by
    rw [hrootEq]
    apply Real.rpow_le_rpow_of_exponent_le hX1
    linarith
  have hpowEq : X ^ (δ / 4) * X ^ (δ / 2) * X ^ (δ / 8) = X ^ (7 * δ / 8) := by
    rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
    congr 1 <;> ring
  have hpowLe : X ^ (7 * δ / 8) ≤ X ^ δ := by
    apply Real.rpow_le_rpow_of_exponent_le hX1
    linarith
  have hshape : n + Real.sqrt M * κ ^ (α - 1 / 2) ≤ qsBlockShape M n κ α := by
    dsimp [qsBlockShape]
    have hMnonneg : 0 ≤ M := hM.le
    have hκnonneg : 0 ≤ κ := by linarith
    have hterm : 0 ≤ n * Real.sqrt (M / κ) := by positivity
    linarith
  have hεpow : 2 * ε = δ / 4 := by dsimp [ε]; ring
  have hεpow' : ε * 2 = δ / 4 := by
    calc
      ε * 2 = 2 * ε := by ring
      _ = δ / 4 := hεpow
  have hAggregateRaw := hAggregate M n κ Λ hM hn hκ hκM hΛ q cols z
    ⟨hq, hbad, hcol, hclass⟩
  have hAggregate :
      ‖qsPairSum cols z (qsOrigKernel (qsInnerRes K) F W M κ Λ q)‖ ≤
        ‖R₀‖ * (qsDivisors q).card *
          (Finset.range (Nat.log 2 ⌊κ⌋₊ + 1)).card *
          (Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1)).card ^ 2 *
          Cshell * X ^ (δ / 4) * 4 * Real.sqrt Λ *
          (n + Real.sqrt M * κ ^ (α - 1 / 2)) *
          ∑ c ∈ cols, ‖z c‖ ^ 2 := by
    simpa [hεpow, hεpow', R₀, X] using hAggregateRaw
  have hCmain : ‖R₀‖ * Cdiv * Ccount * Cshell * 4 ≤ C := by
    dsimp [C]
    have hnonneg : 0 ≤ ‖R₀‖ * Cdiv * Ccount * Cshell * 4 := by positivity
    linarith
  have hcards : ((qsDivisors q).card : ℝ) *
        ((Finset.range (Nat.log 2 ⌊κ⌋₊ + 1)).card : ℝ) *
        ((Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1)).card : ℝ) ^ 2 ≤
      (Cdiv * qsN q) * (Ccount * X ^ (δ / 2)) := by
    calc
      _ ≤ (Cdiv * qsN q) *
            ((Finset.range (Nat.log 2 ⌊κ⌋₊ + 1)).card : ℝ) *
            ((Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1)).card : ℝ) ^ 2 := by
          gcongr
      _ = (Cdiv * qsN q) *
            (((Finset.range (Nat.log 2 ⌊κ⌋₊ + 1)).card : ℝ) *
              ((Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1)).card : ℝ) ^ 2) := by ac_rfl
      _ ≤ (Cdiv * qsN q) * (Ccount * X ^ (δ / 2)) := by
          have hfac : 0 ≤ Cdiv * qsN q := by positivity
          exact mul_le_mul_of_nonneg_left hcardShells hfac
  have hrest : 0 ≤ Cshell * X ^ (δ / 4) * 4 * Real.sqrt Λ *
      (n + Real.sqrt M * κ ^ (α - 1 / 2)) * ∑ c ∈ cols, ‖z c‖ ^ 2 := by positivity
  let C₀ : ℝ := ‖R₀‖ * Cdiv * Ccount * Cshell * 4
  have hRegroup :
      ‖R₀‖ * (Cdiv * qsN q) * (Ccount * X ^ (δ / 2)) *
        Cshell * X ^ (δ / 4) * 4 * Real.sqrt Λ =
      C₀ * qsN q * (X ^ (δ / 4) * X ^ (δ / 2) * Real.sqrt Λ) := by
    dsimp [C₀]
    ring
  have hCmain : C₀ ≤ C := by
    dsimp [C₀, C]
    linarith
  have hReduce :
      ‖qsPairSum cols z (qsOrigKernel (qsInnerRes K) F W M κ Λ q)‖ ≤
        C₀ * qsN q * (X ^ (δ / 4) * X ^ (δ / 2) * Real.sqrt Λ) *
          (n + Real.sqrt M * κ ^ (α - 1 / 2)) *
          ∑ c ∈ cols, ‖z c‖ ^ 2 := by
    calc
      _ ≤ ‖R₀‖ * (qsDivisors q).card *
            (Finset.range (Nat.log 2 ⌊κ⌋₊ + 1)).card *
            (Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1)).card ^ 2 *
            Cshell * X ^ (δ / 4) * 4 * Real.sqrt Λ *
            (n + Real.sqrt M * κ ^ (α - 1 / 2)) *
            ∑ c ∈ cols, ‖z c‖ ^ 2 := hAggregate
      _ ≤ ‖R₀‖ * (Cdiv * qsN q) *
            (Ccount * X ^ (δ / 2)) * Cshell * X ^ (δ / 4) * 4 * Real.sqrt Λ *
            (n + Real.sqrt M * κ ^ (α - 1 / 2)) *
            ∑ c ∈ cols, ‖z c‖ ^ 2 := by
        calc
          _ = ‖R₀‖ * (((qsDivisors q).card : ℝ) *
                ((Finset.range (Nat.log 2 ⌊κ⌋₊ + 1)).card : ℝ) *
                ((Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1)).card : ℝ) ^ 2) *
                (Cshell * X ^ (δ / 4) * 4 * Real.sqrt Λ *
                  (n + Real.sqrt M * κ ^ (α - 1 / 2)) *
                  ∑ c ∈ cols, ‖z c‖ ^ 2) := by ac_rfl
          _ ≤ ‖R₀‖ * ((Cdiv * qsN q) * (Ccount * X ^ (δ / 2))) *
                (Cshell * X ^ (δ / 4) * 4 * Real.sqrt Λ *
                  (n + Real.sqrt M * κ ^ (α - 1 / 2)) *
                  ∑ c ∈ cols, ‖z c‖ ^ 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcards (norm_nonneg _)) hrest
          _ = ‖R₀‖ * (Cdiv * qsN q) * (Ccount * X ^ (δ / 2)) *
                Cshell * X ^ (δ / 4) * 4 * Real.sqrt Λ *
                (n + Real.sqrt M * κ ^ (α - 1 / 2)) *
                ∑ c ∈ cols, ‖z c‖ ^ 2 := by ac_rfl
      _ = (‖R₀‖ * (Cdiv * qsN q) * (Ccount * X ^ (δ / 2)) *
            Cshell * X ^ (δ / 4) * 4 * Real.sqrt Λ) *
            ((n + Real.sqrt M * κ ^ (α - 1 / 2)) *
              ∑ c ∈ cols, ‖z c‖ ^ 2) := by ac_rfl
      _ = (C₀ * qsN q * (X ^ (δ / 4) * X ^ (δ / 2) * Real.sqrt Λ)) *
            ((n + Real.sqrt M * κ ^ (α - 1 / 2)) *
              ∑ c ∈ cols, ‖z c‖ ^ 2) := by rw [hRegroup]
      _ = C₀ * qsN q * (X ^ (δ / 4) * X ^ (δ / 2) * Real.sqrt Λ) *
            (n + Real.sqrt M * κ ^ (α - 1 / 2)) *
            ∑ c ∈ cols, ‖z c‖ ^ 2 := by ac_rfl
  have hpower : X ^ (δ / 4) * X ^ (δ / 2) * Real.sqrt Λ ≤ X ^ δ := by
    calc
      _ ≤ X ^ (δ / 4) * X ^ (δ / 2) * X ^ (δ / 8) := by gcongr
      _ = X ^ (7 * δ / 8) := by rw [hpowEq]
      _ ≤ X ^ δ := hpowLe
  have hP : 0 ≤ X ^ (δ / 4) * X ^ (δ / 2) * Real.sqrt Λ := by positivity
  have hmix : C₀ * qsN q * (X ^ (δ / 4) * X ^ (δ / 2) * Real.sqrt Λ) ≤
      C * qsN q ^ 8 * X ^ δ := by
    calc
      _ = C₀ * (qsN q * (X ^ (δ / 4) * X ^ (δ / 2) * Real.sqrt Λ)) := by ac_rfl
      _ ≤ C₀ * (qsN q ^ 8 * (X ^ (δ / 4) * X ^ (δ / 2) * Real.sqrt Λ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hqpow hP) (by positivity)
      _ ≤ C * (qsN q ^ 8 * (X ^ (δ / 4) * X ^ (δ / 2) * Real.sqrt Λ)) :=
        mul_le_mul_of_nonneg_right hCmain (by positivity)
      _ ≤ C * (qsN q ^ 8 * X ^ δ) := by
        have hqpower : qsN q ^ 8 *
            (X ^ (δ / 4) * X ^ (δ / 2) * Real.sqrt Λ) ≤ qsN q ^ 8 * X ^ δ :=
          mul_le_mul_of_nonneg_left hpower (by positivity)
        exact mul_le_mul_of_nonneg_left hqpower (by positivity)
      _ = C * qsN q ^ 8 * X ^ δ := by ring
  have henergy : 0 ≤ ∑ c ∈ cols, ‖z c‖ ^ 2 := by positivity
  calc
    _ ≤ C₀ * qsN q * (X ^ (δ / 4) * X ^ (δ / 2) * Real.sqrt Λ) *
          (n + Real.sqrt M * κ ^ (α - 1 / 2)) *
          ∑ c ∈ cols, ‖z c‖ ^ 2 := hReduce
    _ = (C₀ * qsN q * (X ^ (δ / 4) * X ^ (δ / 2) * Real.sqrt Λ)) *
          ((n + Real.sqrt M * κ ^ (α - 1 / 2)) *
            ∑ c ∈ cols, ‖z c‖ ^ 2) := by ac_rfl
    _ ≤ (C * qsN q ^ 8 * X ^ δ) *
          ((n + Real.sqrt M * κ ^ (α - 1 / 2)) *
            ∑ c ∈ cols, ‖z c‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hmix (by positivity)
    _ ≤ (C * qsN q ^ 8 * X ^ δ) *
          (qsBlockShape M n κ α * ∑ c ∈ cols, ‖z c‖ ^ 2) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hshape henergy) (by positivity)
    _ = C * qsN q ^ 8 * X ^ δ * qsBlockShape M n κ α *
          ∑ c ∈ cols, ‖z c‖ ^ 2 := by ac_rfl



end ArtinPrimitiveRoots.Proofs.qs_c_p

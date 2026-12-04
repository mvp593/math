import ArtinPrimitiveRoots.Proofs.qs_c_p.C3HelpersPart007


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

/-- Combine C2u and the exponent hypothesis on one row/divisor dyad. -/
theorem qs_c3_shell_pair_bound {K : Type} [Field K] [NumberField K]
    {m : ClassFieldTheory.RayClassModulus K} {qS : Ideal (𝓞 K)}
    (F : QSFamily m qS) (hrf : ∀ g h, F.rayFactor g h = 1)
    (α ε : ℝ) (hε : 0 < ε) (hα : 1 < α) (hexp : QSHasExponent F α)
    (n B D₁ D₂ : ℝ) (p₁ p₂ : Ideal (𝓞 K) → Prop)
    [DecidablePred p₁] [DecidablePred p₂]
    (cols rows : Finset (Ideal (𝓞 K))) (z ρ : Ideal (𝓞 K) → ℂ)
    (w : ℝ → ℝ → ℂ) (R : ℝ)
    (hn : 1 ≤ n) (hB : 1 ≤ B) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    (hD₁n : D₁ ≤ 2 * n) (hD₂n : D₂ ≤ 2 * n)
    (hp₁ : ∀ e, p₁ e → D₁ ≤ qsN e ∧ qsN e ≤ 2 * D₁)
    (hp₂ : ∀ e, p₂ e → D₂ ≤ qsN e ∧ qsN e ≤ 2 * D₂)
    (hcols : ∀ c ∈ cols, QSAdm m qS c ∧ qsN c ≤ 2 * n)
    (hrows : ∀ a ∈ rows, QSAdm m qS a ∧ qsN a ≤ 2 * B)
    (hρ : ∀ a, ‖ρ a‖ ≤ 1) (hR : 0 ≤ R)
    (hw : ∀ y u, ‖w y u‖ ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      ‖qsPairSum cols z (fun c d =>
        ∑ e₁ ∈ (qsDivisors c).filter p₁,
          ∑ e₂ ∈ (qsDivisors d).filter p₂,
            (qsMu (e₁ * e₂) : ℂ) *
              ∑ a ∈ rows, ρ a * (F.character c).idealValue a *
                (F.character d).idealValue a * w (qsN a) (qsN (e₁ * e₂)))‖ ≤
        C * (n * B) ^ (2 * ε) * R * Real.sqrt (D₁ * D₂) *
          (n / Real.sqrt (D₁ * D₂) +
            Real.sqrt n * B ^ (α / 2) * (1 / Real.sqrt D₁ + 1 / Real.sqrt D₂) + B ^ α) *
              ∑ c ∈ cols, ‖z c‖ ^ 2 := by
  obtain ⟨C₂, hC₂, hC₂bound⟩ :=
    qs_c3_pair_bound_C2u F hrf ε hε n B D₁ D₂ p₁ p₂ cols rows z ρ w R
      hn hB hD₁ hD₂ hp₁ hp₂ hcols hrows hρ hR hw
  obtain ⟨C₁, hC₁, hNormFor⟩ :=
    qs_c3_sqrt_norm_product_envelope F hrf α ε hε hα hexp
  have hNorm := hNormFor B n D₁ D₂ hB hn hD₁ hD₂ hD₁n hD₂n
  let C : ℝ := C₂ * C₁
  refine ⟨C, mul_pos hC₂ hC₁, ?_⟩
  have henergy : 0 ≤ ∑ c ∈ cols, ‖z c‖ ^ 2 := by positivity
  have hDroot : 0 ≤ Real.sqrt (D₁ * D₂) := Real.sqrt_nonneg _
  calc
    _ ≤ C₂ * (n * B) ^ ε * R * Real.sqrt (D₁ * D₂) *
          Real.sqrt (qsNorm F (2 * B) (2 * n / D₁) * qsNorm F (2 * B) (2 * n / D₂)) *
            ∑ c ∈ cols, ‖z c‖ ^ 2 := hC₂bound
    _ ≤ C₂ * (n * B) ^ ε * R * Real.sqrt (D₁ * D₂) *
          (C₁ * (n * B) ^ ε *
            (n / Real.sqrt (D₁ * D₂) +
              Real.sqrt n * B ^ (α / 2) * (1 / Real.sqrt D₁ + 1 / Real.sqrt D₂) + B ^ α)) *
              ∑ c ∈ cols, ‖z c‖ ^ 2 := by
        gcongr
    _ = C * (n * B) ^ (2 * ε) * R * Real.sqrt (D₁ * D₂) *
          (n / Real.sqrt (D₁ * D₂) +
            Real.sqrt n * B ^ (α / 2) * (1 / Real.sqrt D₁ + 1 / Real.sqrt D₂) + B ^ α) *
              ∑ c ∈ cols, ‖z c‖ ^ 2 := by
        calc
          _ = C₂ * C₁ * ((n * B) ^ ε * (n * B) ^ ε) * R * Real.sqrt (D₁ * D₂) *
                (n / Real.sqrt (D₁ * D₂) +
                  Real.sqrt n * B ^ (α / 2) * (1 / Real.sqrt D₁ + 1 / Real.sqrt D₂) + B ^ α) *
                  ∑ c ∈ cols, ‖z c‖ ^ 2 := by ring
          _ = C * (n * B) ^ (2 * ε) * R * Real.sqrt (D₁ * D₂) *
                (n / Real.sqrt (D₁ * D₂) +
                  Real.sqrt n * B ^ (α / 2) * (1 / Real.sqrt D₁ + 1 / Real.sqrt D₂) + B ^ α) *
                  ∑ c ∈ cols, ‖z c‖ ^ 2 := by
                rw [← Real.rpow_add (by positivity : 0 < n * B)]
                dsimp [C]
                ring

theorem qs_c3_shell_pair_bound_uniform {K : Type} [Field K] [NumberField K]
    {m : ClassFieldTheory.RayClassModulus K} {qS : Ideal (𝓞 K)}
    (F : QSFamily m qS) (hrf : ∀ g h, F.rayFactor g h = 1)
    (α ε : ℝ) (hε : 0 < ε) (hα : 1 < α) (hexp : QSHasExponent F α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n B D₁ D₂ : ℝ) (p₁ p₂ : Ideal (𝓞 K) → Prop)
        [DecidablePred p₁] [DecidablePred p₂]
        (cols rows : Finset (Ideal (𝓞 K))) (z ρ : Ideal (𝓞 K) → ℂ)
        (w : ℝ → ℝ → ℂ) (R : ℝ),
        1 ≤ n → 1 ≤ B → 1 ≤ D₁ → 1 ≤ D₂ →
        D₁ ≤ 2 * n → D₂ ≤ 2 * n →
        (∀ e, p₁ e → D₁ ≤ qsN e ∧ qsN e ≤ 2 * D₁) →
        (∀ e, p₂ e → D₂ ≤ qsN e ∧ qsN e ≤ 2 * D₂) →
        (∀ c ∈ cols, QSAdm m qS c ∧ qsN c ≤ 2 * n) →
        (∀ a ∈ rows, QSAdm m qS a ∧ qsN a ≤ 2 * B) →
        (∀ a, ‖ρ a‖ ≤ 1) → 0 ≤ R → (∀ y u, ‖w y u‖ ≤ R) →
        ‖qsPairSum cols z (fun c d =>
          ∑ e₁ ∈ (qsDivisors c).filter p₁,
            ∑ e₂ ∈ (qsDivisors d).filter p₂,
              (qsMu (e₁ * e₂) : ℂ) *
                ∑ a ∈ rows, ρ a * (F.character c).idealValue a *
                  (F.character d).idealValue a * w (qsN a) (qsN (e₁ * e₂)))‖ ≤
          C * (n * B) ^ (2 * ε) * R * Real.sqrt (D₁ * D₂) *
            (n / Real.sqrt (D₁ * D₂) +
              Real.sqrt n * B ^ (α / 2) * (1 / Real.sqrt D₁ + 1 / Real.sqrt D₂) + B ^ α) *
              ∑ c ∈ cols, ‖z c‖ ^ 2 := by
  obtain ⟨C₂, hC₂, hC₂bound⟩ := qs_divisor_pair_cauchy_C2u F hrf ε hε
  obtain ⟨C₁, hC₁, hNormFor⟩ :=
    qs_c3_sqrt_norm_product_envelope F hrf α ε hε hα hexp
  let C : ℝ := C₂ * C₁
  refine ⟨C, mul_pos hC₂ hC₁, ?_⟩
  intro n B D₁ D₂ p₁ p₂ _ _ cols rows z ρ w R hn hB hD₁ hD₂ hD₁n hD₂n
    hp₁ hp₂ hcols hrows hρ hR hw
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.Measure.dirac (0 : ℝ)
  let φ : ℝ → ℝ → ℝ → ℂ := fun y u _ => w y u
  let Φ : ℝ → ℝ → ℝ → ℂ := fun y u _ => w y u
  let gmaj : ℝ → ℝ := fun _ => R
  letI : MeasureTheory.IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hΦ : ∀ y u x : ℝ,
      Φ y u x = ∫ t, ((x : ℂ) ^ ((t : ℂ) * Complex.I)) * φ y u t ∂μ := by
    intro y u x
    simp [Φ, φ, μ]
  have hgm : MeasureTheory.Integrable gmaj μ := by simp [gmaj, μ]
  have hφ : ∀ y u t, ‖φ y u t‖ ≤ gmaj t := by
    intro y u t
    exact hw y u
  have hmass : ∫ t, gmaj t ∂μ ≤ R := by simp [gmaj, μ]
  have hpair := hC₂bound n B D₁ D₂ R p₁ p₂ cols rows z ρ μ φ Φ gmaj
    hn hB hD₁ hD₂ hp₁ hp₂ hcols hrows hρ hΦ hgm hφ hmass
  have hNorm := hNormFor B n D₁ D₂ hB hn hD₁ hD₂ hD₁n hD₂n
  have henergy : 0 ≤ ∑ c ∈ cols, ‖z c‖ ^ 2 := by positivity
  calc
    _ ≤ C₂ * (n * B) ^ ε * R * Real.sqrt (D₁ * D₂) *
          Real.sqrt (qsNorm F (2 * B) (2 * n / D₁) * qsNorm F (2 * B) (2 * n / D₂)) *
            ∑ c ∈ cols, ‖z c‖ ^ 2 := hpair
    _ ≤ C₂ * (n * B) ^ ε * R * Real.sqrt (D₁ * D₂) *
          (C₁ * (n * B) ^ ε *
            (n / Real.sqrt (D₁ * D₂) +
              Real.sqrt n * B ^ (α / 2) * (1 / Real.sqrt D₁ + 1 / Real.sqrt D₂) + B ^ α)) *
              ∑ c ∈ cols, ‖z c‖ ^ 2 := by gcongr
    _ = C * (n * B) ^ (2 * ε) * R * Real.sqrt (D₁ * D₂) *
          (n / Real.sqrt (D₁ * D₂) +
            Real.sqrt n * B ^ (α / 2) * (1 / Real.sqrt D₁ + 1 / Real.sqrt D₂) + B ^ α) *
              ∑ c ∈ cols, ‖z c‖ ^ 2 := by
        calc
          _ = C₂ * C₁ * ((n * B) ^ ε * (n * B) ^ ε) * R * Real.sqrt (D₁ * D₂) *
                (n / Real.sqrt (D₁ * D₂) +
                  Real.sqrt n * B ^ (α / 2) * (1 / Real.sqrt D₁ + 1 / Real.sqrt D₂) + B ^ α) *
                  ∑ c ∈ cols, ‖z c‖ ^ 2 := by ring
          _ = C * (n * B) ^ (2 * ε) * R * Real.sqrt (D₁ * D₂) *
                (n / Real.sqrt (D₁ * D₂) +
                  Real.sqrt n * B ^ (α / 2) * (1 / Real.sqrt D₁ + 1 / Real.sqrt D₂) + B ^ α) *
                  ∑ c ∈ cols, ‖z c‖ ^ 2 := by
                rw [← Real.rpow_add (by positivity : 0 < n * B)]
                dsimp [C]
                ring

theorem qs_c3_residue_shell_bound {K : Type} [Field K] [NumberField K]
    {m : ClassFieldTheory.RayClassModulus K} {qS : Ideal (𝓞 K)}
    (F : QSFamily m qS) (hrf : ∀ g h, F.rayFactor g h = 1)
    (hqS : qS ≠ ⊥) (α ε : ℝ) (hε : 0 < ε) (hα : 1 < α)
    (hexp : QSHasExponent F α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M n κ Λ : ℝ), 0 < M → 1 ≤ n → 1 ≤ κ → 2 * κ ≤ M → 1 ≤ Λ →
        ∀ (q : Ideal (𝓞 K)) (cols : Finset (Ideal (𝓞 K)))
          (z : Ideal (𝓞 K) → ℂ), QSBlockCols m qS q n cols →
          ∀ (eq : Ideal (𝓞 K)) (heq : eq ∈ qsDivisors q) (k l r : ℕ),
            k ∈ Finset.range (Nat.log 2 ⌊κ⌋₊ + 1) →
            l ∈ Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1) →
            r ∈ Finset.range (Nat.log 2 ⌊2 * n⌋₊ + 1) →
            ‖qsPairSum cols z
              (qsC3ResidueShellPairKernel F q eq κ Λ M k l r)‖ ≤
              C * (n * (2 ^ k : ℝ)) ^ (2 * ε) * 4 * Real.sqrt Λ *
                (n + (2 ^ k : ℝ) ^ α * Real.sqrt (M / (2 ^ k : ℝ))) *
                ∑ c ∈ cols, ‖z c‖ ^ 2 := by
  classical
  obtain ⟨C₂, hC₂, hC₂bound⟩ :=
    qs_c3_shell_pair_bound_uniform F hrf α ε hε hα hexp
  refine ⟨C₂, hC₂, ?_⟩
  intro M n κ Λ hM hn hκ hκM hΛ q cols z hblock eq heq k l r hk hl hr
  rcases hblock with ⟨hq, hbad, hcol, hclass⟩
  let B : ℝ := 2 ^ k
  let D₁ : ℝ := 2 ^ l
  let D₂ : ℝ := 2 ^ r
  let rows : Finset (Ideal (𝓞 K)) :=
    (qsSqfUpTo κ q).filter (fun a =>
      (2 ^ k : ℝ) ≤ qsN a ∧ qsN a < 2 ^ (k + 1))
  let p₁ : Ideal (𝓞 K) → Prop := fun e =>
    (2 ^ l : ℝ) ≤ qsN e ∧ qsN e < 2 ^ (l + 1)
  let p₂ : Ideal (𝓞 K) → Prop := fun e =>
    (2 ^ r : ℝ) ≤ qsN e ∧ qsN e < 2 ^ (r + 1)
  let ρ : Ideal (𝓞 K) → ℂ := qsC3RowTwist F
  let w : ℝ → ℝ → ℂ := fun y u =>
    if qsN eq * u ≤ Λ * Real.sqrt (M / y) then 1 else 0
  have hB : 1 ≤ B := by dsimp [B]; exact one_le_pow₀ (by norm_num)
  have hD₁ : 1 ≤ D₁ := by dsimp [D₁]; exact one_le_pow₀ (by norm_num)
  have hD₂ : 1 ≤ D₂ := by dsimp [D₂]; exact one_le_pow₀ (by norm_num)
  have hBκ : B ≤ κ := by
    dsimp [B]
    exact qs_c3_shell_scale_le κ hκ k hk
  have hD₁n : D₁ ≤ 2 * n := by
    dsimp [D₁]
    exact qs_c3_shell_scale_le (2 * n) (by nlinarith) l hl
  have hD₂n : D₂ ≤ 2 * n := by
    dsimp [D₂]
    exact qs_c3_shell_scale_le (2 * n) (by nlinarith) r hr
  have hp₁ : ∀ e, p₁ e → D₁ ≤ qsN e ∧ qsN e ≤ 2 * D₁ := by
    intro e he
    dsimp [p₁, D₁] at he ⊢
    refine ⟨he.1, ?_⟩
    calc
      qsN e ≤ (2 ^ (l + 1) : ℝ) := le_of_lt he.2
      _ = 2 * (2 ^ l : ℝ) := by rw [pow_succ]; ring
  have hp₂ : ∀ e, p₂ e → D₂ ≤ qsN e ∧ qsN e ≤ 2 * D₂ := by
    intro e he
    dsimp [p₂, D₂] at he ⊢
    refine ⟨he.1, ?_⟩
    calc
      qsN e ≤ (2 ^ (r + 1) : ℝ) := le_of_lt he.2
      _ = 2 * (2 ^ r : ℝ) := by rw [pow_succ]; ring
  have hcols : ∀ c ∈ cols, QSAdm m qS c ∧ qsN c ≤ 2 * n := by
    intro c hc
    exact ⟨(hcol c hc).1, (hcol c hc).2.2.2⟩
  have hrows : ∀ a ∈ rows, QSAdm m qS a ∧ qsN a ≤ 2 * B := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    have haAdm := qs_c3_orig_row_admissible hqS hbad κ ha'.1
    refine ⟨haAdm.1, ?_⟩
    dsimp [B]
    exact le_of_lt (calc
      qsN a < (2 ^ (k + 1) : ℝ) := ha'.2.2
      _ = 2 * (2 ^ k : ℝ) := by rw [pow_succ]; ring)
  have hρ : ∀ a, ‖ρ a‖ ≤ 1 := by
    intro a
    exact qs_c3_rowTwist_norm_le F a
  have hw : ∀ y u, ‖w y u‖ ≤ 1 := by
    intro y u
    dsimp [w]
    split_ifs <;> norm_num
  have hpairzero_of_hnot : ¬ D₁ * D₂ ≤ Λ * Real.sqrt (M / B) →
      qsPairSum cols z (qsC3ResidueShellPairKernel F q eq κ Λ M k l r) = 0 := by
    intro hnot'
    have hq0 : q ≠ ⊥ := hq.ne_zero
    have heq0 : eq ≠ ⊥ := by
      intro heqbot
      subst eq
      have heqdiv := (QSC2.mem_qsDivisors hq0).1 heq
      exact hq0 (bot_unique (Ideal.le_of_dvd heqdiv))
    have hEqNat : 1 ≤ Ideal.absNorm eq := Nat.one_le_iff_ne_zero.mpr (by
      intro hzero
      exact heq0 (Ideal.absNorm_eq_zero_iff.mp hzero))
    have hEq : 1 ≤ qsN eq := by exact_mod_cast hEqNat
    have hcut_implies : ∀ ec ed a, p₁ ec → p₂ ed → a ∈ rows →
        qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) →
        D₁ * D₂ ≤ Λ * Real.sqrt (M / B) := by
      intro ec ed a hec hed ha hcut
      have hp₁' := hec
      have hp₂' := hed
      have ha' := Finset.mem_filter.mp ha
      have hmulLower : D₁ * D₂ ≤ qsN ec * qsN ed := by
        exact mul_le_mul hp₁'.1 hp₂'.1 (by positivity) (by positivity)
      have hmulEq : qsN ec * qsN ed ≤ qsN eq * (qsN ec * qsN ed) := by
        calc
          qsN ec * qsN ed = 1 * (qsN ec * qsN ed) := by ring
          _ ≤ qsN eq * (qsN ec * qsN ed) :=
            mul_le_mul_of_nonneg_right hEq (by positivity)
      have hcut' : qsN eq * (qsN ec * qsN ed) ≤ Λ * Real.sqrt (M / qsN a) := by
        simpa only [QSC2.qsN_mul] using hcut
      have hNa : 0 < qsN a := by
        have haAdm := qs_c3_orig_row_admissible hqS hbad κ ha'.1
        have ha0 := QSC2.ne_bot_of_QSAdm haAdm.1
        have hNaNat : 0 < Ideal.absNorm a := Nat.pos_iff_ne_zero.mpr (by
          intro hzero
          exact ha0 (Ideal.absNorm_eq_zero_iff.mp hzero))
        exact_mod_cast hNaNat
      have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
      have hBNa : B ≤ qsN a := ha'.2.1
      have hdiv : M / qsN a ≤ M / B := by
        rw [div_le_div_iff₀ hNa hBpos]
        nlinarith [mul_le_mul_of_nonneg_left hBNa hM.le]
      have hroot := Real.sqrt_le_sqrt hdiv
      have hpre : D₁ * D₂ ≤ Λ * Real.sqrt (M / qsN a) :=
        (hmulLower.trans hmulEq).trans hcut'
      exact hpre.trans (mul_le_mul_of_nonneg_left hroot (by positivity))
    have hkernel_zero : ∀ c d, qsC3ResidueShellPairKernel F q eq κ Λ M k l r c d = 0 := by
      intro c d
      simp only [qsC3ResidueShellPairKernel]
      apply Finset.sum_eq_zero
      intro ec hec
      apply Finset.sum_eq_zero
      intro ed hed
      have hrowsum : ∑ a ∈ (qsSqfUpTo κ q).filter (fun a =>
          (2 ^ k : ℝ) ≤ qsN a ∧ qsN a < 2 ^ (k + 1)),
          (if qsN eq * qsN (ec * ed) ≤ Λ *
              (Real.sqrt M / Real.sqrt (qsN a)) then
            qsC3RowTwist F a * (F.character c).idealValue a *
              (F.character d).idealValue a
          else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        have hcutfalse : ¬ qsN eq * qsN (ec * ed) ≤
            Λ * (Real.sqrt M / Real.sqrt (qsN a)) := by
          intro hcut
          have hcut' : qsN eq * qsN (ec * ed) ≤
              Λ * Real.sqrt (M / qsN a) := by
            simpa only [Real.sqrt_div hM.le (qsN a)] using hcut
          exact hnot' (hcut_implies ec ed a (Finset.mem_filter.mp hec).2
            (Finset.mem_filter.mp hed).2 (by simpa [rows] using ha) hcut')
        simp [hcutfalse]
      simp [hrowsum]
    have hpairzero : qsPairSum cols z
        (qsC3ResidueShellPairKernel F q eq κ Λ M k l r) = 0 := by
      unfold qsPairSum
      apply Finset.sum_eq_zero
      intro c hc
      apply Finset.sum_eq_zero
      intro d hd
      by_cases hcd : IsCoprime c d
      · simp only [if_pos hcd]
        rw [hkernel_zero c d]
        simp
      · simp [hcd]
    exact hpairzero
  have hbase := hC₂bound n B D₁ D₂ p₁ p₂ cols rows z ρ w 1
    hn hB hD₁ hD₂ hD₁n hD₂n hp₁ hp₂ hcols hrows hρ (by norm_num) hw
  have hsqrt_div (a : Ideal (𝓞 K)) :
      Real.sqrt (M / qsN a) = Real.sqrt M / Real.sqrt (qsN a) :=
    Real.sqrt_div hM.le (qsN a)
  have hFun : (fun c d =>
      ∑ ec ∈ (qsDivisors c).filter p₁,
        ∑ ed ∈ (qsDivisors d).filter p₂,
          (qsMu (ec * ed) : ℂ) *
            ∑ a ∈ rows,
              (if qsN eq * qsN (ec * ed) ≤
                  Λ * (Real.sqrt M / Real.sqrt (qsN a)) then
                ρ a * (F.character c).idealValue a * (F.character d).idealValue a
              else 0)) = qsC3ResidueShellPairKernel F q eq κ Λ M k l r := by
    funext c d
    simp [qsC3ResidueShellPairKernel, rows, p₁, p₂, ρ, w, hsqrt_div]
  have hbase' :
      ‖qsPairSum cols z (qsC3ResidueShellPairKernel F q eq κ Λ M k l r)‖ ≤
      C₂ * (n * B) ^ (2 * ε) * 1 * Real.sqrt (D₁ * D₂) *
          (n / Real.sqrt (D₁ * D₂) +
            Real.sqrt n * B ^ (α / 2) * (1 / Real.sqrt D₁ + 1 / Real.sqrt D₂) + B ^ α) *
          ∑ c ∈ cols, ‖z c‖ ^ 2 := by
    rw [← hFun]
    simpa [w, hsqrt_div] using hbase
  by_cases hDcut : D₁ * D₂ ≤ Λ * Real.sqrt (M / B)
  · have hArith := qs_c3_residue_shell_arith M n κ B D₁ D₂ Λ α hM hn hB hBκ hκM
      hD₁ hD₂ hΛ hDcut
    have hEnergy : 0 ≤ ∑ c ∈ cols, ‖z c‖ ^ 2 := by positivity
    have hcoef : 0 ≤ C₂ * (n * B) ^ (2 * ε) := by positivity
    have hArith' := mul_le_mul_of_nonneg_left hArith hcoef
    calc
      _ ≤ C₂ * (n * B) ^ (2 * ε) * 1 * Real.sqrt (D₁ * D₂) *
            (n / Real.sqrt (D₁ * D₂) +
              Real.sqrt n * B ^ (α / 2) * (1 / Real.sqrt D₁ + 1 / Real.sqrt D₂) + B ^ α) *
            ∑ c ∈ cols, ‖z c‖ ^ 2 := hbase'
      _ = (C₂ * (n * B) ^ (2 * ε) *
            (Real.sqrt (D₁ * D₂) *
              (n / Real.sqrt (D₁ * D₂) +
                Real.sqrt n * B ^ (α / 2) * (1 / Real.sqrt D₁ + 1 / Real.sqrt D₂) + B ^ α))) *
            ∑ c ∈ cols, ‖z c‖ ^ 2 := by
          simp only [mul_one]
          ac_rfl
      _ ≤ (C₂ * (n * B) ^ (2 * ε) *
            (4 * Real.sqrt Λ * (n + B ^ α * Real.sqrt (M / B)))) *
            ∑ c ∈ cols, ‖z c‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hArith' hEnergy
      _ = C₂ * (n * B) ^ (2 * ε) * 4 * Real.sqrt Λ *
            (n + B ^ α * Real.sqrt (M / B)) * ∑ c ∈ cols, ‖z c‖ ^ 2 := by ac_rfl
      _ = C₂ * (n * (2 ^ k : ℝ)) ^ (2 * ε) * 4 * Real.sqrt Λ *
            (n + (2 ^ k : ℝ) ^ α * Real.sqrt (M / (2 ^ k : ℝ))) *
            ∑ c ∈ cols, ‖z c‖ ^ 2 := by simp [B]
  · have hzero := hpairzero_of_hnot hDcut
    have hRhs : 0 ≤ C₂ * (n * (2 ^ k : ℝ)) ^ (2 * ε) * 4 * Real.sqrt Λ *
        (n + (2 ^ k : ℝ) ^ α * Real.sqrt (M / (2 ^ k : ℝ))) *
        ∑ c ∈ cols, ‖z c‖ ^ 2 := by positivity
    simpa [hzero] using hRhs



end ArtinPrimitiveRoots.Proofs.qs_c_p

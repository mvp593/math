import ArtinPrimitiveRoots.A2.Reflection.MissingPart089

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Filter Topology Asymptotics
open scoped Classical FourierTransform Pointwise
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section FinalSourceClauses
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)

set_option maxHeartbeats 8000000 in
/-- rf:retained-mass, 04:1119-1196. The constant can depend on fixed δ. -/
theorem rf_retained_mass : ∀ δ δ₁ δ₂ : ℝ, 0 < δ → 0 < δ₁ → 0 < δ₂ →
  ∃ C : ℝ, 0 < C ∧ ∀ υ P D0 Z, 1 ≤ P → 1 ≤ D0 → 2 ≤ Z →
    let R0 := reflectionColumnCutoff P D0 Z δ
    (R0 < 1 → reflectionMass R true υ P D0 Z δ = 0) ∧
    (1 ≤ R0 → reflectionMass R true υ P D0 Z δ ≤
      C * P ^ (1 / 2 + 2 * δ₁) * Real.log (2 * R0) ^ 4 * (D0 + R0) * (D0 * R0) ^ δ₂) := by
  intro δ δ₁ δ₂ hδ hδ₁ hδ₂
  obtain ⟨Cfixed, hCfixed, hfixed⟩ :=
    reflectionAux_rf_retained_fixed_h_bound R δ₁ δ₂ hδ₁ hδ₂
  obtain ⟨Cpow, hCpow, hpower⟩ := rf_powerful_count S
  let C : ℝ := Cpow * 2 ^ (2 * δ₁) * Cfixed ^ 2
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    positivity
  ·
    intro υ P D0 Z hP hD0 hZ
    dsimp only
    let R0 := reflectionColumnCutoff P D0 Z δ
    constructor
    · intro hR0
      have hzero (hd : S.ExtIdeal × S.ExtIdeal) :
          (if IsPowerful hd.1.1 ∧ P ≤ qI hd.1.1 ∧ qI hd.1.1 < 2 * P ∧
            D0 ≤ qI hd.2.1 ∧ qI hd.2.1 < 2 * D0 then
            ‖splitReflection R true υ hd.1 hd.2 Z R0‖ ^ 2 else 0) = 0 := by
        by_cases hc : IsPowerful hd.1.1 ∧ P ≤ qI hd.1.1 ∧ qI hd.1.1 < 2 * P ∧
            D0 ≤ qI hd.2.1 ∧ qI hd.2.1 < 2 * D0
        · simp [hc, reflectionAux_rf_retained_split_zero_of_cutoff_lt_one R υ hd.1 hd.2 Z R0 hR0]
        · simp [hc]
      unfold reflectionMass
      calc
        (∑' hd : S.ExtIdeal × S.ExtIdeal,
          if IsPowerful hd.1.1 ∧ P ≤ qI hd.1.1 ∧ qI hd.1.1 < 2 * P ∧
              D0 ≤ qI hd.2.1 ∧ qI hd.2.1 < 2 * D0 then
            ‖splitReflection R true υ hd.1 hd.2 Z R0‖ ^ 2 else 0) =
            ∑' hd, 0 := by
              apply tsum_congr
              exact hzero
        _ = 0 := tsum_zero
    · intro hR0
      have hPpos : 0 < P := by linarith
      have hDpos : 0 < D0 := by linarith
      have hZpos : 0 < Z := by linarith
      let Hset : Finset S.ExtIdeal :=
        (bridgeNormFinset S (2 * P)).filter (fun h => IsPowerful h.1)
      let Dset : Finset S.ExtIdeal := bridgeNormFinset S (2 * D0)
      let Kset : Finset (S.ExtIdeal × S.ExtIdeal) := Hset.product Dset
      let massTerm (hd : S.ExtIdeal × S.ExtIdeal) : ℝ :=
        if IsPowerful hd.1.1 ∧ P ≤ qI hd.1.1 ∧ qI hd.1.1 < 2 * P ∧
            D0 ≤ qI hd.2.1 ∧ qI hd.2.1 < 2 * D0 then
          ‖splitReflection R true υ hd.1 hd.2 Z R0‖ ^ 2
        else 0
      have hFinP := a2_bridge_COUNT_finite S (2 * P) (by positivity)
      have hFinD := a2_bridge_COUNT_finite S (2 * D0) (by positivity)
      have hHnorm (h : S.ExtIdeal) (hh : h ∈ Hset) : idealNorm h.1 ≤ 2 * P := by
        exact (hFinP.2 h).mp (Finset.mem_filter.mp hh).1
      have hmemH (h : S.ExtIdeal) (hh : IsPowerful h.1) (hhi : qI h.1 < 2 * P) :
          h ∈ Hset := by
        apply Finset.mem_filter.mpr
        constructor
        · exact (hFinP.2 h).mpr (by simpa [idealNorm, qI] using hhi.le)
        · exact hh
      have hmemD (d : S.ExtIdeal) (dhi : qI d.1 < 2 * D0) : d ∈ Dset := by
        exact (hFinD.2 d).mpr (by simpa [idealNorm, qI] using dhi.le)
      have hImgSub : Hset.image (fun h : S.ExtIdeal => h.1) ⊆
          powerfulExteriorIdeals S P := by
        intro I hI
        rcases Finset.mem_image.mp hI with ⟨h, hh, rfl⟩
        have hnorm : idealNorm h.1 ≤ 2 * P := hHnorm h hh
        have hpow' := (Finset.mem_filter.mp hh).2
        change h.1 ∈ powerfulExteriorIdeals S P
        unfold powerfulExteriorIdeals
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        constructor
        · apply (Nat.le_floor_iff (by positivity : 0 ≤ 2 * P)).mpr
          simpa [idealNorm] using hnorm
        · exact ⟨h.2, hpow'⟩
      have hImgCard : (Hset.image (fun h : S.ExtIdeal => h.1)).card = Hset.card := by
        apply Finset.card_image_iff.mpr
        intro h hh d hd heq
        exact Subtype.ext heq
      have hHcard : (Hset.card : ℝ) ≤ Cpow * P ^ (1 / 2 : ℝ) := by
        calc
          (Hset.card : ℝ) = ((Hset.image (fun h : S.ExtIdeal => h.1)).card : ℝ) := by
            rw [hImgCard]
          _ ≤ ((powerfulExteriorIdeals S P).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hImgSub
          _ ≤ Cpow * P ^ (1 / 2 : ℝ) := by
            exact_mod_cast hpower P hP
      have hzero : ∀ hd : S.ExtIdeal × S.ExtIdeal, hd ∉ Kset → massTerm hd = 0 := by
        rintro ⟨h, d⟩ hnot
        by_cases hc : IsPowerful h.1 ∧ P ≤ qI h.1 ∧ qI h.1 < 2 * P ∧
            D0 ≤ qI d.1 ∧ qI d.1 < 2 * D0
        · rcases hc with ⟨hh, _, hhi, _, dhi⟩
          have hhm := hmemH h hh hhi
          have hdm := hmemD d dhi
          have hmem : (h, d) ∈ Kset := by simp [Kset, hhm, hdm]
          exact (hnot hmem).elim
        · simp [massTerm, hc]
      have hmassEq : reflectionMass R true υ P D0 Z δ =
          ∑ hd ∈ Kset, massTerm hd := by
        calc
          reflectionMass R true υ P D0 Z δ =
              ∑' hd : S.ExtIdeal × S.ExtIdeal, massTerm hd := by
                unfold reflectionMass
                rfl
          _ = ∑ hd ∈ Kset, massTerm hd := tsum_eq_sum hzero
      have hproduct :
          (∑ hd ∈ Kset, massTerm hd) =
            ∑ h ∈ Hset, ∑ d ∈ Dset, massTerm (h, d) := by
        simpa [Kset] using (Finset.sum_product Hset Dset massTerm)
      let Bmass : ℝ := Cfixed * (2 * P) ^ δ₁ * Real.log (2 * R0) ^ 2 *
        (D0 + R0) ^ (1 / 2 : ℝ) * (D0 * R0) ^ (δ₂ / 2)
      have hBmassNonneg : 0 ≤ Bmass := by dsimp [Bmass]; positivity
      have hBmassSq : Bmass ^ 2 =
          Cfixed ^ 2 * 2 ^ (2 * δ₁) * P ^ (2 * δ₁) * Real.log (2 * R0) ^ 4 *
            (D0 + R0) * (D0 * R0) ^ δ₂ := by
        dsimp [Bmass]
        have hrpowTwo (x a : ℝ) (hx : 0 ≤ x) : (x ^ a) ^ 2 = x ^ (2 * a) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
          congr 1 <;> ring
        rw [mul_pow, mul_pow, mul_pow, mul_pow,
          hrpowTwo (2 * P) δ₁ (by positivity),
          hrpowTwo (D0 + R0) (1 / 2) (by positivity),
          hrpowTwo (D0 * R0) (δ₂ / 2) (by positivity)]
        have htwoP : (2 * P) ^ (2 * δ₁) = 2 ^ (2 * δ₁) * P ^ (2 * δ₁) :=
          Real.mul_rpow (by norm_num) (by positivity)
        rw [htwoP]
        rw [show (Real.log (2 * R0) ^ 2) ^ 2 = Real.log (2 * R0) ^ 4 by
          rw [← pow_mul]]
        rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
        rw [show 2 * (δ₂ / 2) = δ₂ by ring]
        ring
      let rowTerm (h d : S.ExtIdeal) : ℝ :=
        if D0 ≤ qI d.1 ∧ qI d.1 < 2 * D0 then
          ‖splitReflection R true υ h d Z R0‖ ^ 2 else 0
      have hzeroD (h : S.ExtIdeal) (d : S.ExtIdeal) (hd : d ∉ Dset) : rowTerm h d = 0 := by
        by_cases hr : D0 ≤ qI d.1 ∧ qI d.1 < 2 * D0
        · have hdm := hmemD d hr.2
          exact (hd hdm).elim
        · simp [rowTerm, hr]
      have hrowTsum (h : S.ExtIdeal) :
          (∑' d : S.ExtIdeal, rowTerm h d) = ∑ d ∈ Dset, rowTerm h d :=
        tsum_eq_sum (hzeroD h)
      have hinnerBound (h : S.ExtIdeal) (hh : h ∈ Hset) :
          (∑ d ∈ Dset, massTerm (h, d)) ≤ Bmass ^ 2 := by
        have hpowH : IsPowerful h.1 := (Finset.mem_filter.mp hh).2
        by_cases hrange : P ≤ qI h.1 ∧ qI h.1 < 2 * P
        · have hmassRow : ∀ d ∈ Dset, massTerm (h, d) = rowTerm h d := by
            intro d hd
            by_cases hrow : D0 ≤ qI d.1 ∧ qI d.1 < 2 * D0
            · simp [massTerm, rowTerm, hpowH, hrange, hrow]
            · simp [massTerm, rowTerm, hpowH, hrange, hrow]
          have hmassTsum :
              (∑ d ∈ Dset, massTerm (h, d)) = ∑' d : S.ExtIdeal, rowTerm h d := by
            rw [Finset.sum_congr rfl hmassRow]
            exact (hrowTsum h).symm
          have hfixed' := hfixed υ D0 Z h R0 hD0 hZ hpowH hR0
          have hqhpos : 0 < qI h.1 := (reflectionAux_rf_qI_pos_ge_one h.1 h.2.1).1
          have hqH : qI h.1 ≤ 2 * P := by
            have hn := hHnorm h hh
            simpa [qI, idealNorm] using hn
          have hpowHle : qI h.1 ^ δ₁ ≤ (2 * P) ^ δ₁ :=
            Real.rpow_le_rpow hqhpos.le hqH hδ₁.le
          have hrootBound :
              Real.sqrt (∑' d : S.ExtIdeal, rowTerm h d) ≤ Bmass := by
            dsimp [Bmass]
            calc
              _ ≤ Cfixed * qI h.1 ^ δ₁ * Real.log (2 * R0) ^ 2 *
                    (D0 + R0) ^ (1 / 2 : ℝ) * (D0 * R0) ^ (δ₂ / 2) := hfixed'
              _ ≤ Cfixed * (2 * P) ^ δ₁ * Real.log (2 * R0) ^ 2 *
                    (D0 + R0) ^ (1 / 2 : ℝ) * (D0 * R0) ^ (δ₂ / 2) := by
                have hfactor : 0 ≤ Cfixed * Real.log (2 * R0) ^ 2 *
                    (D0 + R0) ^ (1 / 2 : ℝ) * (D0 * R0) ^ (δ₂ / 2) := by positivity
                nlinarith [mul_le_mul_of_nonneg_right hpowHle hfactor]
              _ = Bmass := by ring
          have hmassNonneg : 0 ≤ ∑' d : S.ExtIdeal, rowTerm h d := by
            apply tsum_nonneg
            intro d
            dsimp [rowTerm]
            split_ifs <;> positivity
          have hsq : (Real.sqrt (∑' d : S.ExtIdeal, rowTerm h d)) ^ 2 ≤ Bmass ^ 2 :=
            (sq_le_sq₀ (Real.sqrt_nonneg _) hBmassNonneg).2 hrootBound
          have hsumSq := hsq
          rw [Real.sq_sqrt hmassNonneg] at hsumSq
          rw [hmassTsum]
          exact hsumSq
        · have hmassZero : ∀ d ∈ Dset, massTerm (h, d) = 0 := by
            intro d hd
            by_cases hlow : P ≤ qI h.1
            · have hhigh : ¬ qI h.1 < 2 * P := by
                intro hhigh
                exact hrange ⟨hlow, hhigh⟩
              simp [massTerm, hpowH, hlow, hhigh]
            · simp [massTerm, hpowH, hlow]
          rw [Finset.sum_eq_zero hmassZero]
          positivity
      have hsumHBound :
          (∑ h ∈ Hset, ∑ d ∈ Dset, massTerm (h, d)) ≤
            (Hset.card : ℝ) * Bmass ^ 2 := by
        calc
          _ ≤ ∑ h ∈ Hset, Bmass ^ 2 :=
            Finset.sum_le_sum fun h hh => hinnerBound h hh
          _ = (Hset.card : ℝ) * Bmass ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      have hsumCardBound :
          (Hset.card : ℝ) * Bmass ^ 2 ≤ Cpow * P ^ (1 / 2 : ℝ) * Bmass ^ 2 :=
        mul_le_mul_of_nonneg_right hHcard (sq_nonneg Bmass)
      calc
        reflectionMass R true υ P D0 Z δ = ∑ hd ∈ Kset, massTerm hd := hmassEq
        _ = ∑ h ∈ Hset, ∑ d ∈ Dset, massTerm (h, d) := hproduct
        _ ≤ (Hset.card : ℝ) * Bmass ^ 2 := hsumHBound
        _ ≤ Cpow * P ^ (1 / 2 : ℝ) * Bmass ^ 2 := hsumCardBound
        _ = Cpow * Cfixed ^ 2 * 2 ^ (2 * δ₁) *
              P ^ (1 / 2 + 2 * δ₁) * Real.log (2 * R0) ^ 4 *
                (D0 + R0) * (D0 * R0) ^ δ₂ := by
          rw [hBmassSq]
          have hPpos : 0 < P := by linarith
          rw [Real.rpow_add hPpos]
          ring
        _ = C * P ^ (1 / 2 + 2 * δ₁) * Real.log (2 * R0) ^ 4 *
              (D0 + R0) * (D0 * R0) ^ δ₂ := by dsimp [C]; ring


end FinalSourceClauses

end ArtinPrimitiveRoots.A2

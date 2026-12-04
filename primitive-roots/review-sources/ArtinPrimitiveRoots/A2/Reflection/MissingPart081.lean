import ArtinPrimitiveRoots.A2.Reflection.MissingPart080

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

section SupplementaryClauses
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)

set_option maxHeartbeats 4000000
set_option maxHeartbeats 8000000 in
/-- rf:tail-mass, 04:1046–1117, uniformly including R₀<1. -/
theorem rf_tail_mass : ∀ δ δ₁ σ N : ℝ, 0 < δ → 0 < δ₁ → 1 / 2 < σ → σ < N →
  ∃ C : ℝ, 0 < C ∧ ∀ υ P D0 Z, 1 ≤ P → 1 ≤ D0 → 2 ≤ Z →
    reflectionMass R false υ P D0 Z δ ≤ C * P ^ (1 / 2 + 2 * δ₁) * D0 *
      reflectionColumnLength P D0 Z ^ (2 * σ) *
        max (Z ^ δ) (reflectionColumnLength P D0 Z)⁻¹ ^ (-2 * (N - σ)) := by
  intro δ δ₁ σ N hδ hδ₁ hσ hN
  obtain ⟨Csplit, hCsplit, hsplit⟩ :=
    reflectionAux_rf_tail_split_bound R δ δ₁ σ N hδ hδ₁ hσ hN
  obtain ⟨Cpow, hCpow, hpow⟩ := rf_powerful_count S
  obtain ⟨Ccnt, hCcnt, hcount⟩ := a2_bridge_COUNT S
  refine ⟨4 * Cpow * Ccnt * Csplit ^ 2, ?_, ?_⟩
  · positivity
  · intro υ P D0 Z hP hD0 hZ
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
        ‖splitReflection R false υ hd.1 hd.2 Z (reflectionColumnCutoff P D0 Z δ)‖ ^ 2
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
          exact_mod_cast hpow P hP
    have hDfinsetEq : hFinD.1.toFinset = Dset := by
      ext d
      rw [Set.Finite.mem_toFinset]
      exact (hFinD.2 d).symm
    have hDcardNat : {d : S.ExtIdeal | idealNorm d.1 ≤ 2 * D0}.ncard = Dset.card := by
      rw [Set.ncard_eq_toFinset_card _ hFinD.1, hDfinsetEq]
    have hDcard : (Dset.card : ℝ) ≤ Ccnt * (2 * D0) := by
      have hc := hcount (2 * D0) (by linarith)
      rw [hDcardNat] at hc
      exact hc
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
    have hmassEq : reflectionMass R false υ P D0 Z δ =
        ∑ hd ∈ Kset, massTerm hd := by
      calc
        reflectionMass R false υ P D0 Z δ = ∑' hd : S.ExtIdeal × S.ExtIdeal, massTerm hd := by
          unfold reflectionMass
          rfl
        _ = ∑ hd ∈ Kset, massTerm hd := tsum_eq_sum hzero
    let L := reflectionColumnLength P D0 Z
    let J := max (Z ^ δ) L⁻¹
    let Ksplit := Csplit * P ^ δ₁ * L ^ σ * J ^ (-(N - σ))
    let Bmass := Ksplit ^ 2
    have hLpos : 0 < L := by dsimp [L, reflectionColumnLength]; positivity
    have hJpos : 0 < J := by
      apply lt_of_lt_of_le (Real.rpow_pos_of_pos hZpos δ)
      exact le_max_left _ _
    have hKsplit : 0 ≤ Ksplit := by dsimp [Ksplit]; positivity
    have hBmass : 0 ≤ Bmass := sq_nonneg _
    have hpoint : ∀ hd ∈ Kset, massTerm hd ≤ Bmass := by
      intro hd hhd
      rcases hd with ⟨h, d⟩
      by_cases hc : IsPowerful h.1 ∧ P ≤ qI h.1 ∧ qI h.1 < 2 * P ∧
          D0 ≤ qI d.1 ∧ qI d.1 < 2 * D0
      · have hcond := hc
        rcases hc with ⟨hh, hPl, hPh, hDl, hDh⟩
        have hsplit' := hsplit υ P D0 Z h d hP hD0 hZ hPl hPh hDl hDh hh
        have hmul :
            0 ≤ (Ksplit - ‖splitReflection R false υ h d Z
              (reflectionColumnCutoff P D0 Z δ)‖) *
              (Ksplit + ‖splitReflection R false υ h d Z
                (reflectionColumnCutoff P D0 Z δ)‖) :=
          mul_nonneg (sub_nonneg.mpr (by simpa [Ksplit, L, J] using hsplit'))
            (add_nonneg hKsplit (norm_nonneg _))
        have hsq : ‖splitReflection R false υ h d Z
            (reflectionColumnCutoff P D0 Z δ)‖ ^ 2 ≤ Bmass := by
          dsimp [Bmass]
          nlinarith [hmul]
        simpa [massTerm, hcond] using hsq
      · simp [massTerm, hc, Bmass]
        positivity
    have hsumBound : (∑ hd ∈ Kset, massTerm hd) ≤ (Kset.card : ℝ) * Bmass := by
      calc
        _ ≤ ∑ hd ∈ Kset, Bmass := Finset.sum_le_sum fun hd hhd => hpoint hd hhd
        _ = (Kset.card : ℝ) * Bmass := by simp [Finset.sum_const, nsmul_eq_mul]
    have hcardK : (Kset.card : ℝ) ≤
        (Cpow * P ^ (1 / 2 : ℝ)) * (Ccnt * (2 * D0)) := by
      calc
        (Kset.card : ℝ) = (Hset.card : ℝ) * (Dset.card : ℝ) := by simp [Kset]
        _ ≤ (Cpow * P ^ (1 / 2 : ℝ)) * (Ccnt * (2 * D0)) :=
          mul_le_mul hHcard hDcard (by positivity) (by positivity)
    have hcardK' : (Kset.card : ℝ) ≤ 4 * Cpow * Ccnt * P ^ (1 / 2 : ℝ) * D0 := by
      calc
        _ ≤ (Cpow * P ^ (1 / 2 : ℝ)) * (Ccnt * (2 * D0)) := hcardK
        _ = 2 * Cpow * Ccnt * P ^ (1 / 2 : ℝ) * D0 := by ring
        _ ≤ 4 * Cpow * Ccnt * P ^ (1 / 2 : ℝ) * D0 := by
          have hbase : 0 ≤ Cpow * Ccnt * P ^ (1 / 2 : ℝ) * D0 := by positivity
          nlinarith
    have hrpowTwo (x a : ℝ) (hx : 0 ≤ x) : (x ^ a) ^ 2 = x ^ (2 * a) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
      congr 1 <;> ring
    have hBmassEq : Bmass = Csplit ^ 2 * P ^ (2 * δ₁) * L ^ (2 * σ) *
        J ^ (-2 * (N - σ)) := by
      dsimp [Bmass, Ksplit]
      rw [mul_pow, mul_pow, mul_pow, hrpowTwo P δ₁ (by positivity),
        hrpowTwo L σ (by positivity), hrpowTwo J (-(N - σ)) (by positivity)]
      congr 1 <;> ring
    have hPadd : P ^ (1 / 2 : ℝ) * P ^ (2 * δ₁) = P ^ (1 / 2 + 2 * δ₁) := by
      rw [← Real.rpow_add hPpos]
    have hCpos : 0 < 4 * Cpow * Ccnt * Csplit ^ 2 := by positivity
    calc
      reflectionMass R false υ P D0 Z δ = ∑ hd ∈ Kset, massTerm hd := hmassEq
      _ ≤ (Kset.card : ℝ) * Bmass := hsumBound
      _ ≤ (4 * Cpow * Ccnt * P ^ (1 / 2 : ℝ) * D0) * Bmass :=
        mul_le_mul_of_nonneg_right hcardK' hBmass
      _ = (4 * Cpow * Ccnt * Csplit ^ 2) * P ^ (1 / 2 + 2 * δ₁) * D0 *
          L ^ (2 * σ) * J ^ (-2 * (N - σ)) := by
        rw [hBmassEq, ← hPadd]
        ring
      _ = (4 * Cpow * Ccnt * Csplit ^ 2) * P ^ (1 / 2 + 2 * δ₁) * D0 *
          reflectionColumnLength P D0 Z ^ (2 * σ) *
            max (Z ^ δ) (reflectionColumnLength P D0 Z)⁻¹ ^ (-2 * (N - σ)) := by
        simp [L, J]

set_option maxHeartbeats 800000
/-- rf:tail-mass: the explicit large-N condition giving arbitrary negative powers of Z. -/
theorem rf_tail_negligible : ∀ C0 δ δ₁ σ N A0 : ℝ, 0 < C0 → 0 < δ → 0 < δ₁ →
  1 / 2 < σ → σ < N → 0 < A0 →
  A0 + 2 * M0 * δ₁ + 2 * σ * (2 * M0 - 1) < 2 * δ * (N - σ) →
    ∃ C : ℝ, 0 < C ∧ ∀ υ P D0 Z, 1 ≤ P → 1 ≤ D0 → 2 ≤ Z → P * D0 ≤ C0 * Z ^ M0 →
      reflectionMass R false υ P D0 Z δ ≤ C * Z ^ (-A0) * P ^ (1 / 2 : ℝ) * D0 := by
  intro C0 δ δ₁ σ N A0 hC0 hδ hδ₁ hσ hσN hA0 hExp
  obtain ⟨Cm, hCm, htail⟩ := rf_tail_mass (R := R) δ δ₁ σ N hδ hδ₁ hσ hσN
  let K : ℝ := 8 * C0 ^ 2
  let a : ℝ := 2 * M0 * δ₁
  let b : ℝ := 2 * σ * (2 * M0 - 1)
  let c : ℝ := -2 * δ * (N - σ)
  let e : ℝ := a + b + c
  let C : ℝ := Cm * C0 ^ (2 * δ₁) * K ^ (2 * σ)
  have hK : 0 < K := by dsimp [K]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have he : e < -A0 := by
    dsimp [e, a, b, c]
    linarith
  refine ⟨C, hC, ?_⟩
  intro υ P D0 Z hP hD0 hZ hPD
  have hPpos : 0 < P := by linarith
  have hDpos : 0 < D0 := by linarith
  have hZpos : 0 < Z := by linarith
  have hPbound : P ≤ C0 * Z ^ M0 := by
    calc
      P = P * 1 := by ring
      _ ≤ P * D0 := mul_le_mul_of_nonneg_left hD0 hPpos.le
      _ ≤ C0 * Z ^ M0 := hPD
  have hP2 : P ≤ P ^ 2 := by
    calc
      P = P * 1 := by ring
      _ ≤ P * P := mul_le_mul_of_nonneg_left hP hPpos.le
      _ = P ^ 2 := by ring
  have hD2P : D0 ^ 2 * P ≤ (P * D0) ^ 2 := by
    calc
      D0 ^ 2 * P ≤ D0 ^ 2 * P ^ 2 := mul_le_mul_of_nonneg_left hP2 (by positivity)
      _ = (P * D0) ^ 2 := by ring
  have hPDsquare : (P * D0) ^ 2 ≤ C0 ^ 2 * Z ^ (2 * M0) := by
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ P * D0) hPD 2
    calc
      (P * D0) ^ 2 ≤ (C0 * Z ^ M0) ^ 2 := hpow
      _ = C0 ^ 2 * Z ^ (2 * M0) := by
        rw [mul_pow]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hZpos.le]
        congr 1 <;> ring
  have hLpos : 0 < reflectionColumnLength P D0 Z := by
    dsimp [reflectionColumnLength]
    positivity
  have hLbound : reflectionColumnLength P D0 Z ≤ K * Z ^ (2 * M0 - 1) := by
    have hcoef : 0 ≤ 8 / Z := by positivity
    have hdivPow (x : ℝ) : Z ^ x / Z = Z ^ (x - 1) := by
      calc
        Z ^ x / Z = Z ^ x * Z ^ (-1 : ℝ) := by rw [div_eq_mul_inv, ← Real.rpow_neg_one]
        _ = Z ^ (x + (-1 : ℝ)) := by rw [← Real.rpow_add hZpos]
        _ = Z ^ (x - 1) := by congr 1 <;> ring
    calc
      reflectionColumnLength P D0 Z = (8 / Z) * (D0 ^ 2 * P) := by
        dsimp [reflectionColumnLength]
        ring
      _ ≤ (8 / Z) * (C0 ^ 2 * Z ^ (2 * M0)) := by
        exact mul_le_mul_of_nonneg_left (hD2P.trans hPDsquare) hcoef
      _ = K * Z ^ (2 * M0) / Z := by dsimp [K]; ring
      _ = K * Z ^ (2 * M0 - 1) := by
        calc
          K * Z ^ (2 * M0) / Z = K * (Z ^ (2 * M0) / Z) := by ring
          _ = K * Z ^ (2 * M0 - 1) := by rw [hdivPow]
  have hPpow : P ^ (2 * δ₁) ≤ C0 ^ (2 * δ₁) * Z ^ a := by
    have hδpow : 0 < 2 * δ₁ := by positivity
    calc
      P ^ (2 * δ₁) ≤ (C0 * Z ^ M0) ^ (2 * δ₁) :=
        Real.rpow_le_rpow hPpos.le hPbound hδpow.le
      _ = C0 ^ (2 * δ₁) * Z ^ a := by
        rw [Real.mul_rpow hC0.le (Real.rpow_nonneg hZpos.le M0), ← Real.rpow_mul hZpos.le]
        congr 1 <;> dsimp [a] <;> ring
  have hLpow : reflectionColumnLength P D0 Z ^ (2 * σ) ≤
      K ^ (2 * σ) * Z ^ b := by
    have hσpow : 0 < 2 * σ := by linarith
    calc
      reflectionColumnLength P D0 Z ^ (2 * σ) ≤ (K * Z ^ (2 * M0 - 1)) ^ (2 * σ) :=
        Real.rpow_le_rpow hLpos.le hLbound hσpow.le
      _ = K ^ (2 * σ) * Z ^ b := by
        rw [Real.mul_rpow hK.le (Real.rpow_nonneg hZpos.le _), ← Real.rpow_mul hZpos.le]
        congr 1 <;> dsimp [b] <;> ring
  have hJpow :
      max (Z ^ δ) (reflectionColumnLength P D0 Z)⁻¹ ^ (-2 * (N - σ)) ≤
        Z ^ c := by
    have hZδpos : 0 < Z ^ δ := Real.rpow_pos_of_pos hZpos δ
    have hbase : Z ^ δ ≤ max (Z ^ δ) (reflectionColumnLength P D0 Z)⁻¹ := le_max_left _ _
    have hexp : -2 * (N - σ) ≤ 0 := by linarith
    calc
      max (Z ^ δ) (reflectionColumnLength P D0 Z)⁻¹ ^ (-2 * (N - σ)) ≤
          (Z ^ δ) ^ (-2 * (N - σ)) :=
        Real.rpow_le_rpow_of_nonpos hZδpos hbase hexp
      _ = Z ^ c := by
        rw [← Real.rpow_mul hZpos.le]
        congr 1 <;> dsimp [c] <;> ring
  have hprod :
      P ^ (1 / 2 + 2 * δ₁) * reflectionColumnLength P D0 Z ^ (2 * σ) *
          max (Z ^ δ) (reflectionColumnLength P D0 Z)⁻¹ ^ (-2 * (N - σ)) ≤
        P ^ (1 / 2 : ℝ) * (C0 ^ (2 * δ₁) * Z ^ a) * (K ^ (2 * σ) * Z ^ b) * Z ^ c := by
    rw [Real.rpow_add hPpos]
    gcongr
  have hZprod : Z ^ a * Z ^ b * Z ^ c = Z ^ e := by
    calc
      Z ^ a * Z ^ b * Z ^ c = Z ^ (a + b) * Z ^ c := by rw [← Real.rpow_add hZpos]
      _ = Z ^ ((a + b) + c) := by rw [← Real.rpow_add hZpos]
      _ = Z ^ e := by congr 1 <;> dsimp [e] <;> ring
  have hmass := htail υ P D0 Z hP hD0 hZ
  calc
    reflectionMass R false υ P D0 Z δ ≤
        Cm * P ^ (1 / 2 + 2 * δ₁) * D0 *
          reflectionColumnLength P D0 Z ^ (2 * σ) *
            max (Z ^ δ) (reflectionColumnLength P D0 Z)⁻¹ ^ (-2 * (N - σ)) := hmass
    _ = Cm * D0 * (P ^ (1 / 2 + 2 * δ₁) *
          reflectionColumnLength P D0 Z ^ (2 * σ) *
            max (Z ^ δ) (reflectionColumnLength P D0 Z)⁻¹ ^ (-2 * (N - σ)) ) := by ring
    _ ≤ Cm * D0 * (P ^ (1 / 2 : ℝ) * (C0 ^ (2 * δ₁) * Z ^ a) *
          (K ^ (2 * σ) * Z ^ b) * Z ^ c) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = C * Z ^ e * P ^ (1 / 2 : ℝ) * D0 := by
      rw [← hZprod]
      dsimp [C]
      ring
    _ ≤ C * Z ^ (-A0) * P ^ (1 / 2 : ℝ) * D0 := by
      have hZpow : Z ^ e ≤ Z ^ (-A0) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) he.le
      have hfactor : 0 ≤ C * P ^ (1 / 2 : ℝ) * D0 := by positivity
      calc
        C * Z ^ e * P ^ (1 / 2 : ℝ) * D0 =
            (C * P ^ (1 / 2 : ℝ) * D0) * Z ^ e := by ring
        _ ≤ (C * P ^ (1 / 2 : ℝ) * D0) * Z ^ (-A0) :=
          mul_le_mul_of_nonneg_left hZpow hfactor
        _ = C * Z ^ (-A0) * P ^ (1 / 2 : ℝ) * D0 := by ring

end SupplementaryClauses

end ArtinPrimitiveRoots.A2

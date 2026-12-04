import ArtinPrimitiveRoots.A2.Reflection.MissingPart026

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

section Reflection
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)

attribute [local instance] rfResidueMaximal rfResidueField
theorem reflectionAux_rf_local_mulchar_zpow_ne_one
    {K : Type*} [Field K] {χ : MulChar K ℂ} (horder : orderOf χ = 6)
    (e : ℤ) (he : ¬ (6 : ℤ) ∣ e) : χ ^ e ≠ 1 := by
  intro hpow
  have hdiv : (orderOf χ : ℤ) ∣ e := (orderOf_dvd_iff_zpow_eq_one).2 hpow
  rw [horder] at hdiv
  exact he hdiv

theorem reflectionAux_rf_local_positive_alpha_chi_sum
    (D : FieldData F) (S : SData F CE condη) (A : AddCharData F) (v : FinPlace F)
    (p : Fˣ) (χ : MulChar (𝓞 F ⧸ v.asIdeal) ℂ)
    (hχval : ∀ x, χ x = chiPow D v (algebraMap (𝓞 F) F x.out) 1)
    (horder : orderOf χ = 6) (j : Fin 6) :
    (∑ᶠ x : 𝓞 F ⧸ v.asIdeal, if x = 0 then 0 else
      maskAlpha D A v p j x * chi D v (algebraMap (𝓞 F) F x.out) ^ 4) =
    if j = 4 then ((Ideal.absNorm v.asIdeal : ℂ) - 1) / maskTau D A v p 4 else 0 := by
  classical
  letI := ArtinPrimitiveRoots.A2.bridgeResidueField v
  letI := ArtinPrimitiveRoots.A2.bridgeResidueFintype v
  let SB := ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S
  have hres (x : 𝓞 F ⧸ v.asIdeal) : residue v (algebraMap (𝓞 F) F x.out) = x := by
    simpa using SB.residue_algebraMap v x.out
  have hcharPower (k : ℤ) (x : 𝓞 F ⧸ v.asIdeal) :
      (χ ^ k) x = chiPow D v (algebraMap (𝓞 F) F x.out) k :=
    reflectionAux_rf_local_mulchar_zpow_eval D S v χ hχval k x
  have hchiNonzero (x : 𝓞 F ⧸ v.asIdeal) (hx : x ≠ 0) :
      chi D v (algebraMap (𝓞 F) F x.out) ≠ 0 := by
    have hresne : residue v (algebraMap (𝓞 F) F x.out) ≠ 0 := by rw [hres]; exact hx
    have h6 := SB.chi_six v (algebraMap (𝓞 F) F x.out) hresne
    intro hz
    rw [hz] at h6
    norm_num at h6
  by_cases hj0 : j = 0
  · subst j
    have h4ne : χ ^ (4 : ℤ) ≠ 1 := by
      apply reflectionAux_rf_local_mulchar_zpow_ne_one horder 4
      norm_num
    let q : ℂ := (Ideal.absNorm v.asIdeal : ℂ)
    have hsum0 :
        (∑ x : 𝓞 F ⧸ v.asIdeal,
          if x = 0 then 0 else chi D v (algebraMap (𝓞 F) F x.out) ^ 4) = 0 := by
      calc
        _ = ∑ x : 𝓞 F ⧸ v.asIdeal, (χ ^ (4 : ℤ)) x := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : x = 0
          · subst x
            simp only [if_pos rfl]
            exact (MulChar.map_nonunit (χ ^ (4 : ℤ))
              (by simp : ¬ IsUnit (0 : 𝓞 F ⧸ v.asIdeal))).symm
          · simp only [if_neg hx]
            have hresne : residue v (algebraMap (𝓞 F) F x.out) ≠ 0 := by rw [hres]; exact hx
            calc
              chi D v (algebraMap (𝓞 F) F x.out) ^ 4 =
                  chiPow D v (algebraMap (𝓞 F) F x.out) 4 :=
                    (SB.chiPow_nonzero v _ 4 hresne).symm
              _ = (χ ^ (4 : ℤ)) x := (hcharPower 4 x).symm
        _ = 0 := MulChar.sum_eq_zero_of_ne_one h4ne
    have hfinsum :
        (∑ᶠ x : 𝓞 F ⧸ v.asIdeal, if x = 0 then 0 else
          maskAlpha D A v p 0 x * chi D v (algebraMap (𝓞 F) F x.out) ^ 4) =
          ∑ x : 𝓞 F ⧸ v.asIdeal, if x = 0 then 0 else
            maskAlpha D A v p 0 x * chi D v (algebraMap (𝓞 F) F x.out) ^ 4 :=
      ArtinPrimitiveRoots.A2.a2_bridge_FINITE_CHAR_finsum v _
    rw [hfinsum]
    have hsum :
        (∑ x : 𝓞 F ⧸ v.asIdeal,
          if x = 0 then 0 else maskAlpha D A v p 0 x *
            chi D v (algebraMap (𝓞 F) F x.out) ^ 4) =
          -(q⁻¹) * ∑ x : 𝓞 F ⧸ v.asIdeal,
            if x = 0 then 0 else chi D v (algebraMap (𝓞 F) F x.out) ^ 4 := by
      calc
        _ = ∑ x : 𝓞 F ⧸ v.asIdeal,
            -(q⁻¹) * (if x = 0 then 0 else chi D v (algebraMap (𝓞 F) F x.out) ^ 4) := by
              apply Finset.sum_congr rfl
              intro x _
              by_cases hx : x = 0 <;> simp [maskAlpha, hx, q]
        _ = _ := by rw [Finset.mul_sum]
    rw [hsum, hsum0]
    simp
  · by_cases hj4 : j = 4
    · subst j
      let f : 𝓞 F ⧸ v.asIdeal → ℂ := fun x =>
        if x = 0 then 0 else maskAlpha D A v p 4 x *
          chi D v (algebraMap (𝓞 F) F x.out) ^ 4
      have hfinsum := ArtinPrimitiveRoots.A2.a2_bridge_FINITE_CHAR_finsum v f
      rw [hfinsum]
      have hone : (∑ x : 𝓞 F ⧸ v.asIdeal, if x = 0 then (0 : ℂ) else 1) =
          (Fintype.card (𝓞 F ⧸ v.asIdeal)ˣ : ℂ) := by
        calc
          _ = ∑ x : 𝓞 F ⧸ v.asIdeal, (1 : MulChar (𝓞 F ⧸ v.asIdeal) ℂ) x := by
            apply Finset.sum_congr rfl
            intro x _
            by_cases hx : x = 0
            · subst x
              have hzero : (1 : MulChar (𝓞 F ⧸ v.asIdeal) ℂ) 0 = 0 :=
                MulChar.map_nonunit _ (by simp : ¬ IsUnit (0 : 𝓞 F ⧸ v.asIdeal))
              calc
                (if (0 : 𝓞 F ⧸ v.asIdeal) = 0 then (0 : ℂ) else 1) = 0 := by simp
                _ = (1 : MulChar (𝓞 F ⧸ v.asIdeal) ℂ) 0 := hzero.symm
            · let u : (𝓞 F ⧸ v.asIdeal)ˣ := Units.mk0 x hx
              have hOne : (1 : MulChar (𝓞 F ⧸ v.asIdeal) ℂ) (u : 𝓞 F ⧸ v.asIdeal) = 1 :=
                MulChar.one_apply_coe u
              calc
                (if x = 0 then (0 : ℂ) else 1) = 1 := by simp [hx]
                _ = (1 : MulChar (𝓞 F ⧸ v.asIdeal) ℂ) (u : 𝓞 F ⧸ v.asIdeal) := hOne.symm
                _ = (1 : MulChar (𝓞 F ⧸ v.asIdeal) ℂ) x := by rfl
          _ = (Fintype.card (𝓞 F ⧸ v.asIdeal)ˣ : ℂ) := by
            exact_mod_cast (MulChar.sum_one_eq_card_units :
              (∑ x : 𝓞 F ⧸ v.asIdeal, (1 : MulChar (𝓞 F ⧸ v.asIdeal) ℂ) x) =
                Fintype.card (𝓞 F ⧸ v.asIdeal)ˣ)
      have hnormCard : Fintype.card (𝓞 F ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
      have hcardle : 1 ≤ Fintype.card (𝓞 F ⧸ v.asIdeal) :=
        Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero (Nat.ne_of_gt Fintype.card_pos))
      have hqcast : (Fintype.card (𝓞 F ⧸ v.asIdeal)ˣ : ℂ) =
          (Ideal.absNorm v.asIdeal : ℂ) - 1 := by
        have hcardunits : Fintype.card (𝓞 F ⧸ v.asIdeal)ˣ =
            Fintype.card (𝓞 F ⧸ v.asIdeal) - 1 := by
          calc
            Fintype.card (𝓞 F ⧸ v.asIdeal)ˣ = Nat.card (𝓞 F ⧸ v.asIdeal)ˣ :=
              (Nat.card_eq_fintype_card (α := (𝓞 F ⧸ v.asIdeal)ˣ)).symm
            _ = Nat.card (𝓞 F ⧸ v.asIdeal) - 1 :=
              Nat.card_units (𝓞 F ⧸ v.asIdeal)
            _ = Fintype.card (𝓞 F ⧸ v.asIdeal) - 1 := by
              rw [Nat.card_eq_fintype_card]
        have hcastCard : (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℂ) =
            (Ideal.absNorm v.asIdeal : ℂ) := by exact_mod_cast hnormCard
        have habsle : 1 ≤ Ideal.absNorm v.asIdeal := by rw [← hnormCard]; exact hcardle
        calc
          (Fintype.card (𝓞 F ⧸ v.asIdeal)ˣ : ℂ) =
              ((Fintype.card (𝓞 F ⧸ v.asIdeal) - 1 : ℕ) : ℂ) := by
                exact_mod_cast hcardunits
          _ = (Fintype.card (𝓞 F ⧸ v.asIdeal) : ℂ) - 1 := by
                rw [Nat.cast_sub hcardle]
                norm_num
          _ = (Ideal.absNorm v.asIdeal : ℂ) - 1 := by rw [hcastCard]

      have hcancel (x : 𝓞 F ⧸ v.asIdeal) (hx : x ≠ 0) :
          chi D v (algebraMap (𝓞 F) F x.out) ^ (-4 : ℤ) *
            chi D v (algebraMap (𝓞 F) F x.out) ^ 4 = 1 := by
        have hchiNe := hchiNonzero x hx
        rw [show (-4 : ℤ) = -(4 : ℤ) by norm_num, zpow_neg]
        exact inv_mul_cancel₀ (zpow_ne_zero _ hchiNe)
      have hsum : (∑ x : 𝓞 F ⧸ v.asIdeal, f x) =
          (maskTau D A v p 4)⁻¹ * Fintype.card (𝓞 F ⧸ v.asIdeal)ˣ := by
        calc
          _ = ∑ x : 𝓞 F ⧸ v.asIdeal, (maskTau D A v p 4)⁻¹ *
                (if x = 0 then (0 : ℂ) else 1) := by
            apply Finset.sum_congr rfl
            intro x _
            by_cases hx : x = 0
            · simp [f, hx]
            · simp only [f, if_neg hx]
              have hα : maskAlpha D A v p 4 x =
                  (maskTau D A v p 4)⁻¹ *
                    chi D v (algebraMap (𝓞 F) F x.out) ^ (-4 : ℤ) := by
                simp [maskAlpha, hx]
              calc
                _ = (maskTau D A v p 4)⁻¹ *
                    (chi D v (algebraMap (𝓞 F) F x.out) ^ (-4 : ℤ) *
                      chi D v (algebraMap (𝓞 F) F x.out) ^ 4) := by rw [hα]; ac_rfl
                _ = (maskTau D A v p 4)⁻¹ * 1 := by rw [hcancel x hx]
          _ = (maskTau D A v p 4)⁻¹ * Fintype.card (𝓞 F ⧸ v.asIdeal)ˣ := by
            calc
              _ = (maskTau D A v p 4)⁻¹ *
                    ∑ x : 𝓞 F ⧸ v.asIdeal, (if x = 0 then (0 : ℂ) else 1) := by
                      rw [← Finset.mul_sum]
              _ = _ := by rw [hone]
      rw [hsum, hqcast]
      simp [div_eq_mul_inv, mul_comm]
    · let k : ℤ := 4 - (j.1 : ℤ)
      have hk : ¬ (6 : ℤ) ∣ k := by
        intro hdiv
        change (6 : ℤ) ∣ 4 - (j.1 : ℤ) at hdiv
        have hjne : j.1 ≠ 0 := by
          intro h
          exact hj0 (Fin.ext h)
        have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hjne
        have hjlt : j.1 < 6 := j.isLt
        have hj4val : j.1 = 4 := by omega
        exact hj4 (Fin.ext hj4val)
      have hknontriv : χ ^ k ≠ 1 := by
        exact reflectionAux_rf_local_mulchar_zpow_ne_one horder k hk
      have hpowMul : χ ^ (-(j.1 : ℤ)) * χ ^ (4 : ℤ) = χ ^ k := by
        dsimp [k]
        rw [← zpow_add]
        congr 1 <;> ring
      let f : 𝓞 F ⧸ v.asIdeal → ℂ := fun x =>
        if x = 0 then 0 else maskAlpha D A v p j x *
          chi D v (algebraMap (𝓞 F) F x.out) ^ 4
      have hfinsum := ArtinPrimitiveRoots.A2.a2_bridge_FINITE_CHAR_finsum v f
      rw [hfinsum]
      have hsum : (∑ x : 𝓞 F ⧸ v.asIdeal, f x) =
          (maskTau D A v p j)⁻¹ * ∑ x : 𝓞 F ⧸ v.asIdeal, (χ ^ k) x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x = 0
        · have hzero : (χ ^ k) (0 : 𝓞 F ⧸ v.asIdeal) = 0 :=
            MulChar.map_nonunit _ (by simp : ¬ IsUnit (0 : 𝓞 F ⧸ v.asIdeal))
          simp [f, hx, hzero]
        · have hresne : residue v (algebraMap (𝓞 F) F x.out) ≠ 0 := by rw [hres]; exact hx
          have hglobalPow (m : ℤ) :
              chi D v (algebraMap (𝓞 F) F x.out) ^ m = (χ ^ m) x := by
            calc
              _ = chiPow D v (algebraMap (𝓞 F) F x.out) m :=
                (SB.chiPow_nonzero v _ m hresne).symm
              _ = (χ ^ m) x := (hcharPower m x).symm
          have hglobalPow4 :
              chi D v (algebraMap (𝓞 F) F x.out) ^ (4 : ℕ) =
                (χ ^ (4 : ℤ)) x := by
            calc
              _ = chi D v (algebraMap (𝓞 F) F x.out) ^ (4 : ℤ) :=
                (zpow_natCast (chi D v (algebraMap (𝓞 F) F x.out)) 4).symm
              _ = (χ ^ (4 : ℤ)) x := hglobalPow 4
          have hcoeff :
              chi D v (algebraMap (𝓞 F) F x.out) ^ (-(j.1 : ℤ)) *
                chi D v (algebraMap (𝓞 F) F x.out) ^ 4 = (χ ^ k) x := by
            calc
              _ = (χ ^ (-(j.1 : ℤ))) x * (χ ^ (4 : ℤ)) x := by
                rw [hglobalPow (-(j.1 : ℤ)), hglobalPow4]
              _ = ((χ ^ (-(j.1 : ℤ))) * χ ^ (4 : ℤ)) x := by rfl
              _ = (χ ^ k) x := by rw [hpowMul]
          simp only [f, if_neg hx]
          have hα : maskAlpha D A v p j x =
              (maskTau D A v p j)⁻¹ * chi D v (algebraMap (𝓞 F) F x.out) ^ (-(j.1 : ℤ)) := by
            simp [maskAlpha, hj0, hx]
          calc
            _ = (maskTau D A v p j)⁻¹ *
                (chi D v (algebraMap (𝓞 F) F x.out) ^ (-(j.1 : ℤ)) *
                  chi D v (algebraMap (𝓞 F) F x.out) ^ 4) := by rw [hα]; ac_rfl
            _ = (maskTau D A v p j)⁻¹ * (χ ^ k) x := by rw [hcoeff]
      rw [hsum]
      have hsumChar : (∑ x : 𝓞 F ⧸ v.asIdeal, (χ ^ k) x) = 0 :=
        MulChar.sum_eq_zero_of_ne_one hknontriv
      rw [hsumChar]
      simp [hj4]


end Reflection

end ArtinPrimitiveRoots.A2

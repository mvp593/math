import ArtinPrimitiveRoots.A2.Reflection.NodesPart008


/-!
# Section 4: row replacement, moving twists, S-characters, and the finite mask
-/

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}
theorem reflectionNodeAux_rf_chiPow_mod_six
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (SB : ArtinPrimitiveRoots.A2.SymbolBridge D S)
    (P : ArtinPrimitiveRoots.A1.FinPlace F) (x : F) (e : ℤ)
    (hx : ArtinPrimitiveRoots.A1.residue P x ≠ 0) :
    ArtinPrimitiveRoots.A1.chiPow D P x (e % 6) =
      ArtinPrimitiveRoots.A1.chiPow D P x e := by
  simp only [ArtinPrimitiveRoots.A1.chiPow, if_neg hx]
  have hnorm := SB.chi_norm P x hx
  have hχ0 : ArtinPrimitiveRoots.A1.chi D P x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    norm_num at hnorm
  let u : ℂˣ := Units.mk0 (ArtinPrimitiveRoots.A1.chi D P x) hχ0
  have hu6 : u ^ 6 = 1 := by
    apply Units.ext
    change ArtinPrimitiveRoots.A1.chi D P x ^ 6 = 1
    exact SB.chi_six P x hx
  have hpow := congrArg (fun y : ℂˣ => (y : ℂ)) (zpow_eq_zpow_emod' e hu6)
  simpa [u, Units.val_zpow_eq_zpow_val] using hpow.symm

def reflectionNodeAux_rf_symbolUnit
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (P : ArtinPrimitiveRoots.A1.FinPlace F) (x : F) : ℂˣ :=
  Units.map D.σ0.toMonoidHom
    (Units.map (algebraMap (𝓞 F) F).toMonoidHom
      (ArtinPrimitiveRoots.A1.chiAlg P x : (𝓞 F)ˣ))

theorem reflectionNodeAux_rf_symbolUnit_coe
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (P : ArtinPrimitiveRoots.A1.FinPlace F) (x : F)
    (hx : ArtinPrimitiveRoots.A1.residue P x ≠ 0) :
    (reflectionNodeAux_rf_symbolUnit D P x : ℂ) = ArtinPrimitiveRoots.A1.chi D P x := by
  simp [reflectionNodeAux_rf_symbolUnit, ArtinPrimitiveRoots.A1.chi, hx]

theorem reflectionNodeAux_rf_ideal_symbol_reciprocity
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (H : ArtinPrimitiveRoots.A1.HilbertData F)
    (Bd : ArtinPrimitiveRoots.A1.BData S H)
    (I J : Ideal (𝓞 F)) (hI : S.IsExterior I) (hJ : S.IsExterior J)
    (a b : Fˣ)
    (ha : S.IsGen (a : F) J ∧ Bd.Allowed a)
    (hb : S.IsGen (b : F) I ∧ Bd.Allowed b)
    (hcop : IsCoprime I J) :
    ArtinPrimitiveRoots.A1.chiIdealPow D J (b : F) 1 =
      ArtinPrimitiveRoots.A1.chiIdealPow D I (a : F) 1 := by
  classical
  let SB := ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S
  let g : rootsOfUnity 6 F →* ℂ :=
    (Units.coeHom ℂ).comp
      ((Units.map D.σ0.toMonoidHom).comp (rootsOfUnity 6 F).subtype)
  let f : ArtinPrimitiveRoots.A1.FinPlace F → ℂ := fun P =>
    g (H.hilb P (ArtinPrimitiveRoots.A1.toLoc P b) (ArtinPrimitiveRoots.A1.toLoc P a))
  let gJ : ArtinPrimitiveRoots.A1.FinPlace F → ℂ := fun P =>
    if P.asIdeal ∣ J then
      (reflectionNodeAux_rf_symbolUnit D P (b : F) : ℂ) ^ (ArtinPrimitiveRoots.A1.idealExp P J : ℤ)
    else 1
  let gI : ArtinPrimitiveRoots.A1.FinPlace F → ℂ := fun P =>
    if P.asIdeal ∣ I then
      (reflectionNodeAux_rf_symbolUnit D P (a : F) : ℂ) ^ (ArtinPrimitiveRoots.A1.idealExp P I : ℤ)
    else 1
  have hglobal := H.product_formula b a
  have hf : Function.HasFiniteMulSupport f := by
    change Function.HasFiniteMulSupport
      (fun P => g (H.hilb P (ArtinPrimitiveRoots.A1.toLoc P b)
        (ArtinPrimitiveRoots.A1.toLoc P a)))
    exact Function.HasFiniteMulSupport.fun_comp hglobal.1 g.map_one
  have hglobalComplex : (∏ᶠ P : ArtinPrimitiveRoots.A1.FinPlace F, f P) = 1 := by
    change (∏ᶠ P : ArtinPrimitiveRoots.A1.FinPlace F,
      g (H.hilb P (ArtinPrimitiveRoots.A1.toLoc P b) (ArtinPrimitiveRoots.A1.toLoc P a))) = 1
    rw [← g.map_finprod hglobal.1, hglobal.2, g.map_one]
  have hcomp (v : S.Sf) (u : Fˣ) :
      S.compU v (S.diagU u) = ArtinPrimitiveRoots.A1.toLoc v.1 u := by
    ext
    rfl
  have hHS : S.HS H (S.diagU b) (S.diagU a) = 1 :=
    Bd.isotropic (S.diagU b) (S.diagU a) hb.2 ha.2
  have hSprod : (∏ P ∈ S.Sf, f P) = g (S.HS H (S.diagU b) (S.diagU a)) := by
    calc
      (∏ P ∈ S.Sf, f P) = ∏ P ∈ S.Sf.attach, f P.1 :=
        (Finset.prod_attach S.Sf f).symm
      _ = g (S.HS H (S.diagU b) (S.diagU a)) := by
        unfold ArtinPrimitiveRoots.A1.SData.HS
        simp [f, g, hcomp]
  have splitS (u : ArtinPrimitiveRoots.A1.FinPlace F → ℂ)
      (hu : Function.HasFiniteMulSupport u) :
      (∏ᶠ P : ArtinPrimitiveRoots.A1.FinPlace F, u P) =
        (∏ P ∈ S.Sf, u P) * ∏ᶠ P ∉ S.Sf, u P := by
    have h_union := finprod_mem_union' (hst := disjoint_compl_right)
      (hs := S.Sf.finite_toSet.inter_of_left _)
      (ht := Set.Finite.subset hu Set.inter_subset_right) (f := u)
    rw [Set.union_compl_self, finprod_mem_univ] at h_union
    rw [finprod_mem_coe_finset] at h_union
    exact h_union
  have houtside : (∏ᶠ P ∉ S.Sf, f P) = 1 := by
    have h := hglobalComplex
    rw [splitS f hf, hSprod, hHS] at h
    simpa using h
  have hnotI (P : ArtinPrimitiveRoots.A1.FinPlace F)
      (hPJ : P.asIdeal ∣ J) : ¬P.asIdeal ∣ I := by
    intro hPI
    exact P.irreducible.not_isUnit (hcop.isUnit_of_dvd' hPI hPJ)
  have hnotJ (P : ArtinPrimitiveRoots.A1.FinPlace F)
      (hPI : P.asIdeal ∣ I) : ¬P.asIdeal ∣ J := by
    intro hPJ
    exact P.irreducible.not_isUnit (hcop.isUnit_of_dvd' hPI hPJ)
  have residue_of_gen (P : ArtinPrimitiveRoots.A1.FinPlace F)
      (hP : P ∉ S.Sf) (X : Ideal (𝓞 F)) (x : Fˣ)
      (hx : S.IsGen (x : F) X) (hnot : ¬P.asIdeal ∣ X) :
      ArtinPrimitiveRoots.A1.residue P (x : F) ≠ 0 := by
    have hexp : ArtinPrimitiveRoots.A1.idealExp P X = 0 :=
      (reflectionNodeAux_rf_idealExp_eq_zero_iff X hx.1.1 P).2 hnot
    have hval : P.valuation F (x : F) = 1 := by
      simpa [hexp] using reflectionNodeAux_rf_gen_valuation S X x hx P hP
    exact (SB.residue_ne_zero P (x : F) hval.le).2 hval
  have tameEval (P : ArtinPrimitiveRoots.A1.FinPlace F)
      (hP : P ∉ S.Sf) (h6 : (6 : 𝓞 F) ∉ P.asIdeal)
      (u x : Fˣ) (hres : ArtinPrimitiveRoots.A1.residue P (u : F) ≠ 0)
      (X : Ideal (𝓞 F)) (hx : S.IsGen (x : F) X) :
      g (H.hilb P (ArtinPrimitiveRoots.A1.toLoc P u)
          (ArtinPrimitiveRoots.A1.toLoc P x)) =
        (reflectionNodeAux_rf_symbolUnit D P (u : F) : ℂ) ^
          (ArtinPrimitiveRoots.A1.idealExp P X : ℤ) := by
    have htame := H.tame P h6 u x hres
    rw [reflectionNodeAux_rf_gen_count S X x hx P hP] at htame
    change D.σ0 (((H.hilb P (ArtinPrimitiveRoots.A1.toLoc P u)
        (ArtinPrimitiveRoots.A1.toLoc P x) : Fˣ) : F)) = _
    rw [htame]
    simp [reflectionNodeAux_rf_symbolUnit]
  have hlocal (P : ArtinPrimitiveRoots.A1.FinPlace F) (hP : P ∉ S.Sf) :
      f P = gJ P * (gI P)⁻¹ := by
    have h6 : (6 : 𝓞 F) ∉ P.asIdeal := by
      intro h
      exact hP (S.over6 P h)
    by_cases hPJ : P.asIdeal ∣ J
    · have hPI : ¬P.asIdeal ∣ I := hnotI P hPJ
      have hresB := residue_of_gen P hP I b hb.1 hPI
      have hlocalB := tameEval P hP h6 b a hresB J ha.1
      simp [f, gJ, gI, hPJ, hPI, hlocalB]
    · by_cases hPI : P.asIdeal ∣ I
      · have hresA := residue_of_gen P hP J a ha.1 hPJ
        have hlocalA := tameEval P hP h6 a b hresA I hb.1
        have hskewRoot :
            g (H.hilb P (ArtinPrimitiveRoots.A1.toLoc P b)
              (ArtinPrimitiveRoots.A1.toLoc P a)) *
            g (H.hilb P (ArtinPrimitiveRoots.A1.toLoc P a)
              (ArtinPrimitiveRoots.A1.toLoc P b)) = 1 := by
          rw [← g.map_mul, H.skew, g.map_one]
        have hskew' : f P * (reflectionNodeAux_rf_symbolUnit D P (a : F) : ℂ) ^
            (ArtinPrimitiveRoots.A1.idealExp P I : ℤ) = 1 := by
          calc
            f P * (reflectionNodeAux_rf_symbolUnit D P (a : F) : ℂ) ^
                (ArtinPrimitiveRoots.A1.idealExp P I : ℤ) =
                g (H.hilb P (ArtinPrimitiveRoots.A1.toLoc P b)
                  (ArtinPrimitiveRoots.A1.toLoc P a)) *
                g (H.hilb P (ArtinPrimitiveRoots.A1.toLoc P a)
                  (ArtinPrimitiveRoots.A1.toLoc P b)) := by rw [hlocalA]
            _ = 1 := hskewRoot
        have hfinv : f P =
            ((reflectionNodeAux_rf_symbolUnit D P (a : F) : ℂ) ^
              (ArtinPrimitiveRoots.A1.idealExp P I : ℤ))⁻¹ := by
          calc
            f P = f P * 1 := by simp
            _ = f P * ((reflectionNodeAux_rf_symbolUnit D P (a : F) : ℂ) ^
                (ArtinPrimitiveRoots.A1.idealExp P I : ℤ) *
                ((reflectionNodeAux_rf_symbolUnit D P (a : F) : ℂ) ^
                  (ArtinPrimitiveRoots.A1.idealExp P I : ℤ))⁻¹) := by simp
            _ = (f P * (reflectionNodeAux_rf_symbolUnit D P (a : F) : ℂ) ^
                (ArtinPrimitiveRoots.A1.idealExp P I : ℤ)) *
                ((reflectionNodeAux_rf_symbolUnit D P (a : F) : ℂ) ^
                  (ArtinPrimitiveRoots.A1.idealExp P I : ℤ))⁻¹ := by rw [mul_assoc]
            _ = _ := by rw [hskew']; simp
        simp [f, gJ, gI, hPJ, hPI, hfinv]
      · have hresB := residue_of_gen P hP I b hb.1 hPI
        have hlocalB := tameEval P hP h6 b a hresB J ha.1
        have hExpJ : ArtinPrimitiveRoots.A1.idealExp P J = 0 :=
          (reflectionNodeAux_rf_idealExp_eq_zero_iff J hJ.1 P).2 hPJ
        simp [f, gJ, gI, hPJ, hPI, hlocalB, hExpJ]
  have hgJ_support : Function.mulSupport gJ ⊆ {P | P.asIdeal ∣ J} := by
    intro P hP
    change gJ P ≠ 1 at hP
    by_cases hdiv : P.asIdeal ∣ J
    · exact hdiv
    · simp [gJ, hdiv] at hP
  have hgI_support : Function.mulSupport gI ⊆ {P | P.asIdeal ∣ I} := by
    intro P hP
    change gI P ≠ 1 at hP
    by_cases hdiv : P.asIdeal ∣ I
    · exact hdiv
    · simp [gI, hdiv] at hP
  have hgJ : Function.HasFiniteMulSupport gJ :=
    Set.Finite.subset (Ideal.finite_factors hJ.1) hgJ_support
  have hgI : Function.HasFiniteMulSupport gI :=
    Set.Finite.subset (Ideal.finite_factors hI.1) hgI_support
  have hJsf : ∀ P ∈ S.Sf, gJ P = 1 := by
    intro P hP
    have hnot : ¬P.asIdeal ∣ J := by
      intro hdiv
      exact hJ.2 P hP (Ideal.dvd_iff_le.mp hdiv)
    simp [gJ, hnot]
  have hIsf : ∀ P ∈ S.Sf, gI P = 1 := by
    intro P hP
    have hnot : ¬P.asIdeal ∣ I := by
      intro hdiv
      exact hI.2 P hP (Ideal.dvd_iff_le.mp hdiv)
    simp [gI, hnot]
  have hJall : (∏ᶠ P, gJ P) = ∏ᶠ P ∉ S.Sf, gJ P := by
    rw [splitS gJ hgJ, Finset.prod_eq_one hJsf, one_mul]
  have hIall : (∏ᶠ P, gI P) = ∏ᶠ P ∉ S.Sf, gI P := by
    rw [splitS gI hgI, Finset.prod_eq_one hIsf, one_mul]
  have hInvI : (∏ᶠ P ∉ S.Sf, gI P)⁻¹ =
      ∏ᶠ P ∉ S.Sf, (gI P)⁻¹ := by
    exact (MulEquiv.inv ℂ).toMonoidHom.map_finprod_mem'
      (Set.Finite.subset hgI Set.inter_subset_right)
  have hOutEq : (∏ᶠ P ∉ S.Sf, f P) =
      (∏ᶠ P ∉ S.Sf, gJ P) * (∏ᶠ P ∉ S.Sf, gI P)⁻¹ := by
    calc
      (∏ᶠ P ∉ S.Sf, f P) =
          ∏ᶠ P ∉ S.Sf, gJ P * (gI P)⁻¹ := by
            exact finprod_mem_congr rfl (fun P hP => hlocal P hP)
      _ = (∏ᶠ P ∉ S.Sf, gJ P) *
            (∏ᶠ P ∉ S.Sf, (gI P)⁻¹) :=
              finprod_mem_mul_distrib'
                (f := gJ) (g := fun P => (gI P)⁻¹)
                (Set.Finite.subset hgJ Set.inter_subset_right)
                (Set.Finite.subset hgI.fun_inv Set.inter_subset_right)
      _ = (∏ᶠ P ∉ S.Sf, gJ P) * (∏ᶠ P ∉ S.Sf, gI P)⁻¹ := by rw [← hInvI]
  have hJχ : ArtinPrimitiveRoots.A1.chiIdealPow D J (b : F) 1 =
      ∏ᶠ P, gJ P := by
    rw [reflectionNodeAux_rf_chiIdealPow_finprod D J hJ.1 (b : F) 1]
    apply finprod_congr
    intro P
    by_cases hdiv : P.asIdeal ∣ J
    · have hP : P ∉ S.Sf := by
        intro hP
        exact hJ.2 P hP (Ideal.dvd_iff_le.mp hdiv)
      have hresB := residue_of_gen P hP I b hb.1 (hnotI P hdiv)
      simp [gJ, hdiv, ArtinPrimitiveRoots.A1.chiPow, hresB,
        reflectionNodeAux_rf_symbolUnit_coe D P (b : F) hresB]
    · simp [gJ, hdiv]
  have hIχ : ArtinPrimitiveRoots.A1.chiIdealPow D I (a : F) 1 =
      ∏ᶠ P, gI P := by
    rw [reflectionNodeAux_rf_chiIdealPow_finprod D I hI.1 (a : F) 1]
    apply finprod_congr
    intro P
    by_cases hdiv : P.asIdeal ∣ I
    · have hP : P ∉ S.Sf := by
        intro hP
        exact hI.2 P hP (Ideal.dvd_iff_le.mp hdiv)
      have hresA := residue_of_gen P hP J a ha.1 (hnotJ P hdiv)
      simp [gI, hdiv, ArtinPrimitiveRoots.A1.chiPow, hresA,
        reflectionNodeAux_rf_symbolUnit_coe D P (a : F) hresA]
    · simp [gI, hdiv]
  have hJoutIout : (∏ᶠ P ∉ S.Sf, gJ P) =
      ∏ᶠ P ∉ S.Sf, gI P := by
    have h := houtside
    rw [hOutEq] at h
    calc
      (∏ᶠ P ∉ S.Sf, gJ P) =
          (∏ᶠ P ∉ S.Sf, gJ P) * 1 := by simp
      _ = (∏ᶠ P ∉ S.Sf, gJ P) *
          ((∏ᶠ P ∉ S.Sf, gI P)⁻¹ * ∏ᶠ P ∉ S.Sf, gI P) := by
            rw [inv_mul_cancel₀ (by
              have htotal : (∏ᶠ P, gI P) ≠ 0 := by
                apply finprod_ne_zero
                intro P
                by_cases hdiv : P.asIdeal ∣ I
                · simp only [gI, if_pos hdiv]
                  exact zpow_ne_zero _ (Units.ne_zero (reflectionNodeAux_rf_symbolUnit D P (a : F)))
                · simp [gI, hdiv]
              intro hz
              apply htotal
              rw [hIall, hz])]
      _ = ((∏ᶠ P ∉ S.Sf, gJ P) *
          (∏ᶠ P ∉ S.Sf, gI P)⁻¹) * ∏ᶠ P ∉ S.Sf, gI P := by rw [mul_assoc]
      _ = 1 * ∏ᶠ P ∉ S.Sf, gI P := by rw [h]
      _ = ∏ᶠ P ∉ S.Sf, gI P := by simp
  calc
    ArtinPrimitiveRoots.A1.chiIdealPow D J (b : F) 1 = ∏ᶠ P, gJ P := hJχ
    _ = ∏ᶠ P ∉ S.Sf, gJ P := hJall
    _ = ∏ᶠ P ∉ S.Sf, gI P := hJoutIout
    _ = ∏ᶠ P, gI P := hIall.symm
    _ = ArtinPrimitiveRoots.A1.chiIdealPow D I (a : F) 1 := hIχ.symm



end ArtinPrimitiveRoots.A2

import ArtinPrimitiveRoots.A2.Reflection.MissingPart001
import ArtinPrimitiveRoots.A1.ThetaInterfaceMain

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

/-- A1/Theta producer obligation for the composite reflection input (02:606-625; 03:474-659;
04:51-65). Corrected by `sol-gate-a2b`: it supplies the split Gauss data and the complete setup,
including angular admissibility, without assuming a reflection estimate. -/
theorem reflectionSetup_exists (D : FieldData F) (S : SData F CE condη)
    (H : HilbertData F) (Bd : BData S H) (A : AddCharData F)
    (bc : BalancedChoices D S H Bd) (μ : ∀ v : FinPlace F, Theta.LocHaar v)
    (v0 : InfinitePlace F) :
    ∀ η Λ G : HeckeChar F, IsOfFinOrder η →
      (∀ v, v ∉ S.Sf → η.UnramifiedAt v) →
      (∀ x, ‖((Λ x : ℂˣ) : ℂ)‖ = 1) → HeckeChar.HasAngularType D Λ →
      IsOfFinOrder G →
      (∀ v, v ∉ S.Sf → Λ.UnramifiedAt v ∧ G.UnramifiedAt v ∧
        ∀ p : Fˣ, S.IsGen (p : F) v.asIdeal → Bd.Allowed p →
          gamma D S A 1 v.asIdeal p * gamma D S A 2 v.asIdeal p =
            -(Λ.primeValue v * G.primeValue v)) →
      Nonempty (ReflectionSetup D S H Bd A (vartheta Λ G η) bc μ v0) := by
  classical
  intro η Λ G hη hηram hΛunit hΛangular hG hGauss
  let ϑ : HeckeChar F := vartheta Λ G η
  have hΛram : ∀ v, v ∉ S.Sf → Λ.UnramifiedAt v := fun v hv => (hGauss v hv).1
  have hGram : ∀ v, v ∉ S.Sf → G.UnramifiedAt v := fun v hv => (hGauss v hv).2.1
  have hηunit : ∀ x, ‖((η x : ℂˣ) : ℂ)‖ = 1 :=
    reflectionAux_heckeChar_unitary_of_finOrder η hη
  have hGunit : ∀ x, ‖((G x : ℂˣ) : ℂ)‖ = 1 :=
    reflectionAux_heckeChar_unitary_of_finOrder G hG
  have hϑunit : ∀ x, ‖((ϑ x : ℂˣ) : ℂ)‖ = 1 := by
    intro x
    change ‖((((Λ x : ℂˣ)⁻¹ * (G x : ℂˣ)⁻¹) * (η x : ℂˣ) : ℂˣ) : ℂ)‖ = 1
    simp [Units.val_mul, Units.val_inv, norm_mul, norm_inv,
      hΛunit x, hGunit x, hηunit x]
  have hϑram : ∀ v, v ∉ S.Sf → ϑ.UnramifiedAt v := by
    intro v hv u hu huinv
    change (Λ.loc v u)⁻¹ * (G.loc v u)⁻¹ * η.loc v u = 1
    rw [hΛram v hv u hu huinv, hGram v hv u hu huinv, hηram v hv u hu huinv]
    simp
  have hΛG : ∀ v, v ∉ S.Sf → ∀ p : Fˣ, S.IsGen (p : F) v.asIdeal → Bd.Allowed p →
      gamma D S A 1 v.asIdeal p * gamma D S A 2 v.asIdeal p =
        -(Λ.primeValue v * G.primeValue v) := fun v hv => (hGauss v hv).2.2
  have hVS := vartheta_S D S A H Bd η Λ G hηram hΛram hGram hη hG hΛunit hΛangular hΛG
  have hϑangular : HeckeChar.HasAngularType D ϑ := by
    intro w
    obtain ⟨m, hm, hangle⟩ := hVS.2.2.1 w
    have hwc : w.IsComplex := D.isTotallyComplex.isComplex w
    refine ⟨-m, ?_, ?_⟩
    · rcases hm with hm | hm <;> simp [hm]
    · intro z
      let zInf : w.Completionˣ := Units.map
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc).symm.toMonoidHom z
      let zInf' (w' : InfinitePlace F) : w'.Completionˣ := Units.map
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (D.isTotallyComplex.isComplex w')).symm.toMonoidHom
          (S.compC w' (S.atComplex w z))
      let g (w' : InfinitePlace F) : ℂ :=
        (((ϑ.locInf w' (zInf' w'))⁻¹ : ℂˣ) : ℂ)
      have hmap : zInf' w = zInf := by
        apply Units.ext
        simp [zInf', zInf, SData.atComplex, SData.compC]
      have hfinite :
          ∏ v : S.Sf,
            (((ϑ.loc v (S.compU v (S.atComplex w z)))⁻¹ : ℂˣ) : ℂ) = 1 := by
        apply Fintype.prod_eq_one
        intro v
        have hU : S.compU v (S.atComplex w z) = 1 := by
          apply Units.ext
          simp [SData.atComplex, SData.compU]
        rw [hU]
        simp [HeckeChar.loc]
      have hcomplex : ∏ w' : InfinitePlace F, g w' =
          (((ϑ.locInf w zInf)⁻¹ : ℂˣ) : ℂ) := by
        rw [Fintype.prod_eq_single w]
        · simp [g, hmap]
        · intro w' hne
          have hC : S.compC w' (S.atComplex w z) = 1 := by
            apply Units.ext
            simp [SData.atComplex, SData.compC, hne]
          simp [g, zInf', hC]
      have hLS : S.LS ϑ (S.atComplex w z) =
          (((ϑ.locInf w zInf)⁻¹ : ℂˣ) : ℂ) := by
        unfold SData.LS
        rw [hfinite]
        simp_rw [dif_pos (D.isTotallyComplex.isComplex _)]
        rw [hcomplex]
        simp
      have hval := hangle z
      rw [hLS] at hval
      have hval' : ((ϑ.locInf w zInf : ℂˣ) : ℂ)⁻¹ =
          ((z : ℂ) / ‖(z : ℂ)‖) ^ m := by simpa using hval
      have hlocal : ((ϑ.locInf w zInf : ℂˣ) : ℂ) =
          ((z : ℂ) / ‖(z : ℂ)‖) ^ (-m) := by
        calc
          ((ϑ.locInf w zInf : ℂˣ) : ℂ) =
              ((((ϑ.locInf w zInf : ℂˣ) : ℂ)⁻¹)⁻¹) := by simp
          _ = (((z : ℂ) / ‖(z : ℂ)‖) ^ m)⁻¹ := congrArg Inv.inv hval'
          _ = ((z : ℂ) / ‖(z : ℂ)‖) ^ (-m) := by rw [← zpow_neg]
      exact hlocal
  obtain ⟨E⟩ := exteriorArithmetic_exists D S H Bd bc
  obtain ⟨Sh⟩ := sheetGeometry_exists D S μ v0
  obtain ⟨Chars⟩ := reflectionCharacters_exists D S H Bd bc ϑ hϑunit hϑram hϑangular
  obtain ⟨Pair⟩ := classPairing_exists D S H
  letI : Fintype (UnitSix S) := Sh.unitSixFinite
  let family : Finset (SChar S) := Finset.univ.image Chars.L
  have hmem : ∀ u, Chars.L u ∈ family := by
    intro u
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
  obtain ⟨P, hRP, hfamily⟩ := A1.theta_interface D S H A
  let T : ThetaFamily P.tc family := Classical.choice (hfamily family)
  rcases T.U_spec with ⟨hUo, hUc, hU1, _, hUunit, _, _⟩
  letI : IsTotallyComplex F := D.isTotallyComplex
  obtain ⟨C₀, A₀, hC₀, hA₀, hMellin, K, hKsmooth, hKbounds, hKgaussian, hKmellin⟩ :=
    Theta.gaussian_smoothing S μ v0 T.U hUo hUc hU1 hUunit T.cS T.cS_pos
  let h6 (u : UnitSix S) := T.T6 (Chars.L u) (hmem u)
  let rotJ (u : UnitSix S) : ℕ := Classical.choose (h6 u)
  let hffExists (u : UnitSix S) := Classical.choose_spec (h6 u)
  let rotFF (u : UnitSix S) : Fin (rotJ u) → (v : S.Sf) → v.1.adicCompletion F → ℂ :=
    Classical.choose (hffExists u)
  let hfcExists (u : UnitSix S) := Classical.choose_spec (hffExists u)
  let rotFC (u : UnitSix S) : Fin (rotJ u) → InfinitePlace F → ℂ → ℂ :=
    Classical.choose (hfcExists u)
  let rotData (u : UnitSix S) := Classical.choose_spec (hfcExists u)
  let rotated : UnitSix S → RotatedPresentation S T.δ := fun u =>
    ⟨rotJ u, rotFF u, rotFC u, (rotData u).1, (rotData u).2.1⟩
  have hrotated_eq : ∀ u y,
      T.WS (Chars.L u) (P.tc.aS y * P.tc.wS) =
        Theta.sumProd S (rotated u).J (rotated u).ff (rotated u).fc (y : S.FS) := by
    intro u y
    have hWS := (rotData u).2.2 y
    simpa only [Theta.sumProd] using hWS
  refine ⟨{
    vartheta_unitary := hϑunit
    vartheta_unramified := hϑram
    vartheta_angular := hϑangular
    vartheta_generator := ?_
    exterior := E
    sheets := Sh
    chars := Chars
    pairing := Pair
    C := P.tc
    family := family
    T := T
    mem_family := hmem
    rotated := rotated
    rotated_eq := hrotated_eq
    K := K
    K_smooth := hKsmooth
    K_moments := reflectionAux_reflection_kernel_moments K hKsmooth hKbounds
    K_bounds := hKbounds
    K_gaussian := hKgaussian
  }⟩
  · intro I
    exact hVS.1 I.1 (bc.gen I) I.2 (bc.gen_spec I).1

end ArtinPrimitiveRoots.A2

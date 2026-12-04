import ArtinPrimitiveRoots.A2.Reflection.MissingPart027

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
theorem reflectionAux_rf_local_maskTau_gaussSum
    (D : FieldData F) (S : SData F CE condη) (A : AddCharData F)
    (v : FinPlace F) (p : Fˣ) (χ : MulChar (𝓞 F ⧸ v.asIdeal) ℂ)
    (ψ : AddChar (𝓞 F ⧸ v.asIdeal) ℂ)
    (hχval : ∀ x, χ x = chiPow D v (algebraMap (𝓞 F) F x.out) 1)
    (hψval : ∀ t x, ψ (t * x) = A.ψ v (algebraMap F _
      (algebraMap (𝓞 F) F x.out * algebraMap (𝓞 F) F t.out / (p : F))))
    (j : Fin 6) :
    letI := ArtinPrimitiveRoots.A2.bridgeResidueField v
    letI := ArtinPrimitiveRoots.A2.bridgeResidueFintype v
    maskTau D A v p j = gaussSum (χ ^ (-(j.1 : ℤ))) ψ := by
  classical
  letI := ArtinPrimitiveRoots.A2.bridgeResidueField v
  letI := ArtinPrimitiveRoots.A2.bridgeResidueFintype v
  let SB := ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S
  have hres (x : 𝓞 F ⧸ v.asIdeal) : residue v (algebraMap (𝓞 F) F x.out) = x := by
    simpa using SB.residue_algebraMap v x.out
  have hphase (t x : 𝓞 F ⧸ v.asIdeal) :
      maskPhase A v p t x = ψ (t * x) := by
    unfold maskPhase
    exact (hψval t x).symm
  have hfinsum := ArtinPrimitiveRoots.A2.a2_bridge_FINITE_CHAR_finsum v
    (fun x : 𝓞 F ⧸ v.asIdeal => if x = 0 then 0 else
      chi D v (algebraMap (𝓞 F) F x.out) ^ (-(j.1 : ℤ)) *
        maskPhase A v p 1 x)
  unfold maskTau
  rw [hfinsum]
  change (∑ x : 𝓞 F ⧸ v.asIdeal, if x = 0 then 0 else
      chi D v (algebraMap (𝓞 F) F x.out) ^ (-(j.1 : ℤ)) * maskPhase A v p 1 x) =
    ∑ x : 𝓞 F ⧸ v.asIdeal, (χ ^ (-(j.1 : ℤ))) x * ψ x
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x = 0
  · subst x
    have hchiZero : (χ ^ (-(j.1 : ℤ))) (0 : 𝓞 F ⧸ v.asIdeal) = 0 :=
      MulChar.map_nonunit _ (by simp : ¬ IsUnit (0 : 𝓞 F ⧸ v.asIdeal))
    calc
      (if (0 : 𝓞 F ⧸ v.asIdeal) = 0 then 0 else
          chi D v (algebraMap (𝓞 F) F (Quotient.out 0)) ^ (-(j.1 : ℤ)) *
            maskPhase A v p 1 0) = 0 := by simp
      _ = (χ ^ (-(j.1 : ℤ))) 0 * ψ 0 := by
        rw [hchiZero]
        simp
  · have hresne : residue v (algebraMap (𝓞 F) F x.out) ≠ 0 := by rw [hres]; exact hx
    have hcoeff : chi D v (algebraMap (𝓞 F) F x.out) ^ (-(j.1 : ℤ)) =
        (χ ^ (-(j.1 : ℤ))) x := by
      calc
        _ = chiPow D v (algebraMap (𝓞 F) F x.out) (-(j.1 : ℤ)) :=
          (SB.chiPow_nonzero v _ _ hresne).symm
        _ = (χ ^ (-(j.1 : ℤ))) x :=
          (reflectionAux_rf_local_mulchar_zpow_eval D S v χ hχval (-(j.1 : ℤ)) x).symm
    simp only [if_neg hx]
    rw [hcoeff, hphase]
    simp

theorem reflectionAux_rf_gauss_sum_norm
    {K : Type*} [Field K] [Fintype K] (χ : MulChar K ℂ) (ψ : AddChar K ℂ)
    (hχ : χ ≠ 1) (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ = Real.sqrt (Fintype.card K : ℝ) := by
  have hsq := reflectionAux_rf_gauss_sum_norm_sq χ ψ hχ hψ
  have hqpos : 0 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsqrtpos : 0 < Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_pos.2 hqpos
  have hsqrtsq : (Real.sqrt (Fintype.card K : ℝ)) ^ 2 =
      (Fintype.card K : ℝ) := Real.sq_sqrt hqpos.le
  have hsumpos : 0 < ‖gaussSum χ ψ‖ + Real.sqrt (Fintype.card K : ℝ) :=
    add_pos_of_nonneg_of_pos (norm_nonneg _) hsqrtpos
  have hprod :
      (‖gaussSum χ ψ‖ - Real.sqrt (Fintype.card K : ℝ)) *
        (‖gaussSum χ ψ‖ + Real.sqrt (Fintype.card K : ℝ)) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hprod with hdiff | hsum
  · linarith
  · exact (False.elim (ne_of_gt hsumpos hsum))

def reflectionAux_rf_localResidueInversion
    {K : Type*} [Field K] (a x : K) : K :=
  if hx : x = 0 then 0 else a / x

theorem reflectionAux_rf_localResidueInversion_involutive
    {K : Type*} [Field K] (a : K) (ha : a ≠ 0) :
    Function.Involutive (reflectionAux_rf_localResidueInversion a) := by
  classical
  intro x
  by_cases hx : x = 0
  · simp [reflectionAux_rf_localResidueInversion, hx]
  · have hphi : reflectionAux_rf_localResidueInversion a x = a / x := by
      simp [reflectionAux_rf_localResidueInversion, hx]
    have hyne : a / x ≠ 0 := div_ne_zero ha hx
    have houter : reflectionAux_rf_localResidueInversion a (a / x) = a / (a / x) := by
      change (if h : a / x = 0 then 0 else a / (a / x)) = a / (a / x)
      exact if_neg hyne
    calc
      reflectionAux_rf_localResidueInversion a (reflectionAux_rf_localResidueInversion a x) =
          reflectionAux_rf_localResidueInversion a (a / x) := congrArg (reflectionAux_rf_localResidueInversion a) hphi
      _ = a / (a / x) := houter
      _ = x := by field_simp [ha, hx]

theorem reflectionAux_rf_localResidueInversion_of_mul_eq
    {K : Type*} [Field K] (a : K) (ha : a ≠ 0)
    (x : K) (hx : x ≠ 0) (y : K) (hy : y ≠ 0)
    (hxy : y * x = a) :
    y = reflectionAux_rf_localResidueInversion a x := by
  have hphi : reflectionAux_rf_localResidueInversion a x = a / x := by
    change (if h : x = 0 then 0 else a / x) = a / x
    exact if_neg hx
  rw [hphi]
  apply (eq_div_iff hx).2
  exact hxy

theorem reflectionAux_rf_localOmega_numerator_maskTau
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (v : FinPlace F)
    (hv : v ∉ S.Sf) (ψ : AddChar (𝓞 F ⧸ v.asIdeal) ℂ)
    (hψval : ∀ a b, ψ (a * b) = A.ψ v (algebraMap F _
      (algebraMap (𝓞 F) F b.out * algebraMap (𝓞 F) F a.out /
        (primeGen R v : F)))) :
    (∑ᶠ x : 𝓞 F ⧸ v.asIdeal, chiPow D v
      (algebraMap (𝓞 F) F x.out) 3 *
        A.ψ v (algebraMap F _
          (algebraMap (𝓞 F) F x.out / (primeGen R v : F)))) =
      maskTau D A v (primeGen R v) 3 := by
  classical
  letI := ArtinPrimitiveRoots.A2.bridgeResidueField v
  let SB := ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S
  have hres (x : 𝓞 F ⧸ v.asIdeal) : residue v
      (algebraMap (𝓞 F) F x.out) = x := by
    simpa using SB.residue_algebraMap v x.out
  have hpoint (x : 𝓞 F ⧸ v.asIdeal) :
      chiPow D v (algebraMap (𝓞 F) F x.out) 3 *
          A.ψ v (algebraMap F _
            (algebraMap (𝓞 F) F x.out / (primeGen R v : F))) =
        if x = 0 then 0 else
          chi D v (algebraMap (𝓞 F) F x.out) ^ (-(3 : ℤ)) *
            maskPhase A v (primeGen R v) 1 x := by
    by_cases hx : x = 0
    · subst x
      have hres0 : residue v
          (algebraMap (𝓞 F) F (0 : 𝓞 F ⧸ v.asIdeal).out) = 0 := by
        rw [SB.residue_algebraMap]
        simp
      have hχ0 := SB.chiPow_zero v _ 3 hres0
      simp [hχ0]
    · have hxrep : x.out ∉ v.asIdeal := reflectionAux_rf_local_residue_not_mem D S v x hx
      have hresne : residue v (algebraMap (𝓞 F) F x.out) ≠ 0 := by
        rw [hres x]
        exact hx
      have hχ6 := SB.chi_six v (algebraMap (𝓞 F) F x.out) hresne
      have hχne : chi D v (algebraMap (𝓞 F) F x.out) ≠ 0 := by
        intro hzero
        rw [hzero] at hχ6
        norm_num at hχ6
      have hχ6z : chi D v (algebraMap (𝓞 F) F x.out) ^ (6 : ℤ) = 1 := by
        simpa using hχ6
      have hchiPow3 : chiPow D v (algebraMap (𝓞 F) F x.out) 3 =
          chi D v (algebraMap (𝓞 F) F x.out) ^ (-(3 : ℤ)) := by
        rw [SB.chiPow_nonzero v _ (3 : ℤ) hresne]
        calc
          chi D v (algebraMap (𝓞 F) F x.out) ^ (3 : ℤ) =
              chi D v (algebraMap (𝓞 F) F x.out) ^ ((-3 : ℤ) + 6) := by
                congr 1 <;> norm_num
          _ = chi D v (algebraMap (𝓞 F) F x.out) ^ (-3 : ℤ) *
              chi D v (algebraMap (𝓞 F) F x.out) ^ (6 : ℤ) :=
                zpow_add₀ hχne _ _
          _ = _ := by rw [hχ6z]; simp
      have hphase : A.ψ v (algebraMap F _
          (algebraMap (𝓞 F) F x.out / (primeGen R v : F))) = ψ x := by
        have hmk : Ideal.Quotient.mk v.asIdeal x.out = x := by
          calc
            Ideal.Quotient.mk v.asIdeal x.out = residue v
                (algebraMap (𝓞 F) F x.out) := (SB.residue_algebraMap v x.out).symm
            _ = x := hres x
        simpa [hmk] using
          (reflectionAux_rf_local_addchar_out_phase R v hv ψ hψval x.out hxrep).symm
      have hmask : maskPhase A v (primeGen R v) 1 x = ψ x := by
        unfold maskPhase
        simpa using (hψval 1 x).symm
      simp only [if_neg hx]
      rw [hphase, hmask, hchiPow3]
  calc
    (∑ᶠ x : 𝓞 F ⧸ v.asIdeal, chiPow D v
        (algebraMap (𝓞 F) F x.out) 3 *
          A.ψ v (algebraMap F _
            (algebraMap (𝓞 F) F x.out / (primeGen R v : F)))) =
        ∑ᶠ x : 𝓞 F ⧸ v.asIdeal,
          if x = 0 then 0 else
            chi D v (algebraMap (𝓞 F) F x.out) ^ (-(3 : ℤ)) *
              maskPhase A v (primeGen R v) 1 x :=
          finsum_congr hpoint
    _ = maskTau D A v (primeGen R v) 3 := by
      unfold maskTau
      rfl


end Reflection

end ArtinPrimitiveRoots.A2

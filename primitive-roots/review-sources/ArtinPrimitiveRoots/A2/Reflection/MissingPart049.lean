import ArtinPrimitiveRoots.A2.Reflection.MissingPart048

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
variable {R}
variable (R)
theorem reflectionAux_rf_reflected_dirichlet_mass
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (f : S.ExtIdeal) (σ : ℝ) (hσ : 1 / 2 < σ) :
    Summable (reflectedDirichletTerm R f σ) ∧
      (∑' p, reflectedDirichletTerm R f σ p) ≤
        sphericalMajorant (S := S) σ * Eideal R f σ := by
  classical
  let aMass : {a : S.ExtIdeal // activeNumerator R f a} → ℝ := fun a =>
    betaIdeal R f a.1 * qI a.1.1 ^ (-σ)
  let cnMass : S.SqfExtIdeal × S.ExtIdeal → ℝ := fun p =>
    qI p.1.1 ^ (-1 / 2 - σ) * qI p.2.1 ^ (-1 - 3 * σ)
  have hpos (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) : 0 < qI I := by
    unfold qI
    exact_mod_cast (Nat.pos_of_ne_zero (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)))
  have hnonneg (I : Ideal (𝓞 F)) : 0 ≤ qI I := by
    unfold qI
    exact Nat.cast_nonneg _
  have hsplit
      (p : {a : S.ExtIdeal // activeNumerator R f a} × S.SqfExtIdeal × S.ExtIdeal) :
      reflectedDirichletTerm R f σ p = aMass p.1 * cnMass p.2 := by
    have ha : 0 < qI p.1.1.1 := hpos p.1.1.1 p.1.1.property.1
    have hc : 0 < qI p.2.1.1 := hpos p.2.1.1 p.2.1.property.1.1
    have hn : 0 < qI p.2.2.1 := hpos p.2.2.1 p.2.2.property.1
    have hn3 : (qI p.2.2.1 ^ (3 : ℕ)) ^ (-σ) = qI p.2.2.1 ^ (-3 * σ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
      congr 1
      ring
    have hpower : (qI p.1.1.1 * qI p.2.1.1 * qI p.2.2.1 ^ (3 : ℕ)) ^ (-σ) =
        qI p.1.1.1 ^ (-σ) * qI p.2.1.1 ^ (-σ) * qI p.2.2.1 ^ (-3 * σ) := by
      rw [Real.mul_rpow (mul_nonneg ha.le hc.le) (pow_nonneg hn.le 3),
        Real.mul_rpow ha.le hc.le, hn3]
    have hcAdd : qI p.2.1.1 ^ (-(1 / 2 : ℝ)) * qI p.2.1.1 ^ (-σ) =
        qI p.2.1.1 ^ (-1 / 2 - σ) := by
      rw [← Real.rpow_add hc]
      congr 1
      ring
    have hnAdd : (qI p.2.2.1)⁻¹ * qI p.2.2.1 ^ (-3 * σ) =
        qI p.2.2.1 ^ (-1 - 3 * σ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn]
      congr 1
      ring
    dsimp only [reflectedDirichletTerm, aMass, cnMass]
    rw [hpower, ← hcAdd, ← hnAdd, div_eq_mul_inv]
    ring
  have haMass := reflectionAux_rf_active_numerator_mass R f σ (by linarith : 0 ≤ σ)
  have hcnMass : Summable cnMass := ((rf_forward_assembly R).2 σ hσ).1
  have haNonneg (a : {a : S.ExtIdeal // activeNumerator R f a}) : 0 ≤ aMass a :=
    mul_nonneg (reflectionAux_rf_betaIdeal_nonneg R f a.1) (Real.rpow_nonneg (hnonneg a.1.1) _)
  have hcnNonneg (p : S.SqfExtIdeal × S.ExtIdeal) : 0 ≤ cnMass p :=
    mul_nonneg (Real.rpow_nonneg (hnonneg p.1.1) _)
      (Real.rpow_nonneg (hnonneg p.2.1) _)
  have hprod : Summable (fun p :
      {a : S.ExtIdeal // activeNumerator R f a} × S.SqfExtIdeal × S.ExtIdeal =>
        aMass p.1 * cnMass p.2) :=
    haMass.1.mul_of_nonneg hcnMass haNonneg hcnNonneg
  have hsum : (∑' p, reflectedDirichletTerm R f σ p) =
      (∑' a, aMass a) * (∑' p, cnMass p) := by
    calc
      _ = ∑' p : {a : S.ExtIdeal // activeNumerator R f a} × S.SqfExtIdeal × S.ExtIdeal,
          aMass p.1 * cnMass p.2 := tsum_congr hsplit
      _ = (∑' a, aMass a) * (∑' p, cnMass p) :=
        (haMass.1.tsum_mul_tsum hcnMass hprod).symm
  constructor
  · exact hprod.congr (fun p => (hsplit p).symm)
  · calc
      (∑' p, reflectedDirichletTerm R f σ p) =
          (∑' a, aMass a) * (∑' p, cnMass p) := hsum
      _ ≤ Eideal R f σ * (∑' p, cnMass p) :=
        mul_le_mul_of_nonneg_right haMass.2 (tsum_nonneg hcnNonneg)
      _ = sphericalMajorant (S := S) σ * Eideal R f σ := mul_comm _ _

theorem reflectionAux_rf_profile_abs_analysis
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (u : UnitSix S) :
    (∀ x : ℝ, 0 < x → 0 ≤ profileAbs R u x) ∧
      ∀ x : ℝ, 0 < x →
        IntegrableOn (fun T : ℝ => ‖R.K T‖ * profileAbs R u (x / T) / T) (Set.Ioi 0) := by
  classical
  have hff : ∀ ℓ v, SheetHypFin v.1 R.T.δ ((R.rotated u).ff ℓ v) :=
    (R.rotated u).finite_bound
  have hfc : ∀ ℓ w, SheetHypC R.T.δ ((R.rotated u).fc ℓ w) :=
    (R.rotated u).complex_bound
  constructor
  · intro x hx
    have hInt : Integrable (onUnits (fun y => (rotatedAbs R u y : ℂ))) (R.sheets.sheet x) :=
      a2_bridge_ANALYSIS (G := R.sheets) R.T.δ R.T.δ_pos
        (R.rotated u).J (R.rotated u).ff (R.rotated u).fc hff hfc x hx
    have hRe : (∫ y, onUnits (fun y => (rotatedAbs R u y : ℂ)) y
        ∂(R.sheets.sheet x)).re =
        ∫ y, (onUnits (fun y => (rotatedAbs R u y : ℂ)) y).re ∂(R.sheets.sheet x) :=
      (integral_re hInt).symm
    unfold profileAbs sheetIntegral
    rw [hRe]
    apply integral_nonneg
    intro y
    by_cases hy : IsUnit y
    · simp only [onUnits, dif_pos hy, Complex.ofReal_re]
      unfold rotatedAbs
      apply Finset.sum_nonneg
      intro ℓ hℓ
      exact mul_nonneg (Finset.prod_nonneg (fun v _ => norm_nonneg _))
        (Finset.prod_nonneg (fun w _ => norm_nonneg _))
    · simp [onUnits, hy]
  · intro x hx
    let m : S.FSˣ → ℂ := fun _ => 1
    have hm : Theta.SheetMultiplier S (onUnits m) := by
      refine ⟨R.chars.L u, 0, (fun _ => 1), ⟨1, ?_⟩, ?_⟩
      · intro κ
        simp
      · intro y
        have hy : IsUnit (y : S.FS) := Units.isUnit y
        simp [m, onUnits, hy]
    have hKmeas : AEStronglyMeasurable R.K (volume.restrict (Set.Ioi (0 : ℝ))) :=
      R.K_smooth.continuousOn.aestronglyMeasurable measurableSet_Ioi
    exact (a2_bridge_ANALYSIS_convolution (G := R.sheets) R.T.δ R.T.δ_pos
      (R.rotated u).J (R.rotated u).ff (R.rotated u).fc hff hfc
      R.K hKmeas R.K_moments m hm x hx).1

theorem reflectionAux_rf_profile_absolute_series
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (σ : ℝ) (hσ : 1 / 2 < σ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ι : Type) [Countable ι] (q a : ι → ℝ),
        (∀ i, 0 < q i) → (∀ i, 0 ≤ a i) →
        Summable (fun i => a i * q i ^ (-σ)) →
        ∀ u t, 0 < t →
          IntegrableOn (fun T : ℝ => ‖R.K T‖ *
            (∑' i, a i * profileAbs R u (q i / (t * T))) / T) (Set.Ioi 0) ∧
          (∫ T in Set.Ioi (0 : ℝ), ‖R.K T‖ *
            (∑' i, a i * profileAbs R u (q i / (t * T))) / T) ≤
              C * t ^ σ * Theta.absMoment R.K σ * ∑' i, a i * q i ^ (-σ) := by
  classical
  obtain ⟨C, hC, hProfile⟩ := (rf_profile_bound R).2.2 σ hσ
  refine ⟨C, hC, ?_⟩
  intro ι hι q a hq ha hsum u t ht
  let νT := volume.restrict (Set.Ioi (0 : ℝ))
  let mass : ℝ := ∑' i, a i * q i ^ (-σ)
  let f : ι → ℝ → ℝ := fun i T =>
    (‖R.K T‖ / T) * (a i * profileAbs R u (q i / (t * T)))
  let g : ℝ → ℝ := fun T =>
    ‖R.K T‖ * (∑' i, a i * profileAbs R u (q i / (t * T))) / T
  let majorant : ℝ → ℝ := fun T =>
    (C * t ^ σ * mass) * (‖R.K T‖ * T ^ σ / T)
  have hf (i : ι) : Integrable (f i) νT := by
    have hi := (reflectionAux_rf_profile_abs_analysis R u).2 (q i / t) (div_pos (hq i) ht)
    convert hi.const_mul (a i) using 1
    funext T
    dsimp only [f]
    rw [div_div]
    ring
  have hfg : (fun T => ∑' i, f i T) = g := by
    funext T
    dsimp only [f, g]
    rw [tsum_mul_left]
    ring
  have hgMeas : AEStronglyMeasurable g νT := by
    rw [← hfg]
    exact AEStronglyMeasurable.tsum (fun i => (hf i).aestronglyMeasurable)
  have hdom (T : ℝ) (hT : 0 < T) : 0 ≤ g T ∧ g T ≤ majorant T := by
    have harg (i : ι) : 0 < q i / (t * T) := div_pos (hq i) (mul_pos ht hT)
    have hpow (i : ι) : (q i / (t * T)) ^ (-σ) =
        t ^ σ * T ^ σ * q i ^ (-σ) := by
      rw [Real.div_rpow (hq i).le (mul_pos ht hT).le,
        Real.mul_rpow ht.le hT.le, Real.rpow_neg ht.le σ, Real.rpow_neg hT.le σ]
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    let b : ι → ℝ := fun i => (C * t ^ σ * T ^ σ) * (a i * q i ^ (-σ))
    have hb : Summable b := hsum.mul_left (C * t ^ σ * T ^ σ)
    have hnonneg (i : ι) : 0 ≤ a i * profileAbs R u (q i / (t * T)) :=
      mul_nonneg (ha i) ((reflectionAux_rf_profile_abs_analysis R u).1 _ (harg i))
    have hle (i : ι) : a i * profileAbs R u (q i / (t * T)) ≤ b i := by
      calc
        _ ≤ a i * (C * (q i / (t * T)) ^ (-σ)) :=
          mul_le_mul_of_nonneg_left (hProfile u _ (harg i)) (ha i)
        _ = b i := by rw [hpow]; dsimp only [b]; ring
    have hseries : Summable (fun i => a i * profileAbs R u (q i / (t * T))) :=
      Summable.of_nonneg_of_le hnonneg hle hb
    have hmass : (∑' i, a i * profileAbs R u (q i / (t * T))) ≤
        C * t ^ σ * T ^ σ * mass := by
      calc
        _ ≤ ∑' i, b i := hseries.tsum_le_tsum hle hb
        _ = C * t ^ σ * T ^ σ * mass := by dsimp only [b, mass]; rw [tsum_mul_left]
    have hkernel : 0 ≤ ‖R.K T‖ / T := div_nonneg (norm_nonneg _) hT.le
    constructor
    · dsimp only [g]
      exact div_nonneg (mul_nonneg (norm_nonneg _) (tsum_nonneg hnonneg)) hT.le
    · calc
        g T = (‖R.K T‖ / T) * (∑' i, a i * profileAbs R u (q i / (t * T))) := by
          dsimp only [g]
          ring
        _ ≤ (‖R.K T‖ / T) * (C * t ^ σ * T ^ σ * mass) :=
          mul_le_mul_of_nonneg_left hmass hkernel
        _ = majorant T := by dsimp only [majorant]; ring
  have hmajorant : Integrable majorant νT :=
    (R.K_moments σ).const_mul (C * t ^ σ * mass)
  have hg : Integrable g νT := by
    apply hmajorant.mono' hgMeas
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
    rw [Real.norm_eq_abs, abs_of_nonneg (hdom T hT).1]
    exact (hdom T hT).2
  refine ⟨hg, ?_⟩
  change (∫ T, g T ∂νT) ≤ C * t ^ σ * Theta.absMoment R.K σ * mass
  calc
    _ ≤ ∫ T, majorant T ∂νT := by
      apply integral_mono_ae hg hmajorant
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
      exact (hdom T hT).2
    _ = C * t ^ σ * Theta.absMoment R.K σ * mass := by
      dsimp only [majorant, νT]
      rw [integral_const_mul]
      unfold Theta.absMoment
      ring


end Reflection

end ArtinPrimitiveRoots.A2

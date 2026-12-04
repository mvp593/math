import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic040At0157
import ArtinPrimitiveRoots.A2.Reflection.MissingPart039
import ArtinPrimitiveRoots.A2.Reflection.MissingPart047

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
/-- rf:S-unfolding, 04:804–857. Inversion changes l to 1/l without a norm Jacobian. -/
theorem rf_S_unfolding : ∀ u ν l, 0 < l →
  let term := fun γ : Gamma S => omegaInt R l (fun y => bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ *
    sCocycle (D := D) (H := H) (S.diagU ((γ.1 : Fˣ) * ν)) y⁻¹ * rotated R u (S.diagU ((γ.1 : Fˣ) * ν) / y))
  Summable term ∧ (∑' γ, term γ) = (Lvalue R u (S.diagU ν))⁻¹ *
    ∑ ℓ : Fin (R.rotated u).J, profileH R u (cls (S.diagU ν)) ℓ (S.absS (S.diagU ν : S.FS) / l) := by
  classical
  intro u ν l hl
  let term : Gamma S → ℂ := fun γ => omegaInt R l (fun y => bCut (Bd := Bd) y *
    (Lvalue R u y)⁻¹ * sCocycle (D := D) (H := H)
      (S.diagU ((γ.1 : Fˣ) * ν)) y⁻¹ * rotated R u (S.diagU ((γ.1 : Fˣ) * ν) / y))
  change Summable term ∧ (∑' γ, term γ) = (Lvalue R u (S.diagU ν))⁻¹ *
    ∑ ℓ : Fin (R.rotated u).J, profileH R u (cls (S.diagU ν)) ℓ
      (S.absS (S.diagU ν : S.FS) / l)
  let κ : S.V := cls (S.diagU ν)
  let g : S.FSˣ → ℂ := fun y =>
    (if κ * (cls y)⁻¹ ∈ Bd.B then 1 else 0) *
      R.pairing.pair κ (cls y) ^ 2 * Lvalue R u y * rotated R u y
  let pull : S.FSˣ → ℂ := fun y => g (S.diagU ν / y)
  let orbit : Gamma S → ℂ := fun γ =>
    bridgeOmegaInt R.sheets l (fun y => pull (S.diagU (γ.1 : Fˣ) * y))
  let z : ℂ := (Lvalue R u (S.diagU ν))⁻¹
  have hprofile := reflectionAux_rf_S_profile_pullback R u ν l hl
  change Integrable (onUnits pull) (R.sheets.sheet l) ∧
    sheetIntegral R l pull = ∑ ℓ : Fin (R.rotated u).J,
      profileH R u κ ℓ (S.absS (S.diagU ν : S.FS) / l) at hprofile
  have hunfold := a2_bridge_SHEET_unfold (G := R.sheets) l hl pull hprofile.1
  have horbit : Summable orbit := hunfold.2.1
  have horbitSum : (∑' γ, orbit γ) = sheetIntegral R l pull := hunfold.2.2
  have harg (γ : Gamma S) (y : S.FSˣ) :
      S.diagU ν / (S.diagU ((γ⁻¹).1 : Fˣ) * y) =
        S.diagU ((γ.1 : Fˣ) * ν) / y := by
    have hco : ((γ⁻¹).1 : Fˣ) = (γ.1 : Fˣ)⁻¹ := rfl
    rw [hco, map_inv, map_mul]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ac_rfl
  have hpoint (γ : Gamma S) (y : S.FSˣ) :
      bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ *
        sCocycle (D := D) (H := H) (S.diagU ((γ.1 : Fˣ) * ν)) y⁻¹ *
          rotated R u (S.diagU ((γ.1 : Fˣ) * ν) / y) =
      z * pull (S.diagU ((γ⁻¹).1 : Fˣ) * y) := by
    dsimp only [pull]
    rw [harg, reflectionAux_rf_S_orbit_multiplier R u γ ν y]
    dsimp only [z, g, κ]
    ring
  have hterm (γ : Gamma S) : term γ = z * orbit γ⁻¹ := by
    dsimp only [term, orbit, omegaInt, bridgeOmegaInt, omegaAt, bridgeOmegaAt]
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    by_cases hy : IsUnit y
    · simp only [onUnits, dif_pos hy]
      exact hpoint γ hy.unit
    · simp [onUnits, hy]
  have hinv : Summable (fun γ : Gamma S => orbit γ⁻¹) := by
    simpa only [Function.comp_def, Equiv.inv_apply] using
      ((Equiv.inv (Gamma S)).summable_iff).2 horbit
  constructor
  · exact (hinv.mul_left z).congr (fun γ => (hterm γ).symm)
  · calc
      (∑' γ, term γ) = ∑' γ : Gamma S, z * orbit γ⁻¹ := tsum_congr hterm
      _ = z * ∑' γ : Gamma S, orbit γ⁻¹ := hinv.tsum_mul_left z
      _ = z * ∑' γ : Gamma S, orbit γ :=
        congrArg (fun w : ℂ => z * w) ((Equiv.inv (Gamma S)).tsum_eq orbit)
      _ = z * sheetIntegral R l pull := congrArg (fun w : ℂ => z * w) horbitSum
      _ = (Lvalue R u (S.diagU ν))⁻¹ *
          ∑ ℓ : Fin (R.rotated u).J, profileH R u (cls (S.diagU ν)) ℓ
            (S.absS (S.diagU ν : S.FS) / l) :=
        congrArg (fun w : ℂ => z * w) hprofile.2
/-- Nonnegative reflected Dirichlet mass in 04:859–910. -/
def reflectedDirichletTerm (f : S.ExtIdeal) (σ : ℝ)
    (p : {a : S.ExtIdeal // activeNumerator R f a} × S.SqfExtIdeal × S.ExtIdeal) : ℝ :=
  betaIdeal R f p.1 * qI p.2.1.1 ^ (-(1 / 2 : ℝ)) / qI p.2.2.1 *
    (qI p.1.1.1 * qI p.2.1.1 * qI p.2.2.1 ^ 3) ^ (-σ)

theorem reflectionAux_rf_active_exponent_injective
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (f : S.ExtIdeal) :
    Function.Injective (fun a : {a : S.ExtIdeal // activeNumerator R f a} =>
      fun v : {v : FinPlace F // v ∈ R.exterior.support f} => idealExp v.1 a.1.1) := by
  classical
  intro a b hab
  have hexp (v : FinPlace F) : idealExp v a.1.1 = idealExp v b.1.1 := by
    by_cases hv : v ∈ R.exterior.support f
    · exact congrFun hab ⟨v, hv⟩
    · have hva : v ∉ R.exterior.support a.1 := by
        intro h
        exact hv (a.property.1 v h)
      have hvb : v ∉ R.exterior.support b.1 := by
        intro h
        exact hv (b.property.1 v h)
      rw [reflectionAux_rf_idealExp_zero_of_not_support R v a.1 hva,
        reflectionAux_rf_idealExp_zero_of_not_support R v b.1 hvb]
  have ha0 : a.1.1 ≠ 0 := by
    simpa only [Ideal.zero_eq_bot] using a.1.property.1
  have hb0 : b.1.1 ≠ 0 := by
    simpa only [Ideal.zero_eq_bot] using b.1.property.1
  apply Subtype.ext
  apply Subtype.ext
  calc
    a.1.1 = ∏ᶠ v : FinPlace F, v.maxPowDividing a.1.1 :=
      (Ideal.finprod_heightOneSpectrum_factorization ha0).symm
    _ = ∏ᶠ v : FinPlace F, v.maxPowDividing b.1.1 := by
      apply finprod_congr
      intro v
      change v.asIdeal ^ idealExp v a.1.1 = v.asIdeal ^ idealExp v b.1.1
      rw [hexp v]
    _ = b.1.1 := Ideal.finprod_heightOneSpectrum_factorization hb0

theorem reflectionAux_rf_active_numerator_weight
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (f : S.ExtIdeal) (σ : ℝ) (a : {a : S.ExtIdeal // activeNumerator R f a}) :
    betaIdeal R f a.1 * qI a.1.1 ^ (-σ) =
      ∏ v : {v : FinPlace F // v ∈ R.exterior.support f},
        betaPrime (qI v.1.asIdeal) (qI_prime_gt_one v.1) (idealExp v.1 a.1.1) *
          qI v.1.asIdeal ^ (-σ * (idealExp v.1 a.1.1 : ℝ)) := by
  classical
  let s : Finset (FinPlace F) := R.exterior.support f
  have ha0 : a.1.1 ≠ 0 := by
    simpa only [Ideal.zero_eq_bot] using a.1.property.1
  have hsupp : Function.mulSupport (fun v : FinPlace F => v.maxPowDividing a.1.1) ⊆ s := by
    intro v hv
    simp only [Function.mem_mulSupport] at hv
    by_contra hvf
    have hva : v ∉ R.exterior.support a.1 := by
      intro h
      exact hvf (a.property.1 v h)
    apply hv
    change v.asIdeal ^ idealExp v a.1.1 = 1
    rw [reflectionAux_rf_idealExp_zero_of_not_support R v a.1 hva, pow_zero]
  have hfac : a.1.1 = ∏ v ∈ s, v.asIdeal ^ idealExp v a.1.1 := by
    calc
      a.1.1 = ∏ᶠ v : FinPlace F, v.maxPowDividing a.1.1 :=
        (Ideal.finprod_heightOneSpectrum_factorization ha0).symm
      _ = ∏ v ∈ s, v.maxPowDividing a.1.1 :=
        finprod_eq_prod_of_mulSupport_subset _ hsupp
      _ = ∏ v ∈ s, v.asIdeal ^ idealExp v a.1.1 := rfl
  have hnorm : qI a.1.1 = ∏ v ∈ s, qI v.asIdeal ^ idealExp v a.1.1 := by
    have h := congrArg (fun I : Ideal (𝓞 F) => (Ideal.absNorm I : ℝ)) hfac
    simpa only [qI, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow] using h
  have hq (v : FinPlace F) : 0 ≤ qI v.asIdeal :=
    le_trans zero_le_one (qI_prime_gt_one v).le
  have hnormPower : qI a.1.1 ^ (-σ) =
      ∏ v ∈ s, qI v.asIdeal ^ (-σ * (idealExp v a.1.1 : ℝ)) := by
    rw [hnorm]
    calc
      (∏ v ∈ s, qI v.asIdeal ^ idealExp v a.1.1) ^ (-σ) =
          ∏ v ∈ s, (qI v.asIdeal ^ idealExp v a.1.1) ^ (-σ) := by
        exact (Real.finsetProd_rpow s (fun v => qI v.asIdeal ^ idealExp v a.1.1)
          (fun v _ => pow_nonneg (hq v) _)
          (-σ)).symm
      _ = ∏ v ∈ s, qI v.asIdeal ^ (-σ * (idealExp v a.1.1 : ℝ)) := by
        apply Finset.prod_congr rfl
        intro v hv
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hq v)]
        congr 1
        ring
  calc
    betaIdeal R f a.1 * qI a.1.1 ^ (-σ) =
        ∏ v ∈ s, betaPrime (qI v.asIdeal) (qI_prime_gt_one v) (idealExp v a.1.1) *
          qI v.asIdeal ^ (-σ * (idealExp v a.1.1 : ℝ)) := by
      change (∏ v ∈ s, betaPrime (qI v.asIdeal) (qI_prime_gt_one v) (idealExp v a.1.1)) *
        qI a.1.1 ^ (-σ) = _
      rw [hnormPower, Finset.prod_mul_distrib]
    _ = ∏ v : {v : FinPlace F // v ∈ R.exterior.support f},
        betaPrime (qI v.1.asIdeal) (qI_prime_gt_one v.1) (idealExp v.1 a.1.1) *
          qI v.1.asIdeal ^ (-σ * (idealExp v.1 a.1.1 : ℝ)) :=
      (Finset.prod_coe_sort s (fun v =>
        betaPrime (qI v.asIdeal) (qI_prime_gt_one v) (idealExp v a.1.1) *
          qI v.asIdeal ^ (-σ * (idealExp v a.1.1 : ℝ)))).symm

theorem reflectionAux_rf_active_numerator_mass
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (f : S.ExtIdeal) (σ : ℝ) (hσ : 0 ≤ σ) :
    Summable (fun a : {a : S.ExtIdeal // activeNumerator R f a} =>
      betaIdeal R f a.1 * qI a.1.1 ^ (-σ)) ∧
      (∑' a : {a : S.ExtIdeal // activeNumerator R f a},
        betaIdeal R f a.1 * qI a.1.1 ^ (-σ)) ≤ Eideal R f σ := by
  classical
  let V := {v : FinPlace F // v ∈ R.exterior.support f}
  let e : {a : S.ExtIdeal // activeNumerator R f a} → V → ℕ :=
    fun a v => idealExp v.1 a.1.1
  let w : V → ℕ → ℝ := fun v n =>
    betaPrime (qI v.1.asIdeal) (qI_prime_gt_one v.1) n *
      qI v.1.asIdeal ^ (-σ * (n : ℝ))
  let g : {a : S.ExtIdeal // activeNumerator R f a} → ℝ :=
    fun a => betaIdeal R f a.1 * qI a.1.1 ^ (-σ)
  have hinj : Function.Injective e := reflectionAux_rf_active_exponent_injective R f
  have hw (v : V) (n : ℕ) : 0 ≤ w v n :=
    mul_nonneg (reflectionAux_rf_betaPrime_nonneg v.1 n)
      (Real.rpow_nonneg (le_trans zero_le_one (qI_prime_gt_one v.1).le) _)
  have hlocal (v : V) : Summable (w v) :=
    ((rf_active_support_bounds R).2.2.1 v.1
      (R.exterior.support_exterior f v.1 v.2) σ hσ).1
  have hweight (a : {a : S.ExtIdeal // activeNumerator R f a}) :
      g a = ∏ v : V, w v (e a v) := reflectionAux_rf_active_numerator_weight R f σ a
  have hg (a : {a : S.ExtIdeal // activeNumerator R f a}) : 0 ≤ g a := by
    rw [hweight]
    exact Finset.prod_nonneg (fun v _ => hw v (e a v))
  have hprod : (∏ v : V, Eprime v.1 σ) = Eideal R f σ :=
    Finset.prod_coe_sort (R.exterior.support f) (fun v => Eprime v σ)
  have hbound (t : Finset {a : S.ExtIdeal // activeNumerator R f a}) :
      (∑ a ∈ t, g a) ≤ Eideal R f σ := by
    let box : V → Finset ℕ := fun v => t.image (fun a => e a v)
    have hsub : t.image e ⊆ Fintype.piFinset box := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      apply Fintype.mem_piFinset.mpr
      intro v
      exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    calc
      (∑ a ∈ t, g a) = ∑ a ∈ t, ∏ v : V, w v (e a v) :=
        Finset.sum_congr rfl (fun a _ => hweight a)
      _ = ∑ b ∈ t.image e, ∏ v : V, w v (b v) :=
        (Finset.sum_image (s := t) (f := fun b : V → ℕ => ∏ v : V, w v (b v))
          (fun a _ b _ hab => hinj hab)).symm
      _ ≤ ∑ b ∈ Fintype.piFinset box, ∏ v : V, w v (b v) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun b _ _ => Finset.prod_nonneg (fun v _ => hw v (b v)))
      _ = ∏ v : V, ∑ n ∈ box v, w v n := (Finset.prod_univ_sum box w).symm
      _ ≤ ∏ v : V, Eprime v.1 σ := by
        apply Finset.prod_le_prod₀
        · intro v hv
          exact Finset.sum_nonneg (fun n _ => hw v n)
        · intro v hv
          change (∑ n ∈ box v, w v n) ≤ ∑' n, w v n
          exact (hlocal v).sum_le_tsum (box v) (fun n _ => hw v n)
      _ = Eideal R f σ := hprod
  change Summable g ∧ (∑' a, g a) ≤ Eideal R f σ
  exact ⟨summable_of_sum_le hg hbound, Real.tsum_le_of_sum_le hg hbound⟩


end Reflection

end ArtinPrimitiveRoots.A2

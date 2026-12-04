import ArtinPrimitiveRoots.Theta.LocalWhitPart001

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1
open ArtinPrimitiveRoots.Proofs.TH_WHITTAKER

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-WHIT -/

section LocalWhit

open MeasureTheory Filter MonoidWithZeroHom

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

theorem localWhitAux_wh_section_bigcell_coordinate_vanishes
    (L : FinLocalCover D H v) (T : TorusRep D H v) (s : ℂ)
    (f : L.L → T.V) (hf : IsSection L T s f) (h1 : f 1 = 0)
    (m : ℕ) (hm : L.m0 ≤ m)
    (hright : ∀ g, ∀ k ∈ L.Kc m, f (g * k) = f g)
    (t : v.adicCompletion F) (ht : t ∉ ball v (-(m : ℤ))) :
    f (L.w * L.n (Multiplicative.ofAdd t)) = 0 := by
  have ht0 : t ≠ 0 := by
    intro ht0
    subst t
    exact ht (by simp [ball])
  have hval : WithZero.exp (m : ℤ) < Valued.v t := by
    have hnot : ¬ Valued.v t ≤ WithZero.exp (m : ℤ) := by
      simpa [ball] using ht
    exact lt_of_not_ge hnot
  have hvne : Valued.v t ≠ 0 := (Valuation.ne_zero_iff Valued.v).2 ht0
  have hvpos : 0 < Valued.v t := pos_iff_ne_zero.mpr hvne
  have hbpos : 0 < WithZero.exp (m : ℤ) :=
    pos_iff_ne_zero.mpr (WithZero.exp_ne_zero)
  have hinv : (Valued.v t)⁻¹ < (WithZero.exp (m : ℤ))⁻¹ :=
    (inv_lt_inv₀ hvpos hbpos).2 hval
  have htinv : (t⁻¹ : v.adicCompletion F) ∈ ball v (m : ℤ) := by
    change Valued.v t⁻¹ ≤ WithZero.exp (-(m : ℤ))
    apply le_of_lt
    calc
      Valued.v t⁻¹ = (Valued.v t)⁻¹ := Valuation.map_inv _ t
      _ < (WithZero.exp (m : ℤ))⁻¹ := hinv
      _ = WithZero.exp (-(m : ℤ)) := by rw [WithZero.exp_neg]
  let u : (v.adicCompletion F)ˣ := Units.mk0 t ht0
  have hBruhat : L.w * L.n (Multiplicative.ofAdd t) =
      L.n (Multiplicative.ofAdd ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)) *
        L.a (-(u⁻¹ * u⁻¹)) *
          L.nbar (Multiplicative.ofAdd
            ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)) := by
    simpa [u] using L.lift_wn u
  have hnbar : L.nbar (Multiplicative.ofAdd
      ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)) ∈ L.Kc m := by
    apply L.nbar_Kc m hm
    simpa [u] using htinv
  have hzeroNbar : f (L.nbar (Multiplicative.ofAdd
      ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F))) = 0 := by
    have h := hright 1 _ hnbar
    simpa [h1] using h
  calc
    f (L.w * L.n (Multiplicative.ofAdd t)) =
        ((absFin v (-(u⁻¹ * u⁻¹)) : ℂ) ^ ((1 : ℂ) / 2 + s)) •
          T.σa (-(u⁻¹ * u⁻¹))
            (f (L.nbar (Multiplicative.ofAdd
              ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)))) := by
        rw [hBruhat]
        exact hf.1 _ _ _
    _ = 0 := by rw [hzeroNbar]; simp

theorem localWhitAux_wh_adicIntegers_compact :
    IsCompact (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
  let K := v.adicCompletion F
  letI : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := F)).toEquiv
  have hproper : ProperSpace K :=
    (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
      (K := K) (Γ₀ := WithZero (Multiplicative ℤ))).mpr
      ⟨inferInstance, inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers F)),
        inferInstanceAs (Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)))⟩
  have hset : (v.adicCompletionIntegers F : Set K) = Metric.closedBall (0 : K) 1 := by
    change (↑((Valued.v : Valuation K (WithZero (Multiplicative ℤ))).integer) : Set K) = _
    exact Valued.toNormedField.setOfPred_mem_integer_eq_closedBall (L := K)
  rw [hset]
  exact hproper.isCompact_closedBall 0 1

theorem localWhitAux_wh_ball_subset_integers (m : ℕ) :
    ball v (m : ℤ) ⊆ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
  intro x hx
  change x ∈ v.adicCompletionIntegers F
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  change Valued.v x ≤ WithZero.exp 0
  change Valued.v x ≤ WithZero.exp (-(m : ℤ)) at hx
  exact hx.trans (WithZero.exp_le_exp.mpr (by omega))

theorem localWhitAux_wh_ball_weighted_indicator_integral (A : AddCharData F) (μ : LocHaar v)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (m : ℕ) (x : V) :
    ∫ t, A.ψ v (-t) • (ball v (m : ℤ)).indicator (fun _ => x) t ∂μ.μ =
      μ.μ.real (ball v (m : ℤ)) • x := by
  let B := ball v (m : ℤ)
  have hBmeas : MeasurableSet B := (localWhitAux_wh_ball_isOpen (v := v) (m : ℤ)).measurableSet
  have hψ (t : v.adicCompletion F) (ht : t ∈ B) : A.ψ v (-t) = 1 := by
    apply A.integral
    have htO := localWhitAux_wh_ball_subset_integers (v := v) m ht
    exact (v.adicCompletionIntegers F).neg_mem t htO
  have hfun : (fun t => A.ψ v (-t) • B.indicator (fun _ => x) t) =
      B.indicator (fun _ => x) := by
    funext t
    by_cases ht : t ∈ B
    · simp [Set.indicator, ht, hψ t ht]
    · simp [Set.indicator, ht]
  rw [hfun]
  exact MeasureTheory.integral_indicator_const x hBmeas

def localWhitAux_wh_indicatorLinearMap {K V : Type} [AddCommGroup V] [Module ℂ V]
    (S : Set K) : V →ₗ[ℂ] (K → V) where
  toFun x := S.indicator (fun _ => x)
  map_add' x y := by
    funext t
    by_cases ht : t ∈ S <;> simp [Set.indicator, ht]
  map_smul' a x := by
    funext t
    by_cases ht : t ∈ S <;> simp [Set.indicator, ht]

theorem localWhitAux_wh_indicator_isLocallyConstant {K V : Type} [TopologicalSpace K]
    [TopologicalSpace V] [Zero V] (U : Set K) (hU : IsClopen U) (x : V) :
    IsLocallyConstant (U.indicator (fun _ => x)) :=
  ((LocallyConstant.const K x).indicator hU).isLocallyConstant

theorem localWhitAux_wh_indicator_hasCompactSupport {K V : Type} [TopologicalSpace K]
    [R1Space K] [Zero V] (U : Set K) (hU : IsCompact U) (x : V) :
    HasCompactSupport (U.indicator (fun _ => x)) := by
  apply HasCompactSupport.of_support_subset_isCompact hU
  exact Set.support_indicator_subset

theorem localWhitAux_wh_integer_weighted_indicator_integral (A : AddCharData F) (μ : LocHaar v)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (x : V) :
    ∫ t, A.ψ v (-t) •
        (v.adicCompletionIntegers F : Set (v.adicCompletion F)).indicator (fun _ => x) t ∂μ.μ = x := by
  let O : Set (v.adicCompletion F) := v.adicCompletionIntegers F
  have hOmeas : MeasurableSet O := Valued.isOpen_valuationSubring _ |>.measurableSet
  have hNorm : μ.μ O = 1 := by simpa [O] using μ.norm_O
  have hψ (t : v.adicCompletion F) (ht : t ∈ O) : A.ψ v (-t) = 1 := by
    apply A.integral
    exact (v.adicCompletionIntegers F).neg_mem t ht
  have hfun : (fun t => A.ψ v (-t) • O.indicator (fun _ => x) t) =
      O.indicator (fun _ => x) := by
    funext t
    by_cases ht : t ∈ O
    · simp [Set.indicator, ht, hψ t ht]
    · simp [Set.indicator, ht]
  rw [hfun]
  calc
    ∫ t, O.indicator (fun _ => x) t ∂μ.μ = μ.μ.real O • x :=
      MeasureTheory.integral_indicator_const x hOmeas
    _ = x := by rw [Measure.real_def, hNorm]; simp

theorem localWhitAux_wh_translated_ball_weighted_indicator_integral (A : AddCharData F)
    (μ : LocHaar v) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (m : ℕ) (a : v.adicCompletion F) (x : V) :
    ∫ t, A.ψ v (-t) • (ball v (m : ℤ)).indicator (fun _ => x) (t - a) ∂μ.μ =
      A.ψ v (-a) • (μ.μ.real (ball v (m : ℤ)) • x) := by
  let K := v.adicCompletion F
  let B : Set K := ball v (m : ℤ)
  let e : K ≃ₜ K := Homeomorph.addRight a
  let eMeas : K ≃ᵐ K := e.toMeasurableEquiv
  let f : K → V := fun t => A.ψ v (-t) • B.indicator (fun _ => x) t
  let g : K → V := fun t => A.ψ v (-t) • B.indicator (fun _ => x) (t - a)
  have hmap : Measure.map eMeas μ.μ = μ.μ := by
    simpa [eMeas, e, Homeomorph.addRight] using
      (MeasureTheory.measurePreserving_add_right μ.μ a).map_eq
  have hcomp : (fun t => g (eMeas t)) = fun t => A.ψ v (-a) • f t := by
    funext t
    have he : eMeas t = t + a := by simp [eMeas, e, Homeomorph.addRight]
    rw [he]
    simp only [g]
    have harg : (t + a) - a = t := by abel
    rw [harg]
    by_cases ht : t ∈ B
    · simp only [Set.indicator_of_mem ht]
      have hψ : A.ψ v (-(t + a)) = A.ψ v (-a) * A.ψ v (-t) := by
        calc
          A.ψ v (-(t + a)) = A.ψ v (-t + -a) := by congr 1 <;> abel
          _ = A.ψ v (-t) * A.ψ v (-a) := (A.ψ v).map_add_eq_mul _ _
          _ = A.ψ v (-a) * A.ψ v (-t) := mul_comm _ _
      rw [hψ, mul_smul]
      simp [f, B, Set.indicator, ht]
    · simp [f, g, B, Set.indicator, ht]
  calc
    ∫ t, g t ∂μ.μ = ∫ t, g t ∂Measure.map eMeas μ.μ := by rw [hmap]
    _ = ∫ t, g (eMeas t) ∂μ.μ := MeasureTheory.integral_map_equiv eMeas g
    _ = ∫ t, A.ψ v (-a) • f t ∂μ.μ := by rw [hcomp]
    _ = A.ψ v (-a) • ∫ t, f t ∂μ.μ := integral_smul _ _
    _ = A.ψ v (-a) • (μ.μ.real B • x) := by
      change A.ψ v (-a) •
        (∫ t, A.ψ v (-t) • B.indicator (fun _ => x) t ∂μ.μ) = _
      rw [localWhitAux_wh_ball_weighted_indicator_integral A μ m x]


end LocalWhit

end ArtinPrimitiveRoots.A1.Theta

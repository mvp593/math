import ArtinPrimitiveRoots.A2.Reflection.MissingPart059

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
theorem reflectionAux_rf_pairing_grouped_orbit_integrals
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (t : FrozenIndex R r.h) (c : S.SqfExtIdeal)
    (l : ℝ) (hl : 0 < l) :
    let ν := frozenFrequency R t r.d c
    let w : Gamma S → S.FSˣ → ℂ := fun γ y =>
      if IsCoprime (c.1 * t.n.1) (r.d.1 * t.f.1) then
        groupedExterior R t r.d ν *
          (bCut (Bd := Bd) y * (Lvalue R (rowClass R r) y)⁻¹ *
            sCocycle (D := D) (H := H) (S.diagU ((γ.1 : Fˣ) * ν)) y⁻¹ *
              rotated R (rowClass R r) (S.diagU ((γ.1 : Fˣ) * ν) / y))
      else 0
    (∀ γ, IntegrableOn (onUnits (w γ)) (omegaAt R l) (R.sheets.sheet l)) ∧
      Summable (fun γ => ∫ y in omegaAt R l, ‖onUnits (w γ) y‖
        ∂(R.sheets.sheet l)) ∧
      (∑' γ, ∫ y in omegaAt R l, ‖onUnits (w γ) y‖ ∂(R.sheets.sheet l)) ≤
        (betaIdeal R t.f t.a * qI c.1 ^ (-(1 / 2 : ℝ)) / qI t.n.1) *
          profileAbs R (rowClass R r) (S.absS (S.diagU ν : S.FS) / l) := by
  classical
  let u := rowClass R r
  let ν := frozenFrequency R t r.d c
  let z : ℂ := if IsCoprime (c.1 * t.n.1) (r.d.1 * t.f.1) then
    groupedExterior R t r.d ν else 0
  let orbit : Gamma S → S.FSˣ → ℂ := fun γ y =>
    bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ *
      sCocycle (D := D) (H := H) (S.diagU ((γ.1 : Fˣ) * ν)) y⁻¹ *
        rotated R u (S.diagU ((γ.1 : Fˣ) * ν) / y)
  let w : Gamma S → S.FSˣ → ℂ := fun γ y =>
    if IsCoprime (c.1 * t.n.1) (r.d.1 * t.f.1) then
      groupedExterior R t r.d ν * orbit γ y else 0
  let m := (R.sheets.sheet l).restrict (omegaAt R l)
  let weight : ℝ := betaIdeal R t.f t.a * qI c.1 ^ (-(1 / 2 : ℝ)) / qI t.n.1
  change (∀ γ, Integrable (onUnits (w γ)) m) ∧
    Summable (fun γ => ∫ y, ‖onUnits (w γ) y‖ ∂m) ∧
    (∑' γ, ∫ y, ‖onUnits (w γ) y‖ ∂m) ≤
      weight * profileAbs R u (S.absS (S.diagU ν : S.FS) / l)
  have hpos (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) : 0 < qI I := by
    unfold qI
    exact_mod_cast (Nat.pos_of_ne_zero (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)))
  have hc := hpos c.1 c.property.1.1
  have hn := hpos t.n.1 t.n.property.1
  have hβ : 0 ≤ betaIdeal R t.f t.a := reflectionAux_rf_betaIdeal_nonneg R t.f t.a
  have hWeight : 0 ≤ weight := div_nonneg
    (mul_nonneg hβ (Real.rpow_nonneg hc.le _)) hn.le
  have hCoeff : ‖z‖ ≤ weight := by
    by_cases hcp : IsCoprime (c.1 * t.n.1) (r.d.1 * t.f.1)
    · let sd : Bd.B := ⟨cls (S.diagU (bc.gen r.d)), (bc.gen_spec r.d).2⟩
      let sc : Bd.B := ⟨cls (S.diagU (bc.gen (R.exterior.ofSqf c))),
        (bc.gen_spec (R.exterior.ofSqf c)).2⟩
      have hdn : IsCoprime r.d.1 t.n.1 :=
        hcp.of_mul_left_right.of_mul_right_left.symm
      have hcf : IsCoprime c.1 t.f.1 := hcp.of_mul_left_left.of_mul_right_right
      have hdc : IsCoprime r.d.1 c.1 :=
        hcp.of_mul_left_left.of_mul_right_left.symm
      have hfactor := (rf_exterior_factorization R).2 u r.h t sd sc r.d c
        r.d_squarefree (r.coprime.symm.mul_right hdn) hcf hdc rfl rfl
      have hLinv : ‖(Lvalue R u (S.diagU ν))⁻¹‖ = 1 := by
        rw [norm_inv]
        have hL : ‖Lvalue R u (S.diagU ν)‖ = 1 := by
          simpa only [Lvalue] using (R.chars.L u).unitary (S.diagU ν)
        rw [hL, inv_one]
      let w0 : ℝ := qI c.1 ^ (-(1 / 2 : ℝ)) / qI t.n.1
      have hw0 : 0 ≤ w0 := div_nonneg (Real.rpow_nonneg hc.le _) hn.le
      have hnorm : ‖groupedExterior R t r.d ν‖ =
          ‖frozenOmega R u t * frozenRho R u t sd r.d * frozenLambda R u t sc c *
            (w0 : ℂ) * chiIdealPow D r.d.1 (cgen R c) 3‖ := by
        calc
          _ = ‖groupedExterior R t r.d ν * (Lvalue R u (S.diagU ν))⁻¹‖ := by
            rw [norm_mul, hLinv, mul_one]
          _ = _ := congrArg norm hfactor
      have hb := (rf_exterior_factorization R).1 u r.h t
      have hχ := (a2_bridge_SYMBOL D S).ideal_norm_le r.d.1 (cgen R c) 3
      simp only [z, if_pos hcp]
      rw [hnorm]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
      calc
        ‖frozenOmega R u t‖ * ‖frozenRho R u t sd r.d‖ * ‖frozenLambda R u t sc c‖ *
            w0 * ‖chiIdealPow D r.d.1 (cgen R c) 3‖ ≤
            betaIdeal R t.f t.a * 1 * 1 * w0 * 1 := by
          gcongr
          · exact hb.1
          · exact hb.2.1 sd r.d
          · exact hb.2.2 sc c
        _ = weight := by dsimp only [weight, w0]; ring
    · simpa only [z, if_neg hcp, norm_zero] using hWeight
  have hOrbit := reflectionAux_rf_pairing_orbit_norm_integrals R u ν l hl
  change (∀ γ, Integrable (onUnits (orbit γ)) m) ∧
    Summable (fun γ => ∫ y, ‖onUnits (orbit γ) y‖ ∂m) ∧
    (∑' γ, ∫ y, ‖onUnits (orbit γ) y‖ ∂m) ≤
      profileAbs R u (S.absS (S.diagU ν : S.FS) / l) at hOrbit
  have hOn (γ : Gamma S) : onUnits (w γ) =
      fun y : S.FS => z * onUnits (orbit γ) y := by
    funext y
    by_cases hy : IsUnit y
    · by_cases hcp : IsCoprime (c.1 * t.n.1) (r.d.1 * t.f.1) <;>
        simp [onUnits, hy, w, z, hcp]
    · simp [onUnits, hy]
  have hInt (γ : Gamma S) : Integrable (onUnits (w γ)) m := by
    rw [hOn γ]
    exact (hOrbit.1 γ).const_mul z
  have hNorm (γ : Gamma S) : (∫ y, ‖onUnits (w γ) y‖ ∂m) =
      ‖z‖ * ∫ y, ‖onUnits (orbit γ) y‖ ∂m := by
    rw [hOn γ]
    simp_rw [norm_mul]
    exact integral_const_mul _ _
  have hs : Summable (fun γ => ∫ y, ‖onUnits (w γ) y‖ ∂m) :=
    (hOrbit.2.1.mul_left ‖z‖).congr (fun γ => (hNorm γ).symm)
  have hProfile : 0 ≤ profileAbs R u (S.absS (S.diagU ν : S.FS) / l) :=
    (reflectionAux_rf_profile_abs_analysis R u).1 _
      (div_pos ((a2_bridge_NORM D S).2.2.1 (S.diagU ν)) hl)
  refine ⟨hInt, hs, ?_⟩
  calc
    _ = ∑' γ, ‖z‖ * ∫ y, ‖onUnits (orbit γ) y‖ ∂m := tsum_congr hNorm
    _ = ‖z‖ * ∑' γ, ∫ y, ‖onUnits (orbit γ) y‖ ∂m := hOrbit.2.1.tsum_mul_left _
    _ ≤ ‖z‖ * profileAbs R u (S.absS (S.diagU ν : S.FS) / l) :=
      mul_le_mul_of_nonneg_left hOrbit.2.2 (norm_nonneg _)
    _ ≤ weight * profileAbs R u (S.absS (S.diagU ν : S.FS) / l) :=
      mul_le_mul_of_nonneg_right hCoeff hProfile

def reflectionAux_rf_pairing_grouped_fourier_term
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (r : ReflectionRow S)
    (p : FrozenIndex R r.h × S.SqfExtIdeal × Gamma S) (y : S.FSˣ) : ℂ :=
  let ν := frozenFrequency R p.1 r.d p.2.1
  if IsCoprime (p.2.1.1 * p.1.n.1) (r.d.1 * p.1.f.1) then
    groupedExterior R p.1 r.d ν *
      (bCut (Bd := Bd) y * (Lvalue R (rowClass R r) y)⁻¹ *
        sCocycle (D := D) (H := H) (S.diagU ((p.2.2.1 : Fˣ) * ν)) y⁻¹ *
          rotated R (rowClass R r) (S.diagU ((p.2.2.1 : Fˣ) * ν) / y))
  else 0

theorem reflectionAux_rf_pairing_grouped_integral_norm_summable
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (l : ℝ) (hl : 0 < l) :
    (∀ p : FrozenIndex R r.h × S.SqfExtIdeal × Gamma S,
      IntegrableOn (onUnits (reflectionAux_rf_pairing_grouped_fourier_term R r p))
        (omegaAt R l) (R.sheets.sheet l)) ∧
      Summable (fun p : FrozenIndex R r.h × S.SqfExtIdeal × Gamma S =>
        ∫ y in omegaAt R l, ‖onUnits (reflectionAux_rf_pairing_grouped_fourier_term R r p) y‖
          ∂(R.sheets.sheet l)) := by
  classical
  let u := rowClass R r
  let P := FrozenIndex R r.h × S.SqfExtIdeal × Gamma S
  let J := FrozenIndex R r.h × S.SqfExtIdeal
  let m := (R.sheets.sheet l).restrict (omegaAt R l)
  let N : J × Gamma S → ℝ := fun p =>
    ∫ y, ‖onUnits (reflectionAux_rf_pairing_grouped_fourier_term R r (p.1.1, p.1.2, p.2)) y‖ ∂m
  let weight : J → ℝ := fun q =>
    betaIdeal R q.1.f q.1.a * qI q.2.1 ^ (-(1 / 2 : ℝ)) / qI q.1.n.1
  let profile : J → ℝ := fun q => profileAbs R u
    (S.absS (S.diagU (frozenFrequency R q.1 r.d q.2) : S.FS) / l)
  let Q : J → ℝ := fun q => qI q.1.a.1 * qI q.2.1 * qI q.1.n.1 ^ 3
  let den : J → ℝ := fun q => qI r.d.1 ^ 2 * qI q.1.f.1 ^ 2
  have hEach (q : J) :
      (∀ γ, Integrable (onUnits (reflectionAux_rf_pairing_grouped_fourier_term R r (q.1, q.2, γ))) m) ∧
      Summable (fun γ => N (q, γ)) ∧
      (∑' γ, N (q, γ)) ≤ weight q * profile q := by
    dsimp only [N, weight, profile, u, m, reflectionAux_rf_pairing_grouped_fourier_term]
    exact reflectionAux_rf_pairing_grouped_orbit_integrals R r q.1 q.2 l hl
  have hNnonneg (p : J × Gamma S) : 0 ≤ N p := integral_nonneg (fun y => norm_nonneg _)
  constructor
  · intro p
    exact (hEach (p.1, p.2.1)).1 p.2.2
  · obtain ⟨C, hC, hProfile⟩ := (rf_profile_bound R).2.2 1 (by norm_num)
    have hq (I : Ideal (𝓞 F)) : 0 ≤ qI I := by
      unfold qI
      exact Nat.cast_nonneg _
    have hWeight (q : J) : 0 ≤ weight q := div_nonneg
      (mul_nonneg (reflectionAux_rf_betaIdeal_nonneg R q.1.f q.1.a)
        (Real.rpow_nonneg (hq q.2.1) _)) (hq q.1.n.1)
    have hMassBound (q : J) : (∑' γ, N (q, γ)) ≤
        C * (den q * l) *
          reflectedDirichletTerm R q.1.f 1 (⟨q.1.a, q.1.numerator⟩, q.2, q.1.n) := by
      let sd : Bd.B := ⟨cls (S.diagU (bc.gen r.d)), (bc.gen_spec r.d).2⟩
      let sc : Bd.B := ⟨cls (S.diagU (bc.gen (R.exterior.ofSqf q.2))),
        (bc.gen_spec (R.exterior.ofSqf q.2)).2⟩
      have hNorm : S.absS (S.diagU (frozenFrequency R q.1 r.d q.2) : S.FS) =
          Q q / den q :=
        (reflectionAux_rf_pairing_frequency_norm_class R r.h q.1 r.d q.2 sd sc rfl rfl).1
      have hArg : 0 < S.absS (S.diagU (frozenFrequency R q.1 r.d q.2) : S.FS) / l :=
        div_pos ((a2_bridge_NORM D S).2.2.1
          (S.diagU (frozenFrequency R q.1 r.d q.2))) hl
      have hPower : (S.absS (S.diagU (frozenFrequency R q.1 r.d q.2) : S.FS) / l) ^
          (-1 : ℝ) = (den q * l) * (Q q) ^ (-1 : ℝ) := by
        rw [hNorm]
        simp only [Real.rpow_neg_one, div_eq_mul_inv, mul_inv_rev, inv_inv]
        ring
      calc
        _ ≤ weight q * profile q := (hEach q).2.2
        _ ≤ weight q * (C *
            (S.absS (S.diagU (frozenFrequency R q.1 r.d q.2) : S.FS) / l) ^ (-1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hProfile u _ hArg) (hWeight q)
        _ = _ := by
          rw [hPower]
          dsimp only [weight, Q, den, reflectedDirichletTerm]
          ring
    letI : Fintype (UnitSix S) := R.sheets.unitSixFinite
    let AF := {f : S.ExtIdeal // activeFactor R r.h f}
    letI : Fintype AF := (reflectionAux_rf_pairing_activeFactor_finite R r.h).fintype
    let I := Σ f : AF, UnitSix S ×
      ({a : S.ExtIdeal // activeNumerator R f.1 a} × S.SqfExtIdeal × S.ExtIdeal)
    let e : J → I := fun q =>
      ⟨⟨q.1.f, q.1.active⟩, (q.1.u, (⟨q.1.a, q.1.numerator⟩, q.2, q.1.n))⟩
    let M : I → ℝ := fun p =>
      C * (qI r.d.1 ^ 2 * qI p.1.1.1 ^ 2 * l) *
        reflectedDirichletTerm R p.1.1 1 p.2.2
    have he : Function.Injective e := by
      intro p q hpq
      have hf : p.1.f = q.1.f := congrArg (fun z : I => z.1.1) hpq
      have ha : p.1.a = q.1.a := congrArg (fun z : I => z.2.2.1.1) hpq
      have hn : p.1.n = q.1.n := congrArg (fun z : I => z.2.2.2.2) hpq
      have hu : p.1.u = q.1.u := congrArg (fun z : I => z.2.1) hpq
      have hc : p.2 = q.2 := congrArg (fun z : I => z.2.2.2.1) hpq
      rcases p with ⟨⟨pf, pa, pn, pu, pactive, pnum, pcop⟩, pc⟩
      rcases q with ⟨⟨qf, qa, qn, qu, qactive, qnum, qcop⟩, qc⟩
      dsimp only at hf ha hn hu hc
      cases hf
      cases ha
      cases hn
      cases hu
      cases hc
      rfl
    have hDirNonneg (f : S.ExtIdeal)
        (p : {a : S.ExtIdeal // activeNumerator R f a} × S.SqfExtIdeal × S.ExtIdeal) :
        0 ≤ reflectedDirichletTerm R f 1 p := by
      unfold reflectedDirichletTerm
      exact mul_nonneg
        (div_nonneg
          (mul_nonneg (reflectionAux_rf_betaIdeal_nonneg R f p.1) (Real.rpow_nonneg (hq p.2.1.1) _))
          (hq p.2.2.1))
        (Real.rpow_nonneg
          (mul_nonneg (mul_nonneg (hq p.1.1.1) (hq p.2.1.1))
            (pow_nonneg (hq p.2.2.1) 3)) _)
    have hMnonneg (p : I) : 0 ≤ M p :=
      mul_nonneg
        (mul_nonneg hC.le
          (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hl.le))
        (hDirNonneg p.1.1 p.2.2)
    have hfiber (f : AF) : Summable (fun q : UnitSix S ×
        ({a : S.ExtIdeal // activeNumerator R f.1 a} × S.SqfExtIdeal × S.ExtIdeal) => M ⟨f, q⟩) := by
      apply (summable_prod_of_nonneg (fun q => hMnonneg ⟨f, q⟩)).2
      refine ⟨?_, Summable.of_finite⟩
      intro k
      exact (reflectionAux_rf_reflected_dirichlet_mass R f.1 1 (by norm_num)).1.mul_left
        (C * (qI r.d.1 ^ 2 * qI f.1.1 ^ 2 * l))
    have hM : Summable M :=
      (summable_sigma_of_nonneg hMnonneg).2 ⟨hfiber, Summable.of_finite⟩
    have hsMass : Summable (fun q : J => ∑' γ, N (q, γ)) := by
      apply Summable.of_nonneg_of_le (fun q => tsum_nonneg (fun γ => hNnonneg (q, γ)))
        ?_ (hM.comp_injective he)
      intro q
      exact hMassBound q
    have hsJG : Summable N :=
      (summable_prod_of_nonneg hNnonneg).2 ⟨fun q => (hEach q).2.1, hsMass⟩
    let eP : J × Gamma S ≃ P :=
      Equiv.prodAssoc (FrozenIndex R r.h) S.SqfExtIdeal (Gamma S)
    have hsComp : Summable ((fun p : P =>
        ∫ y, ‖onUnits (reflectionAux_rf_pairing_grouped_fourier_term R r p) y‖ ∂m) ∘ eP) := hsJG
    exact (eP.summable_iff).1 hsComp


end Reflection

end ArtinPrimitiveRoots.A2

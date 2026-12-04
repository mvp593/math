import ArtinPrimitiveRoots.A2.Reflection.MissingPart062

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
theorem reflectionAux_rf_pairing_thetaAverage_grouped_series
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (l : ℝ) (hl : 0 < l) :
    Summable (fun q : FrozenIndex R r.h × S.SqfExtIdeal =>
      ∑' γ : Gamma S, omegaInt R l
        (reflectionAux_rf_pairing_grouped_fourier_term R r (q.1, q.2, γ))) ∧
      thetaAverage R r l =
        ∑' q : FrozenIndex R r.h × S.SqfExtIdeal,
          ∑' γ : Gamma S, omegaInt R l
            (reflectionAux_rf_pairing_grouped_fourier_term R r (q.1, q.2, γ)) := by
  classical
  let J := FrozenIndex R r.h × S.SqfExtIdeal
  let P := FrozenIndex R r.h × S.SqfExtIdeal × Gamma S
  let m := (R.sheets.sheet l).restrict (omegaAt R l)
  let f : P → ℂ := fun p => omegaInt R l (reflectionAux_rf_pairing_grouped_fourier_term R r p)
  let N : P → ℝ := fun p =>
    ∫ y, ‖onUnits (reflectionAux_rf_pairing_grouped_fourier_term R r p) y‖ ∂m
  have hBase := reflectionAux_rf_pairing_grouped_integral_norm_summable R r l hl
  change (∀ p : P, Integrable (onUnits (reflectionAux_rf_pairing_grouped_fourier_term R r p)) m) ∧
    Summable N at hBase
  have hsNorm : Summable (fun p : P => ‖f p‖) :=
    Summable.of_nonneg_of_le (fun p => norm_nonneg (f p))
      (fun p => norm_integral_le_integral_norm _) hBase.2
  have hs : Summable f := Summable.of_norm hsNorm
  let e : J × Gamma S ≃ P :=
    Equiv.prodAssoc (FrozenIndex R r.h) S.SqfExtIdeal (Gamma S)
  have hsReindex : Summable (f ∘ e) := (e.summable_iff).2 hs
  refine ⟨hsReindex.prod, ?_⟩
  calc
    thetaAverage R r l = ∑' p : P, f p := reflectionAux_rf_pairing_thetaAverage_series R r l hl
    _ = ∑' p : J × Gamma S, (f ∘ e) p := (e.tsum_eq f).symm
    _ = _ := hsReindex.tsum_prod

theorem reflectionAux_rf_pairing_frequency_weight_summable
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) :
    Summable (fun q : FrozenIndex R r.h × S.SqfExtIdeal =>
      (betaIdeal R q.1.f q.1.a * qI q.2.1 ^ (-(1 / 2 : ℝ)) / qI q.1.n.1) *
        S.absS (S.diagU (frozenFrequency R q.1 r.d q.2) : S.FS) ^ (-1 : ℝ)) := by
  classical
  let J := FrozenIndex R r.h × S.SqfExtIdeal
  let weight : J → ℝ := fun q =>
    betaIdeal R q.1.f q.1.a * qI q.2.1 ^ (-(1 / 2 : ℝ)) / qI q.1.n.1
  let Q : J → ℝ := fun q => qI q.1.a.1 * qI q.2.1 * qI q.1.n.1 ^ 3
  let den : J → ℝ := fun q => qI r.d.1 ^ 2 * qI q.1.f.1 ^ 2
  have hq (I : Ideal (𝓞 F)) : 0 ≤ qI I := by
    unfold qI
    exact Nat.cast_nonneg _
  have hEq (q : J) : weight q *
      S.absS (S.diagU (frozenFrequency R q.1 r.d q.2) : S.FS) ^ (-1 : ℝ) =
        den q * reflectedDirichletTerm R q.1.f 1
          (⟨q.1.a, q.1.numerator⟩, q.2, q.1.n) := by
    let sd : Bd.B := ⟨cls (S.diagU (bc.gen r.d)), (bc.gen_spec r.d).2⟩
    let sc : Bd.B := ⟨cls (S.diagU (bc.gen (R.exterior.ofSqf q.2))),
      (bc.gen_spec (R.exterior.ofSqf q.2)).2⟩
    have hNorm : S.absS (S.diagU (frozenFrequency R q.1 r.d q.2) : S.FS) =
        Q q / den q :=
      (reflectionAux_rf_pairing_frequency_norm_class R r.h q.1 r.d q.2 sd sc rfl rfl).1
    rw [hNorm]
    dsimp only [weight, Q, den, reflectedDirichletTerm]
    simp only [Real.rpow_neg_one, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  letI : Fintype (UnitSix S) := R.sheets.unitSixFinite
  let AF := {f : S.ExtIdeal // activeFactor R r.h f}
  letI : Fintype AF := (reflectionAux_rf_pairing_activeFactor_finite R r.h).fintype
  let I := Σ f : AF, UnitSix S ×
    ({a : S.ExtIdeal // activeNumerator R f.1 a} × S.SqfExtIdeal × S.ExtIdeal)
  let e : J → I := fun q =>
    ⟨⟨q.1.f, q.1.active⟩, (q.1.u, (⟨q.1.a, q.1.numerator⟩, q.2, q.1.n))⟩
  let M : I → ℝ := fun p =>
    (qI r.d.1 ^ 2 * qI p.1.1.1 ^ 2) *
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
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (hDirNonneg p.1.1 p.2.2)
  have hfiber (f : AF) : Summable (fun q : UnitSix S ×
      ({a : S.ExtIdeal // activeNumerator R f.1 a} × S.SqfExtIdeal × S.ExtIdeal) => M ⟨f, q⟩) := by
    apply (summable_prod_of_nonneg (fun q => hMnonneg ⟨f, q⟩)).2
    refine ⟨?_, Summable.of_finite⟩
    intro k
    exact (reflectionAux_rf_reflected_dirichlet_mass R f.1 1 (by norm_num)).1.mul_left
      (qI r.d.1 ^ 2 * qI f.1.1 ^ 2)
  have hM : Summable M :=
    (summable_sigma_of_nonneg hMnonneg).2 ⟨hfiber, Summable.of_finite⟩
  have hs : Summable (fun q : J => M (e q)) := hM.comp_injective he
  exact hs.congr (fun q => (hEq q).symm)

def reflectionAux_rf_pairing_grouped_kernel_term
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (r : ReflectionRow S)
    (q : FrozenIndex R r.h × S.SqfExtIdeal) (Z T : ℝ) : ℂ :=
  R.K T * (∑' γ : Gamma S, omegaInt R (T / Z)
    (reflectionAux_rf_pairing_grouped_fourier_term R r (q.1, q.2, γ))) / (T : ℂ)

theorem reflectionAux_rf_pairing_grouped_kernel_integral
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (q : FrozenIndex R r.h × S.SqfExtIdeal)
    (Z : ℝ) (hZ : 0 < Z) :
    IntegrableOn (reflectionAux_rf_pairing_grouped_kernel_term R r q Z) (Set.Ioi 0) ∧
      (∫ T in Set.Ioi (0 : ℝ), reflectionAux_rf_pairing_grouped_kernel_term R r q Z T) =
        if IsCoprime (q.2.1 * q.1.n.1) (r.d.1 * q.1.f.1) then
          groupedExterior R q.1 r.d (frozenFrequency R q.1 r.d q.2) *
            (Lvalue R (rowClass R r)
              (S.diagU (frozenFrequency R q.1 r.d q.2)))⁻¹ *
            profilePhi R (rowClass R r)
              (cls (S.diagU (frozenFrequency R q.1 r.d q.2)))
              (Z * S.absS (S.diagU (frozenFrequency R q.1 r.d q.2) : S.FS))
        else 0 := by
  classical
  let u := rowClass R r
  let ν := frozenFrequency R q.1 r.d q.2
  let z : ℂ := if IsCoprime (q.2.1 * q.1.n.1) (r.d.1 * q.1.f.1) then
    groupedExterior R q.1 r.d ν else 0
  let orbit (γ : Gamma S) (y : S.FSˣ) : ℂ :=
    bCut (Bd := Bd) y * (Lvalue R u y)⁻¹ *
      sCocycle (D := D) (H := H) (S.diagU ((γ.1 : Fˣ) * ν)) y⁻¹ *
        rotated R u (S.diagU ((γ.1 : Fˣ) * ν) / y)
  let g (T : ℝ) : ℂ := R.K T *
    (∑' γ : Gamma S, omegaInt R (T / Z) (orbit γ)) / (T : ℂ)
  have hPoint (γ : Gamma S) (y : S.FSˣ) :
      reflectionAux_rf_pairing_grouped_fourier_term R r (q.1, q.2, γ) y = z * orbit γ y := by
    dsimp only [reflectionAux_rf_pairing_grouped_fourier_term, z, orbit, u, ν]
    split_ifs <;> simp
  have hOnUnits (γ : Gamma S) :
      onUnits (reflectionAux_rf_pairing_grouped_fourier_term R r (q.1, q.2, γ)) =
        fun y => z * onUnits (orbit γ) y := by
    funext y
    by_cases hy : IsUnit y
    · simp only [onUnits, dif_pos hy, hPoint]
    · simp only [onUnits, dif_neg hy, mul_zero]
  have hOmega (γ : Gamma S) (l : ℝ) :
      omegaInt R l (reflectionAux_rf_pairing_grouped_fourier_term R r (q.1, q.2, γ)) =
        z * omegaInt R l (orbit γ) := by
    unfold omegaInt
    rw [hOnUnits γ, integral_const_mul]
  have hCurve : reflectionAux_rf_pairing_grouped_kernel_term R r q Z = fun T => z * g T := by
    funext T
    dsimp only [reflectionAux_rf_pairing_grouped_kernel_term, g]
    simp_rw [hOmega]
    rw [tsum_mul_left]
    ring
  have hAvg := reflectionAux_rf_pairing_S_averaged R u ν Z hZ
  change IntegrableOn g (Set.Ioi 0) ∧
    (∫ T in Set.Ioi (0 : ℝ), g T) =
      (Lvalue R u (S.diagU ν))⁻¹ *
        profilePhi R u (cls (S.diagU ν)) (Z * S.absS (S.diagU ν : S.FS)) at hAvg
  rw [hCurve]
  refine ⟨hAvg.1.const_mul z, ?_⟩
  rw [integral_const_mul, hAvg.2]
  dsimp only [z, u, ν]
  split_ifs <;> ring


end Reflection

end ArtinPrimitiveRoots.A2

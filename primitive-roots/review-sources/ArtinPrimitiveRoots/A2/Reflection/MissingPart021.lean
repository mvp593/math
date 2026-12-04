import ArtinPrimitiveRoots.A2.Reflection.MissingPart020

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
/-- lem:reflection-theta-representation, 04:222–328: both series and averaged integral are absolute. -/
theorem lem_reflection_theta_representation :
  ∀ r l Z, 0 < l → 0 < Z →
    let term := fun p : S.SqfExtIdeal × S.ExtIdeal => forwardCoeff R r p *
      Theta.thetaV S μ v0 R.T.U R.T.cS (qI (Aideal R p.1 p.2).1 * l)
    Summable (fun p => ‖term p‖) ∧ thetaAverage R r l = ∑' p, term p ∧
    IntegrableOn (fun t => R.K t * thetaAverage R r (t / Z) / (t : ℂ)) (Set.Ioi 0) ∧
    Bm D S A ϑ (cgen R) (r.m : F) Z =
      ∫ t in Set.Ioi (0 : ℝ), R.K t * thetaAverage R r (t / Z) / (t : ℂ) := by
  intro r l Z hl hZ
  dsimp only
  have hKernel := reflectionAux_rf_forward_kernel_integral R r Z hZ
  have hEq : (fun t : ℝ => R.K t * thetaAverage R r (t / Z) / (t : ℂ))
      =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun t : ℝ => R.K t *
        (∑' p : S.SqfExtIdeal × S.ExtIdeal, forwardCoeff R r p *
          Theta.thetaV S μ v0 R.T.U R.T.cS (qI (Aideal R p.1 p.2).1 * t / Z)) /
            (t : ℂ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [reflectionAux_rf_forward_average_series R r (t / Z) (div_pos ht hZ)]
    simp only [mul_div_assoc]
  refine ⟨reflectionAux_rf_forward_series_summable R r l hl, reflectionAux_rf_forward_average_series R r l hl,
    hKernel.1.congr hEq.symm, ?_⟩
  calc
    _ = ∑' p : S.SqfExtIdeal × S.ExtIdeal,
        forwardCoeff R r p * (PG (qI (Aideal R p.1 p.2).1 / Z) : ℂ) :=
      reflectionAux_rf_forward_Bm_series R r Z hZ
    _ = ∫ t in Set.Ioi (0 : ℝ), R.K t *
        (∑' p : S.SqfExtIdeal × S.ExtIdeal, forwardCoeff R r p *
          Theta.thetaV S μ v0 R.T.U R.T.cS (qI (Aideal R p.1 p.2).1 * t / Z)) /
            (t : ℂ) := hKernel.2.symm
    _ = _ := integral_congr_ae hEq.symm
/-- lem:reflection-local-Weyl, 04:339–431. Use actual local units, not arbitrary elements. -/
def localR (v : FinPlace F) (j : Fin 6) (e : ℤ) (t : (v.adicCompletion F)ˣ) : ℂ :=
  ∑ᶠ x : 𝓞 F ⧸ v.asIdeal, if x = 0 then 0 else
    maskAlpha D A v (primeGen R v) j x *
      R.T.Wv v (R.C.a v (toLoc v (primeGen R v) ^ (e - 2) * t) * R.C.w v *
        R.C.n v (Multiplicative.ofAdd (algebraMap F _
          (algebraMap (𝓞 F) F x.out / (primeGen R v : F)))))

def localW (v : FinPlace F) (e : ℤ) : ℂ := R.T.Wv v (R.C.a v (toLoc v (primeGen R v) ^ e))
def localOmega (v : FinPlace F) : ℂ :=
  (∑ᶠ x : 𝓞 F ⧸ v.asIdeal, chiPow D v (algebraMap (𝓞 F) F x.out) 3 *
    A.ψ v (algebraMap F _ (algebraMap (𝓞 F) F x.out / (primeGen R v : F)))) /
      maskTau D A v (primeGen R v) 1

def localB (j : Fin 6) (e : ℕ) : ℤ := if e = 0 then 8 - (j.1 : ℤ) else 4 + 2 * (e : ℤ)

theorem reflectionAux_rf_local_primeGen_valuation (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (v : FinPlace F) (hv : v ∉ S.Sf) :
    v.valuation F (primeGen R v : F) = WithZero.exp (-1 : ℤ) := by
  have hp : S.IsGen (primeGen R v : F) v.asIdeal := by
    simpa [primeGen, hv, R.exterior.prime_val] using
      (bc.gen_spec (R.exterior.prime v hv)).1
  have hcountSelf : (UniqueFactorizationMonoid.normalizedFactors v.asIdeal).count v.asIdeal =
      idealExp v v.asIdeal := by
    unfold idealExp
    exact (Ideal.count_associates_factors_eq v.ne_bot v.isPrime v.ne_bot).symm
  have hexp : idealExp v v.asIdeal = 1 := by
    calc
      idealExp v v.asIdeal =
          (UniqueFactorizationMonoid.normalizedFactors v.asIdeal).count v.asIdeal :=
        hcountSelf.symm
      _ = 1 := by
        rw [UniqueFactorizationMonoid.normalizedFactors_irreducible v.irreducible]
        simp
  have hcount : FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (primeGen R v : F)) =
        (idealExp v v.asIdeal : ℤ) := by
    rw [hp.2.2 v hv, FractionalIdeal.count_coe F v hp.1.1]
    rfl
  have hlog := ArtinPrimitiveRoots.A2.qs_nq0_count_spanSingleton_eq_neg_log_valuation
    v (primeGen R v : F) (by
      intro h
      exact (primeGen R v).ne_zero h)
  rw [hcount, hexp] at hlog
  have hLog : WithZero.log (v.valuation F (primeGen R v : F)) = -1 := by
    have hlog' := congrArg (fun z : ℤ => -z) hlog.symm
    simpa using hlog'
  have hval0 : v.valuation F (primeGen R v : F) ≠ 0 :=
    (Valuation.ne_zero_iff (v.valuation F)).mpr (primeGen R v).ne_zero
  calc
    v.valuation F (primeGen R v : F) =
        WithZero.exp (WithZero.log (v.valuation F (primeGen R v : F))) :=
      (WithZero.exp_log hval0).symm
    _ = WithZero.exp (-1 : ℤ) := by rw [hLog]

theorem reflectionAux_rf_local_primeGen_ord (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (v : FinPlace F) (hv : v ∉ S.Sf) :
    ordv v (toLoc v (primeGen R v)) = 1 := by
  have hval : Valued.v (toLoc v (primeGen R v) : v.adicCompletion F) =
      WithZero.exp (-1 : ℤ) := by
    change Valued.v (algebraMap F (v.adicCompletion F) (primeGen R v : F)) = _
    calc
      _ = v.valuation F (primeGen R v : F) :=
        v.valuedAdicCompletion_eq_valuation' (primeGen R v : F)
      _ = WithZero.exp (-1 : ℤ) := reflectionAux_rf_local_primeGen_valuation R v hv
  have hne : Valued.v (toLoc v (primeGen R v) : v.adicCompletion F) ≠ 0 := by
    rw [hval]
    exact WithZero.exp_ne_zero
  unfold ordv
  rw [WithZero.toAdd_unzero_eq_log hne, hval]
  simp

theorem reflectionAux_rf_local_primeGen_ratio_isLocUnit
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (v : FinPlace F) (hv : v ∉ S.Sf) :
    Valued.v ((toLoc v (primeGen R v) /
      toLoc v (Units.mk0 (unif v) (unif_ne_zero v)) : (v.adicCompletion F)ˣ) :
        v.adicCompletion F) = 1 ∧
    ArtinPrimitiveRoots.A1.Theta.IsLocUnit v
      (toLoc v (primeGen R v) /
        toLoc v (Units.mk0 (unif v) (unif_ne_zero v))) := by
  let pLoc := toLoc v (primeGen R v)
  let π := toLoc v (Units.mk0 (unif v) (unif_ne_zero v))
  have hpVal : Valued.v (pLoc : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    change Valued.v (algebraMap F (v.adicCompletion F) (primeGen R v : F)) = _
    calc
      _ = v.valuation F (primeGen R v : F) :=
        v.valuedAdicCompletion_eq_valuation' (primeGen R v : F)
      _ = WithZero.exp (-1 : ℤ) := reflectionAux_rf_local_primeGen_valuation R v hv
  have hπVal : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    change Valued.v (algebraMap F (v.adicCompletion F) (unif v)) = _
    calc
      _ = v.valuation F (unif v) := v.valuedAdicCompletion_eq_valuation' (unif v)
      _ = WithZero.exp (-1 : ℤ) :=
        (HeightOneSpectrum.valuation_exists_uniformizer F v).choose_spec
  have hratioVal : Valued.v ((pLoc / π : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
    calc
      _ = Valued.v (pLoc : v.adicCompletion F) / Valued.v (π : v.adicCompletion F) := by simp
      _ = 1 := by rw [hpVal, hπVal]; simp
  refine ⟨hratioVal, ?_⟩
  constructor
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers, hratioVal]
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    have hinv : Valued.v (((pLoc / π)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
      simp [Units.val_inv_eq_inv_val, hpVal, hπVal]
    rw [hinv]

theorem reflectionAux_rf_localW_table
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (v : FinPlace F) (hv : v ∉ S.Sf)
    (e : ℤ) : localW R v e = sphericalTable D A v e
      ((toLoc v (primeGen R v) /
        toLoc v (Units.mk0 (unif v) (unif_ne_zero v))) ^ e) := by
  let pLoc := toLoc v (primeGen R v)
  let π := toLoc v (Units.mk0 (unif v) (unif_ne_zero v))
  let b := pLoc / π
  have hbprops := reflectionAux_rf_local_primeGen_ratio_isLocUnit R v hv
  have hbVal : Valued.v (b : v.adicCompletion F) = 1 := by
    simpa [b, pLoc, π] using hbprops.1
  have hbpVal : Valued.v ((b ^ e : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
    simp [Units.val_zpow_eq_zpow_val, hbVal]
  have hbPowLoc : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v (b ^ e) := by
    constructor
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers, hbpVal]
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      have hinv : Valued.v (((b ^ e)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
        have hvalInv : Valued.v (((b ^ e)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
            (Valued.v ((b ^ e : (v.adicCompletion F)ˣ) : v.adicCompletion F))⁻¹ := by simp
        rw [hvalInv, hbpVal]
        simp
      rw [hinv]
  have hpow : pLoc ^ e = π ^ e * b ^ e := by
    dsimp [b]
    rw [div_zpow]
    calc
      pLoc ^ e = (pLoc ^ e * π ^ e) / π ^ e := by simp
      _ = (π ^ e * pLoc ^ e) / π ^ e := by rw [mul_comm]
      _ = π ^ e * (pLoc ^ e / π ^ e) := mul_div_assoc _ _ _
  have htable : localW R v e = sphericalTable D A v e (b ^ e) := by
    dsimp [localW, pLoc]
    rw [hpow]
    simpa [π] using R.T.Wv_table v hv e (b ^ e) hbPowLoc.1 hbPowLoc.2
  simpa [b, pLoc, π] using htable

theorem reflectionAux_rf_localW_zero_of_negative
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (v : FinPlace F) (hv : v ∉ S.Sf)
    (e : ℤ) (he : e < 0) : localW R v e = 0 := by
  rw [reflectionAux_rf_localW_table R v hv e]
  simp [sphericalTable, he]


end Reflection

end ArtinPrimitiveRoots.A2

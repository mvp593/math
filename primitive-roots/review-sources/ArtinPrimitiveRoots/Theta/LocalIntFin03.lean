import ArtinPrimitiveRoots.Theta.LocalIntFin02

open MeasureTheory Filter
open Topology

set_option autoImplicit false

open NumberField IsDedekindDomain
open ArtinPrimitiveRoots.Proofs.th_jacquet_p
open scoped Classical Valued

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-INT -/

open MeasureTheory Filter

section LocalInt

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

/-- **jq:haar-scaling**: `∫ f(y t) dt = ‖y‖⁻¹ ∫ f(t) dt`. -/
theorem LocHaar.integral_comp_mul (μ : LocHaar v) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (y : (v.adicCompletion F)ˣ) (f : v.adicCompletion F → E) :
    ∫ t, f ((y : v.adicCompletion F) * t) ∂μ.μ = (absFin v y)⁻¹ • ∫ t, f t ∂μ.μ := by
  let K := v.adicCompletion F
  let _ : (Valued.v : Valuation K (WithZero (Multiplicative ℤ))).RankOne := inferInstance
  letI : NormedField K := inferInstance
  let _ : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := F)).toEquiv
  have hproper : ProperSpace K :=
    (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
      (K := K) (Γ₀ := WithZero (Multiplicative ℤ))).mpr
      ⟨inferInstance, inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers F)),
        inferInstanceAs (Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)))⟩
  letI : ProperSpace K := hproper
  letI : MeasureTheory.Measure.Regular μ.μ := localIntAux_locHaar_regular μ
  let e := localIntAux_localMulAddEquiv y
  let eMeas : K ≃ᵐ K := e.toHomeomorph.toMeasurableEquiv
  have hfactor : addEquivAddHaarChar e = ‖(y : K)‖₊ := by
    simpa [localIntAux_localHaarFactor] using localIntAux_localHaarFactor_eq_nnnorm μ y
  have hcharMap : (‖(y : K)‖₊ : NNReal) • Measure.map e μ.μ = μ.μ := by
    have h := addEquivAddHaarChar_smul_map μ.μ e
    rw [hfactor] at h
    exact h
  have hyNorm : ‖(y : K)‖₊ ≠ 0 := by simp
  have hcancel : (‖(y : K)‖₊⁻¹ : NNReal) * ‖(y : K)‖₊ = 1 :=
    inv_mul_cancel₀ hyNorm
  have hmap : Measure.map e μ.μ = (‖(y : K)‖₊⁻¹ : NNReal) • μ.μ := by
    calc
      Measure.map e μ.μ = 1 • Measure.map e μ.μ := by simp
      _ = (‖(y : K)‖₊⁻¹ * ‖(y : K)‖₊) • Measure.map e μ.μ := by
        rw [hcancel]
        simp
      _ = ‖(y : K)‖₊⁻¹ • (‖(y : K)‖₊ • Measure.map e μ.μ) := by rw [smul_smul]
      _ = ‖(y : K)‖₊⁻¹ • μ.μ := by rw [hcharMap]
  have hcoef : ((‖(y : K)‖₊⁻¹ : NNReal) : ℝ) = (absFin v y)⁻¹ := by
    rw [NNReal.coe_inv, coe_nnnorm, absFin_eq_norm]
  calc
    ∫ t, f ((y : K) * t) ∂μ.μ = ∫ t, f (eMeas t) ∂μ.μ := by
      congr 1
    _ = ∫ x, f x ∂Measure.map eMeas μ.μ :=
      (MeasureTheory.integral_map_equiv eMeas f).symm
    _ = ((‖(y : K)‖₊⁻¹ : NNReal) : ℝ) • ∫ x, f x ∂μ.μ := by
      have hmapMeas : Measure.map eMeas μ.μ = (‖(y : K)‖₊⁻¹ : NNReal) • μ.μ := by
        change Measure.map e μ.μ = (‖(y : K)‖₊⁻¹ : NNReal) • μ.μ
        exact hmap
      rw [hmapMeas, integral_smul_nnreal_measure, NNReal.smul_def]
    _ = (absFin v y)⁻¹ • ∫ x, f x ∂μ.μ := by rw [hcoef]

private lemma theta_count_spanSingleton_div_localInt (v : FinPlace F) (x y : F)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x / y)) =
      FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) x) -
        FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) y) := by
  rw [← FractionalIdeal.spanSingleton_div_spanSingleton, div_eq_mul_inv,
    FractionalIdeal.count_mul F v
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx)
      (inv_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy)),
    FractionalIdeal.count_inv]
  ring

private lemma theta_count_spanSingleton_eq_neg_log_intValuation_localInt
    (v : FinPlace F) (a : 𝓞 F) (ha : a ≠ 0) :
    FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F))
          (algebraMap (𝓞 F) F a)) = -WithZero.log (v.intValuation a) := by
  have hspan : (Ideal.span {a} : Ideal (𝓞 F)) ≠ 0 := by
    simpa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using ha
  rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coe F v hspan,
    v.intValuation_if_neg ha, WithZero.log_exp]
  ring

private lemma theta_count_spanSingleton_eq_neg_log_valuation_localInt
    (v : FinPlace F) (z : F) (hz : z ≠ 0) :
    FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z) =
      -WithZero.log (HeightOneSpectrum.valuation F v z) := by
  obtain ⟨n, d, hnd⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (𝓞 F)) z
  have hn : n ≠ 0 := by
    intro hn
    apply hz
    rw [← hnd, IsFractionRing.mk'_eq_div, hn, map_zero, zero_div]
  have hd : (d : 𝓞 F) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have hmapn : (algebraMap (𝓞 F) F n) ≠ 0 := by
    intro h
    exact hn ((IsFractionRing.injective (𝓞 F) F) (by simpa using h))
  have hmapd : (algebraMap (𝓞 F) F (d : 𝓞 F)) ≠ 0 := by
    intro h
    exact hd ((IsFractionRing.injective (𝓞 F) F) (by simpa using h))
  have hval : HeightOneSpectrum.valuation F v z =
      v.intValuation n / v.intValuation (d : 𝓞 F) := by
    rw [← hnd]
    exact v.valuation_of_mk'
  rw [hval, ← hnd, IsFractionRing.mk'_eq_div,
    theta_count_spanSingleton_div_localInt v (algebraMap (𝓞 F) F n)
      (algebraMap (𝓞 F) F (d : 𝓞 F)) hmapn hmapd,
    theta_count_spanSingleton_eq_neg_log_intValuation_localInt v n hn,
    theta_count_spanSingleton_eq_neg_log_intValuation_localInt v (d : 𝓞 F) hd,
    WithZero.log_div (v.intValuation_ne_zero n hn) (v.intValuation_ne_zero (d : 𝓞 F) hd)]
  ring

theorem localIntAux_theta_valuation_le_one_of_count_spanSingleton_nonneg
    (w : FinPlace F) (x : F) (hx : x ≠ 0)
    (hcount : 0 ≤ FractionalIdeal.count F w
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) x)) :
    w.valuation F x ≤ 1 := by
  rw [theta_count_spanSingleton_eq_neg_log_valuation_localInt w x hx] at hcount
  have hxv : w.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  lift w.valuation F x to ℤ using hxv with k hk
  rw [WithZero.log_exp] at hcount
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

theorem localIntAux_psi_global_trace_witness (v : FinPlace F) :
    ∃ z : F, (∀ w : FinPlace F, w ≠ v →
      algebraMap F (w.adicCompletion F) z ∈ w.adicCompletionIntegers F) ∧
      ¬ ∃ n : ℤ, Algebra.trace ℚ F z = (n : ℚ) := by
  let P : FractionalIdeal (nonZeroDivisors (𝓞 F)) F := v.asIdeal
  let C : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
  let d : ℤ := FractionalIdeal.count F v
    (differentIdeal ℤ (𝓞 F) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
  let n : ℕ := d.toNat + 1
  let J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F := (P ^ n)⁻¹
  have hd_nonneg : 0 ≤ d := by
    exact FractionalIdeal.count_coe_nonneg F v (differentIdeal ℤ (𝓞 F))
  have hdiff_ne : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hdiff_frac_ne :
      (differentIdeal ℤ (𝓞 F) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr hdiff_ne
  have hdiff_frac :
      (differentIdeal ℤ (𝓞 F) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = C⁻¹ := by
    simpa [C] using
      (coeIdeal_differentIdeal ℤ ℚ F (𝓞 F))
  have hcountD : FractionalIdeal.count F v
      (differentIdeal ℤ (𝓞 F) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = d := by
    rfl
  have hcountC : FractionalIdeal.count F v C = -d := by
    have hC : C = (differentIdeal ℤ (𝓞 F) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)⁻¹ := by
      calc
        C = (C⁻¹)⁻¹ := by simp
        _ = (differentIdeal ℤ (𝓞 F) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)⁻¹ := by
          rw [← hdiff_frac]
    rw [hC]
    rw [FractionalIdeal.count_inv, hcountD]
  have hP_ne : P ≠ 0 := by
    dsimp [P]
    exact FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot
  have hcountPv : FractionalIdeal.count F v P = 1 := by
    dsimp [P]
    exact FractionalIdeal.count_self F v
  have hcountJv : FractionalIdeal.count F v J = -(n : ℤ) := by
    dsimp [J]
    rw [FractionalIdeal.count_inv, FractionalIdeal.count_pow, hcountPv]
    simp
  have hn_cast : (n : ℤ) = d + 1 := by
    simp [n, Int.toNat_of_nonneg hd_nonneg]
  have hJ_ne : J ≠ 0 := by
    dsimp [J]
    exact inv_ne_zero (pow_ne_zero n hP_ne)
  have hcountJ_away (w : FinPlace F) (hw : w ≠ v) :
      FractionalIdeal.count F w J = 0 := by
    have hcountPw : FractionalIdeal.count F w P = 0 := by
      dsimp [P]
      exact FractionalIdeal.count_maximal_coprime F w hw.symm
    dsimp [J]
    rw [FractionalIdeal.count_inv, FractionalIdeal.count_pow, hcountPw]
    simp
  have hnot_le : ¬ J ≤ C := by
    intro hle
    have hmono := FractionalIdeal.count_mono F v hJ_ne hle
    rw [hcountC, hcountJv] at hmono
    omega
  have hex : ∃ z₀ : F, z₀ ∈ J ∧ z₀ ∉ C := by
    by_contra h
    apply hnot_le
    intro z hz
    by_contra hnot
    exact h ⟨z, hz, hnot⟩
  obtain ⟨z₀, hz₀J, hz₀C⟩ := hex
  have hz₀_ne : z₀ ≠ 0 := by
    intro hz
    subst z₀
    have hzero : (0 : F) ∈ C := by
      change (0 : F) ∈ (C : Submodule (𝓞 F) F)
      exact Submodule.zero_mem _
    exact hz₀C hzero
  have hz₀_not_dual : z₀ ∉
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
    simpa [C] using hz₀C
  rw [FractionalIdeal.mem_dual (one_ne_zero :
      (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0)] at hz₀_not_dual
  push_neg at hz₀_not_dual
  obtain ⟨b, hb, htrace⟩ := hz₀_not_dual
  obtain ⟨a, ha_eq⟩ :=
    (FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 F))).mp hb
  have htraceA : Algebra.trace ℚ F (z₀ * algebraMap (𝓞 F) F a) ∉
      (algebraMap ℤ ℚ).range := by
    simpa [Algebra.traceForm_apply, ha_eq] using htrace
  let z : F := z₀ * algebraMap (𝓞 F) F a
  have htraceZ : Algebra.trace ℚ F z ∉ (algebraMap ℤ ℚ).range := by
    simpa [z] using htraceA
  have hnotInt : ¬ ∃ m : ℤ, Algebra.trace ℚ F z = (m : ℚ) := by
    rintro ⟨m, hm⟩
    apply htraceZ
    exact ⟨m, by simpa using hm.symm⟩
  have hz_integral : ∀ w : FinPlace F, w ≠ v →
      algebraMap F (w.adicCompletion F) z ∈ w.adicCompletionIntegers F := by
    intro w hw
    let Sz := FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z₀
    have hSz_ne : Sz ≠ 0 :=
      FractionalIdeal.spanSingleton_ne_zero_iff.mpr hz₀_ne
    have hSz_le : Sz ≤ J :=
      FractionalIdeal.spanSingleton_le_iff_mem.mpr hz₀J
    have hcountSz : 0 ≤ FractionalIdeal.count F w Sz := by
      have hmono := FractionalIdeal.count_mono F w hSz_ne hSz_le
      rw [hcountJ_away w hw] at hmono
      exact hmono
    have hz₀val : w.valuation F z₀ ≤ 1 :=
      localIntAux_theta_valuation_le_one_of_count_spanSingleton_nonneg w z₀ hz₀_ne hcountSz
    have haval : w.valuation F (algebraMap (𝓞 F) F a) ≤ 1 :=
      w.valuation_le_one (R := 𝓞 F) (K := F) a
    have hzval : w.valuation F z ≤ 1 := by
      dsimp [z]
      rw [map_mul]
      exact mul_le_one₀ hz₀val zero_le haval
    change ((z : F) : w.adicCompletion F) ∈ w.adicCompletionIntegers F
    rw [HeightOneSpectrum.mem_adicCompletionIntegers,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact hzval
  exact ⟨z, hz_integral, hnotInt⟩


end LocalInt

end ArtinPrimitiveRoots.A1.Theta

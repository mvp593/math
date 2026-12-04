import ArtinPrimitiveRoots.A2.Reflection.MissingPart063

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
theorem reflectionAux_rf_pairing_grouped_kernel_norm_bound
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (q : FrozenIndex R r.h × S.SqfExtIdeal)
    (Z : ℝ) (hZ : 0 < Z) (T : ℝ) (hT : 0 < T) :
    ‖reflectionAux_rf_pairing_grouped_kernel_term R r q Z T‖ ≤
      ‖R.K T‖ *
        ((betaIdeal R q.1.f q.1.a * qI q.2.1 ^ (-(1 / 2 : ℝ)) / qI q.1.n.1) *
          profileAbs R (rowClass R r)
            (S.absS (S.diagU (frozenFrequency R q.1 r.d q.2) : S.FS) / (T / Z))) / T := by
  classical
  let m := (R.sheets.sheet (T / Z)).restrict (omegaAt R (T / Z))
  let f : Gamma S → S.FS → ℂ := fun γ =>
    onUnits (reflectionAux_rf_pairing_grouped_fourier_term R r (q.1, q.2, γ))
  let v : Gamma S → ℂ := fun γ => ∫ y, f γ y ∂m
  let N : Gamma S → ℝ := fun γ => ∫ y, ‖f γ y‖ ∂m
  let weight := betaIdeal R q.1.f q.1.a * qI q.2.1 ^ (-(1 / 2 : ℝ)) / qI q.1.n.1
  let profile := profileAbs R (rowClass R r)
    (S.absS (S.diagU (frozenFrequency R q.1 r.d q.2) : S.FS) / (T / Z))
  have hBase := reflectionAux_rf_pairing_grouped_orbit_integrals R r q.1 q.2 (T / Z) (div_pos hT hZ)
  change (∀ γ, Integrable (f γ) m) ∧ Summable N ∧
    (∑' γ, N γ) ≤ weight * profile at hBase
  have hLe (γ : Gamma S) : ‖v γ‖ ≤ N γ := norm_integral_le_integral_norm _
  have hsNorm : Summable (fun γ => ‖v γ‖) :=
    Summable.of_nonneg_of_le (fun γ => norm_nonneg (v γ)) hLe hBase.2.1
  have hSeries : ‖∑' γ, v γ‖ ≤ weight * profile := by
    calc
      _ ≤ ∑' γ, ‖v γ‖ := norm_tsum_le_tsum_norm hsNorm
      _ ≤ ∑' γ, N γ := hsNorm.tsum_le_tsum hLe hBase.2.1
      _ ≤ weight * profile := hBase.2.2
  change ‖R.K T * (∑' γ, v γ) / (T : ℂ)‖ ≤ ‖R.K T‖ * (weight * profile) / T
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hSeries (norm_nonneg _)) hT.le

theorem reflectionAux_rf_pairing_grouped_kernel_exchange
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (Z : ℝ) (hZ : 0 < Z) :
    IntegrableOn (fun T =>
      ∑' q : FrozenIndex R r.h × S.SqfExtIdeal,
        reflectionAux_rf_pairing_grouped_kernel_term R r q Z T) (Set.Ioi 0) ∧
      (∫ T in Set.Ioi (0 : ℝ),
        ∑' q : FrozenIndex R r.h × S.SqfExtIdeal,
          reflectionAux_rf_pairing_grouped_kernel_term R r q Z T) =
        ∑' q : FrozenIndex R r.h × S.SqfExtIdeal,
          ∫ T in Set.Ioi (0 : ℝ), reflectionAux_rf_pairing_grouped_kernel_term R r q Z T := by
  classical
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable (𝓞 F) := inferInstance
  have hspan : Function.Surjective
      (fun s : Finset (𝓞 F) => Ideal.span (s : Set (𝓞 F))) := by
    intro I
    exact Ideal.fg_of_isNoetherianRing I
  letI : Countable (Ideal (𝓞 F)) := hspan.countable
  letI : Countable S.ExtIdeal :=
    inferInstanceAs (Countable {I : Ideal (𝓞 F) // S.IsExterior I})
  letI : Countable S.SqfExtIdeal :=
    inferInstanceAs (Countable {I : Ideal (𝓞 F) // S.IsExterior I ∧ Squarefree I})
  letI : Fintype (UnitSix S) := R.sheets.unitSixFinite
  let i : FrozenIndex R r.h → S.ExtIdeal × S.ExtIdeal × S.ExtIdeal × UnitSix S :=
    fun t => (t.f, t.a, t.n, t.u)
  have hi : Function.Injective i := by
    intro t s h
    have hf : t.f = s.f := congrArg (fun p => p.1) h
    have ha : t.a = s.a := congrArg (fun p => p.2.1) h
    have hn : t.n = s.n := congrArg (fun p => p.2.2.1) h
    have hu : t.u = s.u := congrArg (fun p => p.2.2.2) h
    rcases t with ⟨tf, ta, tn, tu, tactive, tnum, tcop⟩
    rcases s with ⟨sf, sa, sn, su, sactive, snum, scop⟩
    dsimp only at hf ha hn hu
    cases hf
    cases ha
    cases hn
    cases hu
    rfl
  letI : Countable (FrozenIndex R r.h) := hi.countable
  let J := FrozenIndex R r.h × S.SqfExtIdeal
  let m := volume.restrict (Set.Ioi (0 : ℝ))
  let f : J → ℝ → ℂ := fun q => reflectionAux_rf_pairing_grouped_kernel_term R r q Z
  let qval : J → ℝ := fun q =>
    S.absS (S.diagU (frozenFrequency R q.1 r.d q.2) : S.FS)
  let a : J → ℝ := fun q =>
    betaIdeal R q.1.f q.1.a * qI q.2.1 ^ (-(1 / 2 : ℝ)) / qI q.1.n.1
  let u := rowClass R r
  let t := 1 / Z
  have ht : 0 < t := div_pos zero_lt_one hZ
  have hArg (T : ℝ) : t * T = T / Z := by
    dsimp only [t]
    simp only [one_div, div_eq_mul_inv]
    ac_rfl
  have hq (q : J) : 0 < qval q :=
    (a2_bridge_NORM D S).2.2.1 (S.diagU (frozenFrequency R q.1 r.d q.2))
  have hqI (I : Ideal (𝓞 F)) : 0 ≤ qI I := by
    unfold qI
    exact Nat.cast_nonneg _
  have ha (q : J) : 0 ≤ a q := div_nonneg
    (mul_nonneg (reflectionAux_rf_betaIdeal_nonneg R q.1.f q.1.a)
      (Real.rpow_nonneg (hqI q.2.1) _)) (hqI q.1.n.1)
  have hsWeight : Summable (fun q : J => a q * qval q ^ (-1 : ℝ)) :=
    reflectionAux_rf_pairing_frequency_weight_summable R r
  have hEach (q : J) : Integrable (f q) m :=
    (reflectionAux_rf_pairing_grouped_kernel_integral R r q Z hZ).1
  let major : ℝ → ℝ := fun T => ‖R.K T‖ *
    (∑' q : J, a q * profileAbs R u (qval q / (t * T))) / T
  obtain ⟨C0, hC0, hMajor⟩ := reflectionAux_rf_profile_absolute_series R 1 (by norm_num)
  have hMajorInt : Integrable major m :=
    (hMajor J qval a hq ha hsWeight u t ht).1
  obtain ⟨C, hC, hProfile⟩ := (rf_profile_bound R).2.2 1 (by norm_num)
  have hDom (q : J) (T : ℝ) (hT : 0 < T) :
      ‖f q T‖ ≤ (‖R.K T‖ / T) *
        (a q * profileAbs R u (qval q / (t * T))) := by
    have h := reflectionAux_rf_pairing_grouped_kernel_norm_bound R r q Z hZ T hT
    change ‖f q T‖ ≤ ‖R.K T‖ *
      (a q * profileAbs R u (qval q / (T / Z))) / T at h
    rw [← hArg T] at h
    convert h using 1 <;> ring
  have hControl (T : ℝ) (hT : 0 < T) :
      Summable (fun q : J => ‖f q T‖) ∧
        ‖∑' q : J, ‖f q T‖‖ ≤ major T := by
    let b : J → ℝ := fun q => (C * (t * T)) * (a q * qval q ^ (-1 : ℝ))
    have hb : Summable b := hsWeight.mul_left (C * (t * T))
    have hpos (q : J) : 0 < qval q / (t * T) := div_pos (hq q) (mul_pos ht hT)
    have hProfileNonneg (q : J) : 0 ≤ a q * profileAbs R u (qval q / (t * T)) :=
      mul_nonneg (ha q) ((reflectionAux_rf_profile_abs_analysis R u).1 _ (hpos q))
    have hProfileLe (q : J) : a q * profileAbs R u (qval q / (t * T)) ≤ b q := by
      calc
        _ ≤ a q * (C * (qval q / (t * T)) ^ (-1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hProfile u _ (hpos q)) (ha q)
        _ = b q := by
          dsimp only [b]
          simp only [Real.rpow_neg_one, div_eq_mul_inv, mul_inv_rev, inv_inv]
          ring
    have hsProfile : Summable (fun q : J => a q * profileAbs R u (qval q / (t * T))) :=
      Summable.of_nonneg_of_le hProfileNonneg hProfileLe hb
    let scaled : J → ℝ := fun q => (‖R.K T‖ / T) *
      (a q * profileAbs R u (qval q / (t * T)))
    have hsScaled : Summable scaled := hsProfile.mul_left (‖R.K T‖ / T)
    have hsNorm : Summable (fun q : J => ‖f q T‖) :=
      Summable.of_nonneg_of_le (fun q => norm_nonneg _) (fun q => hDom q T hT) hsScaled
    refine ⟨hsNorm, ?_⟩
    calc
      _ = ∑' q : J, ‖f q T‖ :=
        Real.norm_of_nonneg (tsum_nonneg (fun q => norm_nonneg _))
      _ ≤ ∑' q : J, scaled q :=
        hsNorm.tsum_le_tsum (fun q => hDom q T hT) hsScaled
      _ = major T := by
        dsimp only [scaled, major]
        rw [tsum_mul_left]
        ring
  have hPoint : ∀ᵐ T ∂m, Summable (fun q : J => ‖f q T‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
    exact (hControl T hT).1
  have hNorm : Integrable (fun T => ∑' q : J, ‖f q T‖) m := by
    apply hMajorInt.mono'
      (AEStronglyMeasurable.tsum (fun q => (hEach q).norm.aestronglyMeasurable))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
    exact (hControl T hT).2
  exact ArtinPrimitiveRoots.Proofs.a2_rffwd_sol.integral_tsum_of_norm_sum
    m f (fun q => (hEach q).aestronglyMeasurable) hPoint hNorm

theorem reflectionAux_rf_pairing_Bm_grouped_kernel_integrals
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (Z : ℝ) (hZ : 0 < Z) :
    Bm D S A ϑ (cgen R) (r.m : F) Z =
      ∑' q : FrozenIndex R r.h × S.SqfExtIdeal,
        ∫ T in Set.Ioi (0 : ℝ), reflectionAux_rf_pairing_grouped_kernel_term R r q Z T := by
  classical
  let J := FrozenIndex R r.h × S.SqfExtIdeal
  have hRep := lem_reflection_theta_representation R r 1 Z zero_lt_one hZ
  have hBm : Bm D S A ϑ (cgen R) (r.m : F) Z =
      ∫ T in Set.Ioi (0 : ℝ), R.K T * thetaAverage R r (T / Z) / (T : ℂ) := hRep.2.2.2
  have hEq : (fun T => R.K T * thetaAverage R r (T / Z) / (T : ℂ)) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))]
      fun T => ∑' q : J, reflectionAux_rf_pairing_grouped_kernel_term R r q Z T := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
    rw [(reflectionAux_rf_pairing_thetaAverage_grouped_series R r (T / Z) (div_pos hT hZ)).2]
    simp only [reflectionAux_rf_pairing_grouped_kernel_term, tsum_div_const, tsum_mul_left]
    rfl
  calc
    _ = ∫ T in Set.Ioi (0 : ℝ), R.K T * thetaAverage R r (T / Z) / (T : ℂ) := hBm
    _ = ∫ T in Set.Ioi (0 : ℝ), ∑' q : J, reflectionAux_rf_pairing_grouped_kernel_term R r q Z T :=
      integral_congr_ae hEq
    _ = _ := (reflectionAux_rf_pairing_grouped_kernel_exchange R r Z hZ).2


end Reflection

end ArtinPrimitiveRoots.A2

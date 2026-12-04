import ArtinPrimitiveRoots.A1.ThetaInterface
import ArtinPrimitiveRoots.Spec.Interface
import ArtinPrimitiveRoots.Theta.Shared
import ArtinPrimitiveRoots.Hecke.Continuation
import ArtinPrimitiveRoots.Theta.Eis

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-RES -/

section Res

open MeasureTheory Filter Topology

variable {D : FieldData F} {CE : ℕ} {condη : Ideal (𝓞 F)} {S : SData F CE condη}
  {H : HilbertData F} {A : AddCharData F}

/-- `ζ_F^{T0}(u) = ζ_F(u) Π_{v∈T0} (1 - q_v^{-u})` (Mathlib `NumberField.dedekindZeta`). -/
def zetaT0 (T0 : Finset (FinPlace F)) (u : ℂ) : ℂ :=
  NumberField.dedekindZeta F u * ∏ v ∈ T0, (1 - (qv v : ℂ) ^ (-u))

theorem resAux_hasProd_div_of_ne_zero {ι : Type} (f g : ι → ℂ) (a b : ℂ)
    (hf : HasProd f a) (hg : HasProd g b) (hb : b ≠ 0) :
    HasProd (fun i => f i / g i) (a / b) := by
  change Tendsto (fun s : Finset ι => ∏ i ∈ s, f i) _ (𝓝 a) at hf
  change Tendsto (fun s : Finset ι => ∏ i ∈ s, g i) _ (𝓝 b) at hg
  change Tendsto (fun s : Finset ι => ∏ i ∈ s, f i / g i) _ (𝓝 (a / b))
  have h := hf.div hg hb
  exact h.congr' (Eventually.of_forall fun s => by simp [Finset.prod_div_distrib])

theorem resAux_zetaT0_ne_zero_of_re_gt_one (T0 : Finset (FinPlace F)) {z : ℂ}
    (hz : 1 < z.re) : zetaT0 T0 z ≠ 0 := by
  let η : ClassFieldTheory.RayClassGroup (⟨0, ∅⟩ : ClassFieldTheory.RayClassModulus F) →* ℂˣ := 1
  have hL := (ArtinPrimitiveRoots.Hecke.norm_LSeriesRay_le (η := η) hz).2.1
  have hζ : NumberField.dedekindZeta F z ≠ 0 := by
    simpa [η, ArtinPrimitiveRoots.Hecke.LSeriesRay_trivial_eq_dedekindZeta] using hL
  apply mul_ne_zero hζ
  apply Finset.prod_ne_zero_iff.mpr
  intro v hv
  have hq : 1 < qv v := by
    dsimp [qv]
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hpowNorm : ‖(qv v : ℂ) ^ (-z)‖ < 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < qv v)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by simpa using (show -z.re < 0 by linarith))
  have hpow : (qv v : ℂ) ^ (-z) ≠ 1 := by
    intro heq
    rw [heq] at hpowNorm
    norm_num at hpowNorm
  exact sub_ne_zero.mpr hpow.symm

set_option maxHeartbeats 500000 in
/-- **res:zeta**: `Π_{v∉T0} c_v(s) = ζ_F^{T0}(6s)/ζ_F^{T0}(6s+1)` for `Re s > 1/6`. -/
theorem cprod_eq_zeta_ratio (T0 : Finset (FinPlace F)) (s : ℂ) (hs : 1 / 6 < s.re) :
    cprod T0 s = zetaT0 T0 (6 * s) / zetaT0 T0 (6 * s + 1) := by
  classical
  let m0 : ClassFieldTheory.RayClassModulus F := ⟨0, ∅⟩
  let η : ClassFieldTheory.RayClassGroup m0 →* ℂˣ := 1
  let u : ℂ := 6 * s
  let factor (z : ℂ) (v : FinPlace F) : ℂ := (1 - (qv v : ℂ) ^ (-z))⁻¹
  have hcop (v : FinPlace F) : ArtinPrimitiveRoots.Hecke.IsCoprimeTo m0 v.asIdeal := by
    refine ⟨v.ne_bot, ?_⟩
    change ∀ w, w ∈ m0.finitePart.support →
      FractionalIdeal.count F w
        ((ArtinPrimitiveRoots.Hecke.idealUnit v.asIdeal v.ne_bot :
          ClassFieldTheory.NumberFieldFractionalIdealGroup F) :
          FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0
    intro w hw
    simp [m0] at hw
  have hchar : ∀ v : FinPlace F, ArtinPrimitiveRoots.Hecke.charValue η v.asIdeal = 1 := by
    intro v
    have hv := hcop v
    simp [ArtinPrimitiveRoots.Hecke.charValue, η, hv]
  have hfull (z : ℂ) (hz : 1 < z.re) :
      HasProd (fun v : FinPlace F => factor z v) (NumberField.dedekindZeta F z) := by
    have heuler := ArtinPrimitiveRoots.Hecke.LSeriesRay_eulerProduct (η := η) hz
    have hterms (v : FinPlace F) : factor z v =
        (1 - ArtinPrimitiveRoots.Hecke.charValue η v.asIdeal *
          ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-z))⁻¹ := by
      have hnorm : (qv v : ℂ) = ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) := by
        simp [qv]
      simp [factor, hchar v, hnorm]
    simpa [η, m0, ArtinPrimitiveRoots.Hecke.LSeriesRay_trivial_eq_dedekindZeta] using
      heuler.congr_fun hterms
  have hu : 1 < u.re := by
    have : u.re = 6 * s.re := by simp [u]
    rw [this]
    nlinarith
  have hu1 : 1 < (u + 1).re := by
    have : (u + 1).re = u.re + 1 := by simp
    rw [this]
    linarith
  have hpartial (z : ℂ) (hz : 1 < z.re) :
      HasProd (fun v : {v : FinPlace F // v ∉ T0} => factor z v.1) (zetaT0 T0 z) := by
    have hbase (v : FinPlace F) : (1 - (qv v : ℂ) ^ (-z)) ≠ 0 := by
      have hq : 1 < qv v := by
        dsimp [qv]
        exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
      have hnorm : ‖(qv v : ℂ) ^ (-z)‖ < 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < qv v)]
        exact Real.rpow_lt_one_of_one_lt_of_neg hq (by simpa using
          (show -z.re < 0 by linarith))
      apply sub_ne_zero.mpr
      intro heq
      rw [← heq] at hnorm
      norm_num at hnorm
    let correction : FinPlace F → ℂ := fun v =>
      if v ∈ T0 then 1 - (qv v : ℂ) ^ (-z) else 1
    have hcorrection : HasProd correction (∏ v ∈ T0, (1 - (qv v : ℂ) ^ (-z))) := by
      have h := hasProd_prod_of_ne_finset_one (s := T0) (f := correction)
        (L := SummationFilter.unconditional (FinPlace F))
        (fun v hv => by simp [correction, hv])
      convert h using 1
      apply Finset.prod_congr rfl
      intro v hv
      simp [correction, hv]
    have h := (hfull z hz).mul hcorrection
    apply (hasProd_subtype_iff_mulIndicator
      (s := {v : FinPlace F | v ∉ T0}) (f := factor z)
      (a := zetaT0 T0 z)).mpr
    have heq : ∀ v : FinPlace F,
        ({v : FinPlace F | v ∉ T0}.mulIndicator (factor z)) v = factor z v * correction v := by
      intro v
      by_cases hv : v ∈ T0
      · simp [Set.mulIndicator, factor, correction, hv, hbase v]
      · simp [Set.mulIndicator, correction, hv]
    simpa [zetaT0] using h.congr_fun heq
  have hratio := resAux_hasProd_div_of_ne_zero _ _ _ _ (hpartial u hu) (hpartial (u + 1) hu1)
    (resAux_zetaT0_ne_zero_of_re_gt_one T0 hu1)
  have hlocal (v : FinPlace F) : factor u v / factor (u + 1) v = cv v s := by
    have hpow0 : (qv v : ℂ) ^ (-u) = (qv v : ℂ) ^ (-6 * s) := by
      congr 1
      dsimp [u]
      ring
    have hpow1 : (qv v : ℂ) ^ (-(u + 1)) = (qv v : ℂ) ^ (-1 - 6 * s) := by
      congr 1
      dsimp [u]
      ring
    simp only [factor, cv]
    rw [hpow0, hpow1]
    simp [div_eq_mul_inv, mul_comm]
  have hratio' := hratio.congr_fun (fun v => (hlocal v.1).symm)
  simpa [cprod] using hratio'.tprod_eq

/-- **res:pole**: `cprod` has a simple pole at `s0 = 1/6` with nonzero residue. -/
def resAux_resModulus (T0 : Finset (FinPlace F)) : ClassFieldTheory.RayClassModulus F where
  finitePart := Finsupp.onFinset T0 (fun v => if v ∈ T0 then 1 else 0) (by
    intro v hv
    by_contra hvT
    simp [hvT] at hv)
  infinitePart := ∅

theorem resAux_resModulus_support (T0 : Finset (FinPlace F)) :
    (resAux_resModulus T0).finitePart.support = T0 := by
  classical
  simp [resAux_resModulus, Finsupp.support_onFinset]

theorem resAux_res_isCoprimeTo_prime_of_not_mem (m : ClassFieldTheory.RayClassModulus F)
    (v : FinPlace F) (hv : v ∉ m.finitePart.support) :
    ArtinPrimitiveRoots.Hecke.IsCoprimeTo m v.asIdeal := by
  refine ⟨v.ne_bot, ?_⟩
  change ∀ w, w ∈ m.finitePart.support →
    FractionalIdeal.count F w
      ((ArtinPrimitiveRoots.Hecke.idealUnit v.asIdeal v.ne_bot :
        ClassFieldTheory.NumberFieldFractionalIdealGroup F) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0
  intro w hw
  have hwv : w ≠ v := by
    intro h
    exact hv (h ▸ hw)
  simpa [ArtinPrimitiveRoots.Hecke.idealUnit] using
    (FractionalIdeal.count_maximal_coprime F w (Ne.symm hwv))

theorem resAux_res_charValue_trivial_prime_of_not_mem (m : ClassFieldTheory.RayClassModulus F)
    (v : FinPlace F) (hv : v ∉ m.finitePart.support) :
    ArtinPrimitiveRoots.Hecke.charValue
      (1 : ClassFieldTheory.RayClassGroup m →* ℂˣ) v.asIdeal = 1 := by
  have hcop := resAux_res_isCoprimeTo_prime_of_not_mem m v hv
  simp [ArtinPrimitiveRoots.Hecke.charValue, hcop]

theorem resAux_resLSeries_eq_zetaT0 (T0 : Finset (FinPlace F)) (s : ℂ)
    (hs : 1 < s.re) :
    ArtinPrimitiveRoots.Hecke.LSeriesRay
      (1 : ClassFieldTheory.RayClassGroup (resAux_resModulus T0) →* ℂˣ) s = zetaT0 T0 s := by
  classical
  let m := resAux_resModulus T0
  let m0 : ClassFieldTheory.RayClassModulus F := ⟨0, ∅⟩
  let η : ClassFieldTheory.RayClassGroup m →* ℂˣ := 1
  let η0 : ClassFieldTheory.RayClassGroup m0 →* ℂˣ := 1
  have hsupp : m.finitePart.support = T0 := by
    simpa [m] using resAux_resModulus_support T0
  have hagree : ∀ v : FinPlace F, v ∉ m.finitePart.support →
      ArtinPrimitiveRoots.Hecke.charValue η v.asIdeal =
        ArtinPrimitiveRoots.Hecke.charValue η0 v.asIdeal := by
    intro v hv
    have hη : ArtinPrimitiveRoots.Hecke.charValue η v.asIdeal = 1 := by
      simpa [η] using resAux_res_charValue_trivial_prime_of_not_mem m v hv
    have hη0 : ArtinPrimitiveRoots.Hecke.charValue η0 v.asIdeal = 1 := by
      simpa [η0] using resAux_res_charValue_trivial_prime_of_not_mem m0 v (by simp [m0])
    rw [hη, hη0]
  have hchange := ArtinPrimitiveRoots.Hecke.LSeriesRay_change_modulus
    (η := η) (η' := η0) hagree hs
  have hzero : ArtinPrimitiveRoots.Hecke.LSeriesRay η0 s = NumberField.dedekindZeta F s := by
    simpa [η0] using ArtinPrimitiveRoots.Hecke.LSeriesRay_trivial_eq_dedekindZeta
      (K := F) s
  rw [hzero, hsupp] at hchange
  have hprod :
      (∏ v ∈ T0, (1 - ArtinPrimitiveRoots.Hecke.charValue η0 v.asIdeal *
        ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))) =
        ∏ v ∈ T0, (1 - (qv v : ℂ) ^ (-s)) := by
    apply Finset.prod_congr rfl
    intro v hv
    have hη0 : ArtinPrimitiveRoots.Hecke.charValue η0 v.asIdeal = 1 := by
      simpa [η0] using resAux_res_charValue_trivial_prime_of_not_mem m0 v (by simp [m0])
    have hnorm : (qv v : ℂ) = ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) := by
      simp [qv]
    simp [hη0, hnorm]
  calc
    ArtinPrimitiveRoots.Hecke.LSeriesRay η s =
        NumberField.dedekindZeta F s *
          ∏ v ∈ T0, (1 - ArtinPrimitiveRoots.Hecke.charValue η0 v.asIdeal *
            ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := hchange
    _ = NumberField.dedekindZeta F s * ∏ v ∈ T0, (1 - (qv v : ℂ) ^ (-s)) := by
      rw [hprod]
    _ = zetaT0 T0 s := rfl


end Res

end ArtinPrimitiveRoots.A1.Theta

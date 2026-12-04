import ArtinPrimitiveRoots.Theta.EisPart015

set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinPrimitiveRoots.A1.Theta
open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-EIS -/

section Eis

open MeasureTheory

variable {D : FieldData F} {CE : ℕ} {condη : Ideal (𝓞 F)} {S : SData F CE condη}
  {H : HilbertData F} {A : AddCharData F}

/-- Rational ideal periods extend to all compatible finite-adelic ideal translations. -/
theorem scalarOf_ideal_local_periods
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (Fs : GlobalSection P G s) (r : P.RP)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (hfix : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC
        (h * ((P.q r)⁻¹ * nFin P ξ * P.q r)) = scalarOf P G Fs.f Fs.fC h)
    (x : ∀ v : FinPlace F, v.adicCompletion F)
    (hx : ∀ v : FinPlace F, x v ∈ idealLocalPeriods 𝔞 v)
    (t : P.RP)
    (htF : ∀ v : FinPlace F, P.compF v t = (P.loc v).n (Multiplicative.ofAdd (x v)))
    (htC : ∀ w : InfinitePlace F, P.compC w t = 1)
    (z : P.RP) :
    scalarOf P G Fs.f Fs.fC (P.q (z * t * r)) =
      scalarOf P G Fs.f Fs.fC (P.q (z * r)) := by
  classical
  have hball (v : FinPlace F) (m : ℕ) (y : v.adicCompletion F)
      (hy : absFin v y ≤ (qv v) ^ (-(m : ℤ))) : y ∈ ball v m := by
    let K := v.adicCompletion F
    have hπval : Valued.v (unifLoc v : K) = WithZero.exp (-1 : ℤ) := by
      have hcoe : (unifLoc v : K) = algebraMap F K (unif v) := by
        simp [unifLoc, toLoc, K]
      rw [hcoe]
      change Valued.v ((unif v : F) : v.adicCompletion F) = _
      rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      exact (HeightOneSpectrum.valuation_exists_uniformizer F v).choose_spec
    have hπnorm : absFin v (unifLoc v : K) = (qv v)⁻¹ := by
      rw [absFin_eq_norm, FinitePlace.norm_def, hπval]
      rw [WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero v) (by simp)]
      rw [WithZero.toAdd_unzero_eq_log (by simp)]
      simp [qv]
    let ρ : Kˣ := unifLoc v ^ (m : ℤ)
    have hρnorm : absFin v (ρ : K) = (qv v) ^ (-(m : ℤ)) := by
      dsimp only [ρ]
      rw [absFin_eq_norm, Units.val_zpow_eq_zpow_val, norm_zpow,
        ← absFin_eq_norm v (unifLoc v : K), hπnorm, inv_zpow, zpow_neg]
    have hρval : Valued.v (ρ : K) = WithZero.exp (-(m : ℤ)) := by
      dsimp only [ρ]
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hπval]
      simp
    change Valued.v y ≤ WithZero.exp (-(m : ℤ))
    rw [← hρval]
    apply Valued.toNormedField.norm_le_iff.mp
    simpa only [← absFin_eq_norm, hρnorm] using hy
  choose m hm hright using fun v : FinPlace F =>
    ((Fs.f_sec v).rtr (P.compF v r)).2.2
  let W : Finset (FinPlace F) := Fs.T0 ∪ (P.comp_restricted r).toFinset
  let e (v : FinPlace F) : ℤ := if v ∈ W then (m v : ℤ) else 0
  have he : (Function.support e).Finite := by
    apply W.finite_toSet.subset
    intro v hv
    by_contra hvW
    change v ∉ W at hvW
    exact hv (by simp only [e, ite_eq_right hvW])
  obtain ⟨ξ, hξmem, happ⟩ := ideal_period_additive_approximation 𝔞 h𝔞 x hx e he
  obtain ⟨tξ, hqξ, hFξ, hCξ⟩ := nFin_components P ξ
  let ε (v : FinPlace F) : v.adicCompletion F :=
    x v - algebraMap F (v.adicCompletion F) ξ
  have hn (v : FinPlace F) :
      (P.loc v).n (Multiplicative.ofAdd (x v)) =
        (P.loc v).n (Multiplicative.ofAdd (algebraMap F (v.adicCompletion F) ξ)) *
          (P.loc v).n (Multiplicative.ofAdd (ε v)) := by
    have hsum : algebraMap F (v.adicCompletion F) ξ + ε v = x v := by
      dsimp only [ε]
      abel
    rw [← map_mul, ← ofAdd_add, hsum]
  have hlocal (v : FinPlace F) (h : (P.loc v).L) :
      Fs.f v ((h * (P.loc v).n (Multiplicative.ofAdd (ε v))) * P.compF v r) =
        Fs.f v (h * P.compF v r) := by
    by_cases hvW : v ∈ W
    · have hb : ε v ∈ ball v (m v) := hball v (m v) (ε v) (by
        simpa only [e, ite_eq_left hvW] using happ v)
      simpa only [rtr] using hright v h ((P.loc v).n (Multiplicative.ofAdd (ε v)))
        ((P.loc v).n_Kc (m v) (hm v) (ε v) hb)
    · have hvT : v ∉ Fs.T0 := fun hv => hvW (Finset.mem_union_left _ hv)
      have hvS : v ∉ S.Sf := fun hv => hvT (Fs.sub hv)
      have hg : P.compF v r ∈ (P.tame v hvS).Kmax := by
        by_contra hnot
        apply hvW
        exact Finset.mem_union_right _ ((P.comp_restricted r).mem_toFinset.mpr ⟨hvS, hnot⟩)
      have hεint : ε v ∈ v.adicCompletionIntegers F := by
        rw [HeightOneSpectrum.mem_adicCompletionIntegers,
          ← Valued.toNormedField.norm_le_one_iff]
        simpa only [e, ite_eq_right hvW, neg_zero, zpow_zero, absFin_eq_norm] using happ v
      have hk : (P.compF v r)⁻¹ * (P.loc v).n (Multiplicative.ofAdd (ε v)) *
          P.compF v r ∈ (P.tame v hvS).Kmax :=
        (P.tame v hvS).Kmax.mul_mem
          ((P.tame v hvS).Kmax.mul_mem ((P.tame v hvS).Kmax.inv_mem hg)
            ((P.tame v hvS).n_mem (ε v) hεint)) hg
      have hf := (Fs.f_sph v hvT).2 (h * P.compF v r)
        ((P.compF v r)⁻¹ * (P.loc v).n (Multiplicative.ofAdd (ε v)) * P.compF v r) hk
      rw [show (h * P.compF v r) *
          ((P.compF v r)⁻¹ * (P.loc v).n (Multiplicative.ofAdd (ε v)) * P.compF v r) =
          (h * (P.loc v).n (Multiplicative.ofAdd (ε v))) * P.compF v r by group] at hf
      exact hf
  have hF (v : FinPlace F) :
      Fs.f v (P.compF v (z * t * r)) = Fs.f v (P.compF v (z * tξ * r)) := by
    simp only [map_mul, htF, hFξ, hn]
    simpa only [mul_assoc] using hlocal v
      (P.compF v z * (P.loc v).n (Multiplicative.ofAdd (algebraMap F (v.adicCompletion F) ξ)))
  calc
    _ = scalarOf P G Fs.f Fs.fC (P.q (z * tξ * r)) := by
      apply eisAux_scalarOf_lift_components Fs (z * t * r) (z * tξ * r)
      · intro v
        exact congrArg (G.lam v) (hF v)
      · intro w
        simp only [map_mul, htC, hCξ, mul_one]
    _ = _ := by
      have harg : P.q (z * tξ * r) =
          (P.q z * P.q r) * ((P.q r)⁻¹ * nFin P ξ * P.q r) := by
        rw [map_mul, map_mul, hqξ]
        group
      rw [harg, map_mul]
      exact hfix ξ hξmem (P.q z * P.q r)

/-- A nonzero global scalar tensor transfers its ideal periods to each local scalar factor. -/
theorem local_scalar_ideal_periods_of_nonzero
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (Fs : GlobalSection P G s) (r : P.RP)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (hfix : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC
        (h * ((P.q r)⁻¹ * nFin P ξ * P.q r)) = scalarOf P G Fs.f Fs.fC h)
    (hΦ : ∃ g : P.tc.G, scalarOf P G Fs.f Fs.fC g ≠ 0)
    (v : FinPlace F) (a : (P.loc v).L)
    (y : v.adicCompletion F) (hy : y ∈ idealLocalPeriods 𝔞 v) :
    G.lam v (Fs.f v (a * (P.loc v).n (Multiplicative.ofAdd y) * P.compF v r)) =
      G.lam v (Fs.f v (a * P.compF v r)) := by
  classical
  obtain ⟨g0, hg0⟩ := hΦ
  obtain ⟨b, hqb⟩ := P.q_surj g0
  let β (u : FinPlace F) : ℂ := G.lam u (Fs.f u (P.compF u b))
  have hβ : (Function.mulSupport β).Finite := (scalarOf_q P G Fs b).1
  let U : Finset (FinPlace F) := hβ.toFinset.erase v
  let C : ℂ := ∏ w, Fs.fC w (P.compC w b)
  let B : ℂ := (∏ u ∈ U, β u) * C
  have hprod (f : FinPlace F → ℂ) (hf : ∀ u, u ≠ v → f u = β u) :
      (∏ᶠ u, f u) = f v * ∏ u ∈ U, β u := by
    have hs : Function.mulSupport f ⊆ ((insert v U : Finset (FinPlace F)) : Set (FinPlace F)) := by
      intro u hu
      by_cases huv : u = v
      · subst u
        exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_erase.mpr
        refine ⟨huv, hβ.mem_toFinset.mpr ?_⟩
        change β u ≠ 1
        rw [← hf u huv]
        exact hu
    rw [finprod_eq_prod_of_mulSupport_subset f hs,
      Finset.prod_insert (Finset.notMem_erase v hβ.toFinset)]
    congr 1
    apply Finset.prod_congr rfl
    intro u hu
    exact hf u (Finset.mem_erase.mp hu).1
  have hbaseline : scalarOf P G Fs.f Fs.fC (P.q b) = β v * B := by
    rw [(scalarOf_q P G Fs b).2]
    change (∏ᶠ u, β u) * C = β v * B
    rw [hprod β (fun _ _ => rfl)]
    exact mul_assoc _ _ _
  have hB : B ≠ 0 := by
    apply (mul_ne_zero_iff.mp (show β v * B ≠ 0 from ?_)).2
    rw [← hbaseline, hqb]
    exact hg0
  let Z (k : (P.loc v).L) : P.RP :=
    (b * r⁻¹) * P.incl v ((P.compF v (b * r⁻¹))⁻¹ * k)
  have hZF (k : (P.loc v).L) : P.compF v (Z k * r) = k * P.compF v r := by
    simp only [Z, map_mul, P.incl_compF, map_inv]
    group
  have hZFother (k : (P.loc v).L) (u : FinPlace F) (hu : u ≠ v) :
      P.compF u (Z k * r) = P.compF u b := by
    simp only [Z, map_mul, P.incl_compF_other v u hu.symm, map_inv, mul_one]
    group
  have hZC (k : (P.loc v).L) (w : InfinitePlace F) :
      P.compC w (Z k * r) = P.compC w b := by
    simp only [Z, map_mul, P.incl_compC, map_inv, mul_one]
    group
  have heval (k : (P.loc v).L) :
      scalarOf P G Fs.f Fs.fC (P.q (Z k * r)) =
        G.lam v (Fs.f v (k * P.compF v r)) * B := by
    rw [(scalarOf_q P G Fs (Z k * r)).2]
    rw [hprod (fun u => G.lam u (Fs.f u (P.compF u (Z k * r)))) (by
      intro u hu
      rw [hZFother k u hu]), hZF]
    have harch : (∏ w, Fs.fC w (P.compC w (Z k * r))) = C := by
      dsimp only [C]
      apply Finset.prod_congr rfl
      intro w hw
      rw [hZC]
    rw [harch]
    exact mul_assoc _ _ _
  let x : ∀ u : FinPlace F, u.adicCompletion F := Pi.single v y
  have hx : ∀ u : FinPlace F, x u ∈ idealLocalPeriods 𝔞 u := by
    intro u
    by_cases hu : u = v
    · subst u
      simpa only [x, Pi.single_eq_same] using hy
    · have hx0 : x u = 0 := by simp [x, hu]
      rw [hx0]
      exact (idealLocalPeriods 𝔞 u).zero_mem
  let t : P.RP := P.incl v ((P.loc v).n (Multiplicative.ofAdd y))
  have htF (u : FinPlace F) :
      P.compF u t = (P.loc u).n (Multiplicative.ofAdd (x u)) := by
    by_cases hu : u = v
    · subst u
      simp only [t, P.incl_compF, x, Pi.single_eq_same]
    · dsimp only [t]
      rw [P.incl_compF_other v u (Ne.symm hu)]
      simp [x, hu]
  have htC (w : InfinitePlace F) : P.compC w t = 1 :=
    P.incl_compC v _ w
  have hZmul (k l : (P.loc v).L) : Z k * P.incl v l = Z (k * l) := by
    dsimp only [Z]
    simp only [map_mul, mul_assoc]
  have hper := scalarOf_ideal_local_periods P G Fs r 𝔞 h𝔞 hfix x hx t htF htC (Z a)
  dsimp only [t] at hper
  rw [hZmul, heval, heval] at hper
  exact mul_right_cancel₀ hB hper


end Eis

end ArtinPrimitiveRoots.A1.Theta

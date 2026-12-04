import ArtinPrimitiveRoots.Theta.LocalIntFin09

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

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **jq:linear**: `𝒥` is linear on sections. -/
theorem jacquet_linear (L : FinLocalCover D H v) (T : TorusRep D H v) (A : AddCharData F)
    (μ : LocHaar v) (s : ℂ) (f g : L.L → T.V) (hf : IsSection L T s f) (hg : IsSection L T s g)
    (c : ℂ) : jacquet L A μ (f + c • g) = jacquet L A μ f + c • jacquet L A μ g := by
  have hfgSection : IsSection L T s (f + c • g) := section_add_smul L T s c f g hf hg
  obtain ⟨Nfg, hfg⟩ := jacquet_stable L T A μ s (f + c • g) hfgSection
  obtain ⟨Nf, hfst⟩ := jacquet_stable L T A μ s f hf
  obtain ⟨Ng, hgst⟩ := jacquet_stable L T A μ s g hg
  let N := max (max Nfg Nf) Ng
  have hNfg : Nfg ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hNf : Nf ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hNg : Ng ≤ N := le_max_right _ _
  rw [← hfg N hNfg, localIntAux_jacquetTrunc_add_smul L T A μ s f g hf hg c N,
    hfst N hNf, hgst N hNg]

/-- **jq:equiv** (10:322–329): `𝒥(π(n(t))f) = ψ(t)𝒥(f)` and `𝒥(π(z(ζ))f) = ζ𝒥(f)`. -/
theorem jacquet_equiv (L : FinLocalCover D H v) (T : TorusRep D H v) (A : AddCharData F)
    (μ : LocHaar v) (s : ℂ) (f : L.L → T.V) (hf : IsSection L T s f) :
    (∀ t, jacquet L A μ (rtr (L.n (Multiplicative.ofAdd t)) f) = A.ψ v t • jacquet L A μ f) ∧
    ∀ ζ, jacquet L A μ (rtr (L.z ζ) f) = ((ζ : ℂˣ) : ℂ) • jacquet L A μ f := by
  constructor
  · intro t
    let n := L.n (Multiplicative.ofAdd t)
    have hft : IsSection L T s (rtr n f) := hf.rtr n
    obtain ⟨Nft, hstft⟩ := jacquet_stable L T A μ s (rtr n f) hft
    obtain ⟨Nf, hstf⟩ := jacquet_stable L T A μ s f hf
    obtain ⟨Nt, htball⟩ := localIntAux_exists_ballNeg_nat t
    let N := max (max Nft Nf) Nt
    have hNft : Nft ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
    have hNf : Nf ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
    have hNt : Nt ≤ N := le_max_right _ _
    have htN : t ∈ ball v (-(N : ℤ)) := localIntAux_ballNeg_nat_mono hNt htball
    calc
      jacquet L A μ (rtr n f) = jacquetTrunc L A μ N (rtr n f) := (hstft N hNft).symm
      _ = A.ψ v t • jacquetTrunc L A μ N f := localIntAux_jacquetTrunc_unipotent L A μ N f t htN
      _ = A.ψ v t • jacquet L A μ f := by rw [hstf N hNf]
  · intro ζ
    have hfζ : IsSection L T s (rtr (L.z ζ) f) := hf.rtr (L.z ζ)
    obtain ⟨Nζ, hstζ⟩ := jacquet_stable L T A μ s (rtr (L.z ζ) f) hfζ
    obtain ⟨Nf, hstf⟩ := jacquet_stable L T A μ s f hf
    let N := max Nζ Nf
    have hNζ : Nζ ≤ N := le_max_left _ _
    have hNf : Nf ≤ N := le_max_right _ _
    calc
      jacquet L A μ (rtr (L.z ζ) f) = jacquetTrunc L A μ N (rtr (L.z ζ) f) :=
        (hstζ N hNζ).symm
      _ = ((ζ : ℂˣ) : ℂ) • jacquetTrunc L A μ N f :=
        localIntAux_jacquetTrunc_central L T A μ s N f hf ζ
      _ = ((ζ : ℂˣ) : ℂ) • jacquet L A μ f := by rw [hstf N hNf]

/-- **jq:bigcell**: the Jacquet integral of a big-cell section on the torus:
`𝒥(π(a(y)) f_φ) = ‖y‖^{1/2-s} σ(a(y⁻¹)) φ̂(y)`, `φ̂(y) = ∫ ψ(-yt) φ(t) dt`. -/
theorem jacquet_bigCell (L : FinLocalCover D H v) (T : TorusRep D H v) (A : AddCharData F)
    (μ : LocHaar v) (s : ℂ) (φ : v.adicCompletion F → T.V) (hφ : IsLocallyConstant φ)
    (hc : HasCompactSupport φ) (y : (v.adicCompletion F)ˣ) :
    jacquet L A μ (rtr (L.a y) (bigCell L T s φ)) =
      ((absFin v y : ℂ) ^ ((1 : ℂ) / 2 - s)) •
        T.σa y⁻¹ (∫ t, A.ψ v (-((y : v.adicCompletion F) * t)) • φ t ∂μ.μ) := by
  let K := v.adicCompletion F
  let C : ℂ := ((absFin v (y⁻¹ : Kˣ) : ℝ) : ℂ) ^ ((1 : ℂ) / 2 + s)
  have hyInvVal : ((y⁻¹ : Kˣ) : K) = (y : K)⁻¹ := by simp
  let kfun : K → T.V := fun x => A.ψ v (-x) • φ (x * (y : K)⁻¹)
  let σ : T.V →L[ℂ] T.V := (T.σa y⁻¹).toContinuousLinearMap
  have hwa : L.w * L.a y = L.a y⁻¹ * L.w := by
    have hwInv : L.w⁻¹ = L.w := (eq_inv_of_mul_eq_one_left L.w_sq).symm
    calc
      L.w * L.a y = (L.w * L.a y * L.w⁻¹) * L.w := by group
      _ = L.a y⁻¹ * L.w := by rw [L.lift_wa]
  have hgroup (x : K) :
      L.w * L.n (Multiplicative.ofAdd x) * L.a y =
        L.a y⁻¹ * L.w * L.n (Multiplicative.ofAdd (x * (y : K)⁻¹)) := by
    calc
      L.w * L.n (Multiplicative.ofAdd x) * L.a y =
          L.w * (L.n (Multiplicative.ofAdd x) * L.a y) := by simp [mul_assoc]
      _ = L.w * (L.a y * L.n (Multiplicative.ofAdd (x * (y : K)⁻¹))) := by
        rw [L.lift_na]
        rw [hyInvVal]
      _ = (L.w * L.a y) * L.n (Multiplicative.ofAdd (x * (y : K)⁻¹)) := by
        simp [mul_assoc]
      _ = (L.a y⁻¹ * L.w) * L.n (Multiplicative.ofAdd (x * (y : K)⁻¹)) := by rw [hwa]
      _ = L.a y⁻¹ * L.w * L.n (Multiplicative.ofAdd (x * (y : K)⁻¹)) := by simp [mul_assoc]
  have happly (x : K) :
      bigCell L T s φ (L.w * L.n (Multiplicative.ofAdd x) * L.a y) =
        C • T.σa y⁻¹ (φ (x * (y : K)⁻¹)) := by
    rw [hgroup x]
    simpa [C, smul_smul] using
      (bigCell_apply L T s φ 0 (1 : rootsOfUnity 3 ℂ) y⁻¹ (x * (y : K)⁻¹))
  have hpoint (x : K) :
      A.ψ v (-x) • (rtr (L.a y) (bigCell L T s φ))
          (L.w * L.n (Multiplicative.ofAdd x)) = C • σ (kfun x) := by
    change A.ψ v (-x) • bigCell L T s φ
      (L.w * L.n (Multiplicative.ofAdd x) * L.a y) = _
    rw [happly x]
    simp only [kfun, σ, map_smul, smul_smul]
    congr 1
    ring
  have hkLC := localIntAux_fourierKernel_locallyConstant T A φ hφ y
  have hkLC' : IsLocallyConstant kfun := by simpa [kfun, hyInvVal] using hkLC
  have hkCompact := localIntAux_fourierKernel_hasCompactSupport T A φ hc y
  have hkCompact' : HasCompactSupport kfun := by simpa [kfun, hyInvVal] using hkCompact
  have hkCont : Continuous kfun := hkLC'.continuous
  have hkInt : Integrable kfun μ.μ := hkCont.integrable_of_hasCompactSupport hkCompact'
  obtain ⟨N0, hN0⟩ := localIntAux_compact_subset_ballNeg_nat (s := tsupport kfun) hkCompact'
    (fun x => localIntAux_exists_ballNeg_nat x)
  have hkZero {x : K} (hx : x ∉ ball v (-(N0 : ℤ))) : kfun x = 0 := by
    by_contra hne
    have hsupport : x ∈ Function.support kfun := by
      change kfun x ≠ 0
      exact hne
    exact hx (hN0 (subset_tsupport kfun hsupport))
  let Fker : K → T.V := fun x => C • σ (kfun x)
  have hFkerZero {x : K} (hx : x ∉ ball v (-(N0 : ℤ))) : Fker x = 0 := by
    simp [Fker, hkZero hx]
  have hBMOpen (M : ℕ) : IsOpen (ball v (-(M : ℤ))) :=
    v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero
  have htrunc (M : ℕ) (hM : N0 ≤ M) :
      jacquetTrunc L A μ M (rtr (L.a y) (bigCell L T s φ)) = ∫ x, Fker x ∂μ.μ := by
    have hzeroM {x : K} (hx : x ∉ ball v (-(M : ℤ))) : kfun x = 0 := by
      apply hkZero
      intro hx0
      exact hx (localIntAux_ballNeg_nat_mono hM hx0)
    have hFzeroM {x : K} (hx : x ∉ ball v (-(M : ℤ))) : Fker x = 0 := by
      simp [Fker, hzeroM hx]
    unfold jacquetTrunc
    calc
      ∫ x in ball v (-(M : ℤ)), A.ψ v (-x) •
          (rtr (L.a y) (bigCell L T s φ)) (L.w * L.n (Multiplicative.ofAdd x)) ∂μ.μ =
        ∫ x in ball v (-(M : ℤ)), Fker x ∂μ.μ := by
          apply integral_congr_ae
          filter_upwards [] with x
          exact hpoint x
      _ = ∫ x, Fker x ∂μ.μ :=
        localIntAux_setIntegral_eq_integral_of_zero_off (hBMOpen M).measurableSet Fker
          (fun x hx => hFzeroM hx)
  have hfull : (∫ x, Fker x ∂μ.μ) =
      C • σ (∫ x, kfun x ∂μ.μ) := by
    calc
      ∫ x, Fker x ∂μ.μ = C • ∫ x, σ (kfun x) ∂μ.μ := by
        simp only [Fker]
        rw [integral_smul]
      _ = C • σ (∫ x, kfun x ∂μ.μ) := by
        rw [ContinuousLinearMap.integral_comp_comm σ hkInt]
  have hEq : (fun M : ℕ => jacquetTrunc L A μ M
        (rtr (L.a y) (bigCell L T s φ))) =ᶠ[atTop] fun _ => ∫ x, Fker x ∂μ.μ := by
    filter_upwards [eventually_atTop.2 ⟨N0, fun M hM => hM⟩] with M hM
    exact htrunc M hM
  have hlim : Tendsto (fun M : ℕ => jacquetTrunc L A μ M
      (rtr (L.a y) (bigCell L T s φ))) atTop (𝓝 (∫ x, Fker x ∂μ.μ)) :=
    tendsto_const_nhds.congr' hEq.symm
  have hjac : jacquet L A μ (rtr (L.a y) (bigCell L T s φ)) = ∫ x, Fker x ∂μ.μ := by
    change limUnder atTop (fun M : ℕ => jacquetTrunc L A μ M
      (rtr (L.a y) (bigCell L T s φ))) = _
    exact hlim.limUnder_eq
  let q : ℝ := absFin v y
  let fourier : T.V := ∫ t, A.ψ v (-((y : K) * t)) • φ t ∂μ.μ
  have hqpos : 0 < q := by dsimp [q]; exact absFin_pos y.ne_zero
  have hcompose (t : K) : (y : K) * t * (y : K)⁻¹ = t := by
    calc
      (y : K) * t * (y : K)⁻¹ = ((y : K) * (y : K)⁻¹) * t := by ring
      _ = t := by simp
  have hFourier : ∫ t, kfun ((y : K) * t) ∂μ.μ = fourier := by
    apply integral_congr_ae
    filter_upwards [] with t
    dsimp [kfun, fourier]
    rw [hcompose t]
  have hscale := LocHaar.integral_comp_mul μ y kfun
  have hscaleI : (∫ x, kfun x ∂μ.μ) = q • fourier := by
    calc
      ∫ x, kfun x ∂μ.μ = q • (q⁻¹ • ∫ x, kfun x ∂μ.μ) := by
        simp [smul_smul, hqpos.ne']
      _ = q • ∫ t, kfun ((y : K) * t) ∂μ.μ := by rw [← hscale]
      _ = q • fourier := by rw [hFourier]
  have hscaleC : (∫ x, kfun x ∂μ.μ) = (q : ℂ) • fourier := by
    calc
      ∫ x, kfun x ∂μ.μ = q • fourier := hscaleI
      _ = (q : ℂ) • fourier := by
        symm
        exact IsScalarTower.algebraMap_smul (R := ℝ) (A := ℂ) (M := T.V) q fourier
  have hInv : absFin v (y⁻¹ : Kˣ) = (absFin v y)⁻¹ := by
    have hprod : absFin v y * absFin v (y⁻¹ : Kˣ) = 1 := by
      calc
        absFin v y * absFin v (y⁻¹ : Kˣ) = absFin v (y * y⁻¹) :=
          (absFin_mul v y y⁻¹).symm
        _ = absFin v (1 : K) := by congr 1; simp
        _ = 1 := by
          unfold absFin
          rw [dif_pos (HeightOneSpectrum.absNorm_ne_zero v)]
          simp
    have hqinv := eq_inv_of_mul_eq_one_left hprod
    calc
      absFin v (y⁻¹ : Kˣ) = ((absFin v (y⁻¹ : Kˣ))⁻¹)⁻¹ := by simp
      _ = (absFin v y)⁻¹ := by rw [← hqinv]
  have hbase : ((absFin v (y⁻¹ : Kˣ) : ℝ) : ℂ) = (q : ℂ)⁻¹ := by
    dsimp [q]
    exact_mod_cast hInv
  have hqComplex : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have hcoef : C * (q : ℂ) = (q : ℂ) ^ ((1 : ℂ) / 2 - s) := by
    have hbasePow : C = (q : ℂ) ^ (-((1 : ℂ) / 2 + s)) := by
      dsimp [C]
      rw [hbase, Complex.inv_cpow_ofReal_nonneg hqpos.le ((1 : ℂ) / 2 + s)]
      rw [← Complex.cpow_neg]
    calc
      C * (q : ℂ) = (q : ℂ) ^ (-((1 : ℂ) / 2 + s)) * (q : ℂ) := by rw [hbasePow]
      _ = (q : ℂ) ^ (-((1 : ℂ) / 2 + s)) * (q : ℂ) ^ (1 : ℂ) := by
        rw [Complex.cpow_one]
      _ = (q : ℂ) ^ (-((1 : ℂ) / 2 + s) + 1) := by
        rw [← Complex.cpow_add _ _ hqComplex]
      _ = (q : ℂ) ^ ((1 : ℂ) / 2 - s) := by congr 1 <;> ring
  calc
    jacquet L A μ (rtr (L.a y) (bigCell L T s φ)) = ∫ x, Fker x ∂μ.μ := hjac
    _ = C • σ (∫ x, kfun x ∂μ.μ) := hfull
    _ = (C * (q : ℂ)) • σ fourier := by
      calc
        _ = C • σ ((q : ℂ) • fourier) := by rw [hscaleC]
        _ = (C * (q : ℂ)) • σ fourier := by rw [map_smul, smul_smul]
    _ = ((absFin v y : ℂ) ^ ((1 : ℂ) / 2 - s)) •
        T.σa y⁻¹ fourier := by
      rw [hcoef]
      simp [q, σ, LinearMap.coe_toContinuousLinearMap']


end LocalInt

end ArtinPrimitiveRoots.A1.Theta

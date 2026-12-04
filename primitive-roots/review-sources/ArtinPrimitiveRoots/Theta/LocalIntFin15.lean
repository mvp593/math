import ArtinPrimitiveRoots.Theta.LocalIntFin14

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

set_option maxHeartbeats 5000000
/-- **jq:rotated**: the rotated big-cell section, `𝒥(π(a(y)w) f_φ) = ‖y‖^{1/2-s} σ(a(y⁻¹)) F̂(y)` with
`F(c) = f_φ(n̄(c)) = ‖c‖^{-1-2s} σ(a(-c⁻²)) φ(c⁻¹)` (`F = 0` near `0`). -/
theorem jacquet_rotated (L : FinLocalCover D H v) (T : TorusRep D H v) (A : AddCharData F)
    (μ : LocHaar v) (s : ℂ) (hs : 0 < s.re) (φ : v.adicCompletion F → T.V)
    (hφ : IsLocallyConstant φ) (hc : HasCompactSupport φ) (y : (v.adicCompletion F)ˣ) :
    jacquet L A μ (rtr (L.a y * L.w) (bigCell L T s φ)) =
      ((absFin v y : ℂ) ^ ((1 : ℂ) / 2 - s)) •
        T.σa y⁻¹ (∫ c, A.ψ v (-((y : v.adicCompletion F) * c)) •
          bigCell L T s φ (L.nbar (Multiplicative.ofAdd c)) ∂μ.μ) := by
  classical
  let K := v.adicCompletion F
  let f : L.L → T.V := bigCell L T s φ
  have hf : IsSection L T s f := bigCell_isSection L T s φ hφ hc
  let g : L.L := L.a y * L.w
  let G : K → T.V := fun x => f (L.w * L.n (Multiplicative.ofAdd x) * g)
  have hGint : Integrable G μ.μ := by
    exact localIntAux_section_intertwine_integrable L T μ s hs f hf g
  let phaseOuter : K → ℂ := fun x => A.ψ v (-x)
  let outer : K → T.V := fun x => phaseOuter x • G x
  have hphaseOuterLC : IsLocallyConstant phaseOuter := by
    have hpsi := localIntAux_addChar_locallyConstant (v := v) A
    apply hpsi.comp_continuous
    exact continuous_neg
  have houterAEStrong : AEStronglyMeasurable outer μ.μ := by
    exact hphaseOuterLC.continuous.aestronglyMeasurable.smul hGint.aestronglyMeasurable
  have houterNorm (x : K) : ‖outer x‖ = ‖G x‖ := by
    change ‖phaseOuter x • G x‖ = ‖G x‖
    rw [norm_smul, localIntAux_addChar_norm_one (v := v) A (-x), one_mul]
  have houterInt : Integrable outer μ.μ :=
    hGint.mono houterAEStrong (ae_of_all _ fun x => (houterNorm x).le)
  let F0 : K → T.V := fun c => f (L.nbar (Multiplicative.ofAdd c))
  have hF0base : Integrable F0 μ.μ := by
    have h := localIntAux_section_intertwine_integrable L T μ s hs f hf L.w
    apply h.congr
    filter_upwards [] with c
    dsimp [F0]
    rw [L.w_n_w]
  let fourierKernel : K → T.V := fun c =>
    A.ψ v (-((y : K) * c)) • F0 c
  have hfourierPhaseLC : IsLocallyConstant (fun c : K => A.ψ v (-((y : K) * c))) := by
    apply (localIntAux_addChar_locallyConstant A).comp_continuous
    exact continuous_neg.comp (continuous_const.mul continuous_id)
  have hfourierAEStrong : AEStronglyMeasurable fourierKernel μ.μ :=
    hfourierPhaseLC.continuous.aestronglyMeasurable.smul hF0base.aestronglyMeasurable
  have hfourierNorm (c : K) : ‖fourierKernel c‖ = ‖F0 c‖ := by
    change ‖A.ψ v (-((y : K) * c)) • F0 c‖ = ‖F0 c‖
    rw [norm_smul, localIntAux_addChar_norm_one (v := v) A (-((y : K) * c)), one_mul]
  have hfourierInt : Integrable fourierKernel μ.μ :=
    hF0base.mono hfourierAEStrong (ae_of_all _ fun c => (hfourierNorm c).le)
  let C : ℂ := ((absFin v (y⁻¹ : Kˣ) : ℝ) : ℂ) ^ ((1 : ℂ) / 2 + s)
  let σ : T.V →L[ℂ] T.V := (T.σa y⁻¹).toContinuousLinearMap
  let yInv : K := ((y⁻¹ : Kˣ) : K)
  have hwa : L.w * L.a y = L.a y⁻¹ * L.w := by
    have hwInv : L.w⁻¹ = L.w := (eq_inv_of_mul_eq_one_left L.w_sq).symm
    calc
      L.w * L.a y = (L.w * L.a y * L.w⁻¹) * L.w := by group
      _ = L.a y⁻¹ * L.w := by rw [L.lift_wa]
  have hgroup (x : K) :
      L.w * L.n (Multiplicative.ofAdd x) * (L.a y * L.w) =
        L.a y⁻¹ * L.nbar (Multiplicative.ofAdd (x * yInv)) := by
    have htor (z : K) :
        L.w * L.n (Multiplicative.ofAdd z) * L.a y =
          L.a y⁻¹ * L.w * L.n (Multiplicative.ofAdd (z * yInv)) := by
      calc
        L.w * L.n (Multiplicative.ofAdd z) * L.a y =
            L.w * (L.n (Multiplicative.ofAdd z) * L.a y) := by simp [mul_assoc]
        _ = L.w * (L.a y * L.n (Multiplicative.ofAdd (z * yInv))) := by
          rw [L.lift_na]
        _ = (L.w * L.a y) * L.n (Multiplicative.ofAdd (z * yInv)) := by simp [mul_assoc]
        _ = (L.a y⁻¹ * L.w) * L.n (Multiplicative.ofAdd (z * yInv)) := by rw [hwa]
        _ = L.a y⁻¹ * L.w * L.n (Multiplicative.ofAdd (z * yInv)) := by simp [mul_assoc]
    calc
      L.w * L.n (Multiplicative.ofAdd x) * (L.a y * L.w) =
          (L.w * L.n (Multiplicative.ofAdd x) * L.a y) * L.w := by group
      _ = (L.a y⁻¹ * L.w * L.n (Multiplicative.ofAdd (x * yInv))) * L.w := by rw [htor]
      _ = L.a y⁻¹ * (L.w * L.n (Multiplicative.ofAdd (x * yInv)) * L.w) := by group
      _ = L.a y⁻¹ * L.nbar (Multiplicative.ofAdd (x * yInv)) := by rw [L.w_n_w]
  have hcov (c : K) :
      f (L.a y⁻¹ * L.nbar (Multiplicative.ofAdd c)) =
        C • T.σa y⁻¹ (F0 c) := by
    have h := hf.1 0 y⁻¹ (L.nbar (Multiplicative.ofAdd c))
    simpa [C, F0] using h
  have hpoint (x : K) : outer x = C • σ (fourierKernel (x * yInv)) := by
    have hcomp : (y : K) * (x * yInv) = x := by
      calc
        (y : K) * (x * yInv) = ((y : K) * yInv) * x := by ring
        _ = x := by simp [yInv]
    have hphase : A.ψ v (-x) = A.ψ v (-((y : K) * (x * yInv))) := by rw [hcomp]
    change A.ψ v (-x) • f (L.w * L.n (Multiplicative.ofAdd x) * (L.a y * L.w)) = _
    rw [hgroup x, hcov (x * yInv)]
    simp [fourierKernel, σ, map_smul, hphase, smul_smul, mul_comm]
  have hInv : absFin v (y⁻¹ : Kˣ) = (absFin v y)⁻¹ := by
    have hprod : absFin v y * absFin v (y⁻¹ : Kˣ) = 1 := by
      simpa [absFin_eq_norm] using (absFin_mul v y y⁻¹).symm
    have hAB : absFin v y = (absFin v (y⁻¹ : Kˣ))⁻¹ :=
      eq_inv_of_mul_eq_one_left hprod
    calc
      absFin v (y⁻¹ : Kˣ) = ((absFin v (y⁻¹ : Kˣ))⁻¹)⁻¹ := by simp
      _ = (absFin v y)⁻¹ := by rw [← hAB]
  let q : ℝ := absFin v y
  have hqpos : 0 < q := by dsimp [q]; exact absFin_pos y.ne_zero
  have hqComplex : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have hbase : ((absFin v (y⁻¹ : Kˣ) : ℝ) : ℂ) = (q : ℂ)⁻¹ := by
    dsimp [q]
    exact_mod_cast hInv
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
  have hballUnion : (⋃ N : ℕ, ball v (-(N : ℤ))) = (Set.univ : Set K) := by
    ext x
    constructor
    · intro _
      simp
    · intro _
      obtain ⟨N, hN⟩ := localIntAux_exists_ballNeg_nat x
      exact Set.mem_iUnion.mpr ⟨N, hN⟩
  have hballUnion' :
      (⋃ N : ℕ, {z : K | Valued.v z ≤ WithZero.exp (-(-(N : ℤ)))}) =
        (Set.univ : Set K) := by
    simpa only [ball] using hballUnion
  have hballMono : Monotone (fun N : ℕ => ball v (-(N : ℤ))) := by
    intro N M hNM
    exact localIntAux_ballNeg_nat_mono hNM
  have hballInt := tendsto_setIntegral_of_monotone
    (fun N => (v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero).measurableSet)
    hballMono houterInt.integrableOn
  rw [hballUnion'] at hballInt
  have hlim : Tendsto (fun N : ℕ => jacquetTrunc L A μ N (rtr g f)) atTop
      (𝓝 (∫ x, outer x ∂μ.μ)) := by
    simpa [jacquetTrunc, ball, outer, phaseOuter, G, g, rtr, setIntegral_univ] using hballInt
  have hjac : jacquet L A μ (rtr g f) = ∫ x, outer x ∂μ.μ := by
    change limUnder atTop (fun N : ℕ => jacquetTrunc L A μ N (rtr g f)) = _
    exact hlim.limUnder_eq
  have hscale := LocHaar.integral_comp_mul μ (y⁻¹) (fun c => σ (fourierKernel c))
  have hmulComm :
      (∫ x, σ (fourierKernel (x * yInv)) ∂μ.μ) =
        ∫ x, σ (fourierKernel (yInv * x)) ∂μ.μ := by
    apply integral_congr_ae
    filter_upwards [] with x
    congr 2 <;> ring
  have hscaled :
      (∫ x, σ (fourierKernel (x * yInv)) ∂μ.μ) =
        (q : ℂ) • σ (∫ c, fourierKernel c ∂μ.μ) := by
    calc
      _ = ∫ x, σ (fourierKernel (yInv * x)) ∂μ.μ := hmulComm
      _ = (absFin v (y⁻¹ : Kˣ))⁻¹ • ∫ x, σ (fourierKernel x) ∂μ.μ := by
        simpa [yInv] using hscale
      _ = q • σ (∫ c, fourierKernel c ∂μ.μ) := by
        rw [hInv, inv_inv, ContinuousLinearMap.integral_comp_comm σ hfourierInt]
      _ = (q : ℂ) • σ (∫ c, fourierKernel c ∂μ.μ) := by
        symm
        exact IsScalarTower.algebraMap_smul (R := ℝ) (A := ℂ) (M := T.V) q
          (σ (∫ c, fourierKernel c ∂μ.μ))
  have hfull :
      (∫ x, outer x ∂μ.μ) =
        (C * (q : ℂ)) • σ (∫ c, fourierKernel c ∂μ.μ) := by
    calc
      (∫ x, outer x ∂μ.μ) = ∫ x, C • σ (fourierKernel (x * yInv)) ∂μ.μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact hpoint x
      _ = C • ∫ x, σ (fourierKernel (x * yInv)) ∂μ.μ := by rw [integral_smul]
      _ = C • ((q : ℂ) • σ (∫ c, fourierKernel c ∂μ.μ)) := by rw [hscaled]
      _ = (C * (q : ℂ)) • σ (∫ c, fourierKernel c ∂μ.μ) := by rw [smul_smul]
  calc
    jacquet L A μ (rtr (L.a y * L.w) f) = ∫ x, outer x ∂μ.μ := by simpa [g] using hjac
    _ = ((absFin v y : ℂ) ^ ((1 : ℂ) / 2 - s)) •
        T.σa y⁻¹ (∫ c, fourierKernel c ∂μ.μ) := by
      rw [hfull, hcoef]
      simp [σ, q, LinearMap.coe_toContinuousLinearMap']


end LocalInt

end ArtinPrimitiveRoots.A1.Theta

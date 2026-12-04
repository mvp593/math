import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part022

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

open ArtinPrimitiveRoots.A1.Spec
open Submodule
theorem seedAux_seedTerm_compact_bcf_entire
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F))
    (A : ℝ) (τ : ℝ → ℝ) (hτ : IsCuspCutoff A τ)
    (K : Set (Coord F)) (hK : IsCompact K) (hKpos : K ⊆ posSet F)
    (q : CuspCosets F Γ σ) :
    ∃ Φ : ℂ → (K →ᵇ ℂ), AnalyticOnNhd ℂ Φ Set.univ ∧
      ∀ s p, Φ s p = seedTerm F Γ σ τ s (ptX F p.1) q := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let b : SL(2,F) := σ⁻¹ * toSLF F ((q.out : Γ) : SL(2,𝓞 F))
  let H : Coord F → ℝ := fun p =>
    normHeight F (σ⁻¹ • ((q.out : Γ) • ptX F p))
  have hHbase : ContDiffOn ℝ ∞
      (fun p => normHeight F (b • ptX F p)) (posSet F) := seedAux_seedHeight_action_smooth b
  have hHdef : H = fun p => normHeight F (b • ptX F p) := by
    funext p
    dsimp [H, b]
    rw [mul_smul]
    rfl
  have hH : ContDiffOn ℝ ∞ H (posSet F) := by
    rw [hHdef]
    exact hHbase
  have hHpos (p : Coord F) (hp : p ∈ posSet F) : 0 < H p := by
    dsimp [H]
    exact seedAux_seedNormHeight_pos (σ⁻¹ • ((q.out : Γ) • ptX F p))
  have hHcont : Continuous (fun p : K => H p.1) :=
    hH.continuousOn.comp_continuous continuous_subtype_val
      (fun p => hKpos p.2)
  let hC : C(K,ℝ) := ⟨fun p => H p.1, hHcont⟩
  let hLog : C(K,ℂ) := ⟨fun p => (Real.log (H p.1) : ℂ), by
    have hlog : Continuous (fun p : K => Real.log (H p.1)) :=
      hHcont.log (fun p => (hHpos p.1 (hKpos p.2)).ne')
    exact Complex.ofRealCLM.continuous.comp hlog⟩
  let hTau : C(K,ℂ) := ⟨fun p => (τ (H p.1) : ℂ), by
    exact Complex.ofRealCLM.continuous.comp (hτ.1.continuous.comp hHcont)⟩
  let logB : K →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact hLog
  let tauB : K →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact hTau
  let Φ : ℂ → (K →ᵇ ℂ) := fun s =>
    tauB * NormedSpace.exp ((1 + 2 * s) • logB)
  have hArg : AnalyticOnNhd ℂ (fun s : ℂ => (1 + 2 * s) • logB) Set.univ := by
    intro s hs
    fun_prop
  have hExp : AnalyticOnNhd ℂ (fun s : ℂ =>
      NormedSpace.exp ((1 + 2 * s) • logB)) Set.univ := by
    intro s hs
    exact (NormedSpace.exp_analytic _).comp (hArg s hs)
  have hΦ : AnalyticOnNhd ℂ Φ Set.univ := by
    fun_prop
  refine ⟨Φ, hΦ, ?_⟩
  intro s p
  let ev : (K →ᵇ ℂ) →+* ℂ :=
    { toFun := fun f => f p
      map_one' := by simp
      map_mul' _ _ := by simp
      map_zero' := by simp
      map_add' _ _ := by simp }
  have hev : Continuous ev := by
    change Continuous (fun f : K →ᵇ ℂ => f p)
    exact (BoundedContinuousFunction.evalCLM ℂ p).continuous
  have hmap := NormedSpace.map_exp ev hev ((1 + 2 * s) • logB)
  have hexp : (NormedSpace.exp ((1 + 2 * s) • logB)) p =
      Complex.exp ((1 + 2 * s) * (Real.log (H p.1) : ℂ)) := by
    change ev (NormedSpace.exp ((1 + 2 * s) • logB)) = _
    rw [hmap]
    rw [← Complex.exp_eq_exp_ℂ]
    congr 1
  have hpow : (H p.1 : ℂ) ^ (1 + 2 * s) =
      Complex.exp ((1 + 2 * s) * (Real.log (H p.1) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr
      (hHpos p.1 (hKpos p.2)).ne')]
    rw [← Complex.ofReal_log (le_of_lt (hHpos p.1 (hKpos p.2))), mul_comm]
  have hheight : H p.1 =
      normHeight F
        (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ptX F p.1)) := rfl
  change tauB p * (NormedSpace.exp ((1 + 2 * s) • logB)) p = _
  rw [hexp]
  change (τ (H p.1) : ℂ) *
      Complex.exp ((1 + 2 * s) * (Real.log (H p.1) : ℂ)) = _
  simp only [seedTerm]
  rw [← hheight, hpow]

set_option maxHeartbeats 1000000 in
theorem seedAux_seedTerm_compact_deriv_bcf_entire
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F))
    (A : ℝ) (τ : ℝ → ℝ) (hτ : IsCuspCutoff A τ)
    (K : Set (Coord F)) (hK : IsCompact K) (hKpos : K ⊆ posSet F)
    (q : CuspCosets F Γ σ) (n : ℕ) (v : Fin n → Coord F) :
    ∃ Φ : ℂ → (K →ᵇ ℂ), AnalyticOnNhd ℂ Φ Set.univ ∧
      ∀ s p, Φ s p = iteratedFDeriv ℝ n
        (fun x => seedTerm F Γ σ τ s (ptX F x) q) p.1 v := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let bmat : SL(2,F) := σ⁻¹ * toSLF F ((q.out : Γ) : SL(2,𝓞 F))
  let H : Coord F → ℝ := fun p =>
    normHeight F (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ptX F p))
  have hHbase : ContDiffOn ℝ ∞
      (fun p => normHeight F (bmat • ptX F p)) (posSet F) :=
    seedAux_seedHeight_action_smooth bmat
  have hHdef : H = fun p => normHeight F (bmat • ptX F p) := by
    funext p
    dsimp [H, bmat]
    rw [mul_smul]
    rfl
  have hH : ContDiffOn ℝ ∞ H (posSet F) := by
    rw [hHdef]
    exact hHbase
  have hHpos (p : Coord F) (hp : p ∈ posSet F) : 0 < H p := by
    dsimp [H]
    exact seedAux_seedNormHeight_pos
      (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ptX F p))
  let b : Coord F → ℂ := fun p => (τ (H p) : ℂ)
  let ell : Coord F → ℂ := fun p => (Real.log (H p) : ℂ)
  have hb : ContDiffOn ℝ ∞ b (posSet F) := by
    have htauH : ContDiffOn ℝ ∞ (fun p => τ (H p)) (posSet F) := hτ.1.comp_contDiffOn hH
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn htauH
  have hell : ContDiffOn ℝ ∞ ell (posSet F) := by
    have hlog : ContDiffOn ℝ ∞ (fun p => Real.log (H p)) (posSet F) :=
      hH.log (fun p hp => (hHpos p hp).ne')
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn hlog
  have hcoeff (k : ℕ) : ContDiffOn ℝ ∞
      (seedAux_seedExpCoeff b ell n v k) (posSet F) :=
    seedAux_seedExpCoeff_contDiffOn b ell hb hell n v k
  have hcoeffCont (k : ℕ) : Continuous (fun p : K => seedAux_seedExpCoeff b ell n v k p.1) :=
    (hcoeff k).continuousOn.comp_continuous continuous_subtype_val
      (fun p => hKpos p.2)
  let coeffC (k : ℕ) : C(K,ℂ) :=
    ⟨fun p => seedAux_seedExpCoeff b ell n v k p.1, hcoeffCont k⟩
  let coeffB (k : ℕ) : K →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact (coeffC k)
  have hcoeffBval (k : ℕ) (p : K) : coeffB k p = seedAux_seedExpCoeff b ell n v k p.1 := rfl
  have hlogCont : Continuous (fun p : K => ell p.1) :=
    hell.continuousOn.comp_continuous continuous_subtype_val (fun p => hKpos p.2)
  let ellC : C(K,ℂ) := ⟨fun p => ell p.1, hlogCont⟩
  let ellB : K →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact ellC
  have hellBval (p : K) : ellB p = ell p.1 := rfl
  let aParam : ℂ → ℂ := fun s => 1 + 2 * s
  let polyB : ℂ → (K →ᵇ ℂ) := fun s =>
    ∑ k ∈ Finset.range (n + 1), (aParam s) ^ k • coeffB k
  let expB : ℂ → (K →ᵇ ℂ) := fun s => NormedSpace.exp (aParam s • ellB)
  let Φ : ℂ → (K →ᵇ ℂ) := fun s => expB s * polyB s
  have harg : AnalyticOnNhd ℂ (fun s : ℂ => aParam s • ellB) Set.univ := by
    intro s hs
    fun_prop
  have hexp : AnalyticOnNhd ℂ expB Set.univ := by
    intro s hs
    exact (NormedSpace.exp_analytic _).comp (harg s hs)
  have hpoly : AnalyticOnNhd ℂ polyB Set.univ := by
    intro s hs
    fun_prop
  have hΦ : AnalyticOnNhd ℂ Φ Set.univ := by
    intro s hs
    exact (hexp s hs).mul (hpoly s hs)
  have hExpVal (s : ℂ) (p : K) : expB s p =
      Complex.exp (aParam s * ell p.1) := by
    let ev : (K →ᵇ ℂ) →+* ℂ :=
      { toFun := fun f => f p
        map_one' := by simp
        map_mul' _ _ := by simp
        map_zero' := by simp
        map_add' _ _ := by simp }
    have hev : Continuous ev := by
      change Continuous (fun f : K →ᵇ ℂ => f p)
      exact (BoundedContinuousFunction.evalCLM ℂ p).continuous
    have hmap := NormedSpace.map_exp ev hev (aParam s • ellB)
    have hsmul : ev (aParam s • ellB) = aParam s * ell p.1 := by
      change (aParam s • ellB) p = _
      simp [hellBval, smul_eq_mul]
    change ev (NormedSpace.exp (aParam s • ellB)) = _
    rw [hmap, hsmul, ← Complex.exp_eq_exp_ℂ]
  have hpolyVal (s : ℂ) (p : K) : polyB s p =
      ∑ k ∈ Finset.range (n + 1), (aParam s) ^ k * seedAux_seedExpCoeff b ell n v k p.1 := by
    simp [polyB, Finset.sum_apply, BoundedContinuousFunction.sum_apply,
      coeffB, hcoeffBval, smul_eq_mul]
  have hEqProfile (s : ℂ) (p : Coord F) (hp : p ∈ posSet F) :
      seedTerm F Γ σ τ s (ptX F p) q = b p * Complex.exp (aParam s * ell p) := by
    have hpow := seedAux_seedLogProfile_log τ (aParam s) (hHpos p hp)
    change (τ (H p) : ℂ) * (H p : ℂ) ^ (aParam s) =
      (τ (H p) : ℂ) * Complex.exp (aParam s * (Real.log (H p) : ℂ))
    rw [← hpow]
    simp [seedAux_seedLogProfile, Real.exp_log (hHpos p hp)]
  refine ⟨Φ, hΦ, ?_⟩
  intro s p
  have hlocalEq :
      (fun x => seedTerm F Γ σ τ s (ptX F x) q) =ᶠ[𝓝 p.1]
        (fun x => b x * Complex.exp (aParam s * ell x)) := by
    filter_upwards [ArtinPrimitiveRoots.Proofs.spec_seed_p.seedAux_posSet_isOpen.mem_nhds
      (hKpos p.2)]
      with x hx
    exact hEqProfile s x hx
  have hderivEq := hlocalEq.iteratedFDeriv ℝ n
  have hderivAt := congrArg (fun D => D v) hderivEq.eq_of_nhds
  have hprofile := seedAux_seedExpProfile_iteratedFDeriv b ell hb hell (aParam s) n v p.1
    (hKpos p.2)
  calc
    Φ s p = Complex.exp (aParam s * ell p.1) *
        (∑ k ∈ Finset.range (n + 1), (aParam s)^k * seedAux_seedExpCoeff b ell n v k p.1) := by
      simp only [Φ, BoundedContinuousFunction.mul_apply]
      rw [hExpVal, hpolyVal]
    _ = iteratedFDeriv ℝ n
        (fun x => b x * Complex.exp (aParam s * ell x)) p.1 v := hprofile.symm
    _ = iteratedFDeriv ℝ n
        (fun x => seedTerm F Γ σ τ s (ptX F x) q) p.1 v := hderivAt.symm



end ArtinPrimitiveRoots.Proofs.spec_seed_p

import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part018

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

open ArtinPrimitiveRoots.A1.Spec
open Submodule
theorem seedAux_eisSeedDefect_compactSupport
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F))
    (A₀ A : ℝ) (hA₀ : 1 ≤ A₀) (hA : A₀ ≤ A)
    (τ : ℝ → ℝ) (hτ : IsCuspCutoff A τ) :
    ∃ K : Set (X F), IsCompact K ∧ ∀ s,
      {z | eisSeedDefect F Γ σ τ s z ≠ 0} ⊆ orbitSaturation F Γ K := by
  have hApos : 0 < A := lt_of_lt_of_le (by linarith) hA
  obtain ⟨K, hK, hreduce⟩ := seedAux_seedCuspBandReduction Γ σ A hApos
  refine ⟨K, hK, ?_⟩
  intro s z hz
  let p : Coord F := coordsX F z
  have hp : p ∈ posSet F := by
    intro w
    change 0 < height (z w)
    rw [height_eq_hyperbolicHeight]
    exact OAI.CubicEisenstein.hyperbolicHeight_pos (z w)
  have hpt : ptX F p = z := by
    rcases G1_h3_basics (F := F) with
      ⟨_, _, _, _, _, _, _, hptCoord, _, _, _, _⟩
    exact hptCoord z
  obtain ⟨T, hT⟩ := seedAux_eisSeedDefect_local_sum Γ σ A hApos τ hτ s p hp
  obtain ⟨U, hconj⟩ := hT
  rcases hconj with ⟨hU, hconj⟩
  rcases hconj with ⟨hpU, hconj⟩
  rcases hconj with ⟨hUpos, hconj⟩
  rcases hconj with ⟨_, hlocal⟩
  have hdef : eisSeedDefect F Γ σ τ s (ptX F p) ≠ 0 := by simpa [hpt] using hz
  have hsome : ∃ q ∈ T,
      totalLap F (fun x => seedTerm F Γ σ τ s x q) (ptX F p) -
        spectralParameter F s * seedTerm F Γ σ τ s (ptX F p) q ≠ 0 := by
    by_contra hnone
    push_neg at hnone
    have hsumzero : ∑ q ∈ T,
        (totalLap F (fun x => seedTerm F Γ σ τ s x q) (ptX F p) -
          spectralParameter F s * seedTerm F Γ σ τ s (ptX F p) q) = 0 :=
      Finset.sum_eq_zero (fun q hq => hnone q hq)
    have hzero : eisSeedDefect F Γ σ τ s (ptX F p) = 0 := by
      rw [hlocal p hpU, hsumzero]
    exact hdef hzero
  rcases hsome with ⟨q, hqT, hqdef⟩
  have hband := seedAux_seedTermDefect_height_band Γ σ A τ hτ s q (ptX F p) hqdef
  let zq : X F := ((q.out : Γ) : SL(2,𝓞 F)) • z
  have hloq : A ≤ normHeight F (σ⁻¹ • zq) := by
    simpa [zq, hpt] using hband.1
  have hhiq : normHeight F (σ⁻¹ • zq) ≤ 2 * A := by
    simpa [zq, hpt] using hband.2
  obtain ⟨γ, hγ⟩ := hreduce zq hloq hhiq
  refine ⟨(γ * q.out)⁻¹, ⟨γ • zq, hγ, ?_⟩⟩
  change ((γ * q.out)⁻¹ : Γ) •
      ((γ : Γ) • ((q.out : Γ) • z)) = z
  calc
    ((γ * q.out)⁻¹ : Γ) • ((γ : Γ) • ((q.out : Γ) • z)) =
        ((γ * q.out)⁻¹ : Γ) • ((γ * q.out : Γ) • z) := by rw [mul_smul]
    _ = z := inv_smul_smul _ _

theorem seedAux_eisSeed_compact_local_sum_open
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F))
    (A : ℝ) (hA : 0 < A) (τ : ℝ → ℝ) (hτ : IsCuspCutoff A τ)
    (K : Set (Coord F)) (hK : IsCompact K) (hKpos : K ⊆ posSet F) :
    ∃ T : Finset (CuspCosets F Γ σ),
      ∀ p, p ∈ K → ∃ U : Set (Coord F), IsOpen U ∧ p ∈ U ∧ U ⊆ posSet F ∧
        ∀ s x, x ∈ U → eisSeed F Γ σ τ s (ptX F x) =
          ∑ q ∈ T, seedTerm F Γ σ τ s (ptX F x) q := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hdata (p : K) :
      ∃ Q : Set (CuspCosets F Γ σ), Q.Finite ∧
        (∀ q, A ≤ normHeight F
          (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ptX F p.1)) → q ∈ Q) ∧
        ∃ U : Set (Coord F), IsOpen U ∧ p.1 ∈ U ∧ U ⊆ posSet F ∧
          ∀ x ∈ U, ∀ q ∉ Q, normHeight F
            (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ptX F x)) ≤ A := by
    exact seedAux_seedHighCosets_finite Γ σ A hA p.1 (hKpos p.2)
  choose Q hQ hcenter hUData using hdata
  choose U hUopen hUcenter hUpos hbelow using hUData
  have hcover : (K : Set (Coord F)) ⊆ ⋃ p : K, U p := by
    intro x hx
    let p : K := ⟨x, hx⟩
    exact Set.mem_iUnion.mpr ⟨p, hUcenter p⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUopen hcover
  let T : Finset (CuspCosets F Γ σ) :=
    t.biUnion (fun p => (hQ p).toFinset)
  have hqnot (i : K) (hi : i ∈ t) (q : CuspCosets F Γ σ) (hqT : q ∉ T) :
      q ∉ Q i := by
    intro hqi
    apply hqT
    change q ∈ t.biUnion (fun p => (hQ p).toFinset)
    apply Finset.mem_biUnion.mpr
    refine ⟨i, hi, ?_⟩
    simpa using hqi
  refine ⟨T, ?_⟩
  intro p hp
  rcases Set.mem_iUnion.mp (ht hp) with ⟨i, hip⟩
  rcases Set.mem_iUnion.mp hip with ⟨hi, hpi⟩
  refine ⟨U i, hUopen i, hpi, hUpos i, ?_⟩
  intro s x hx
  have hzero (q : CuspCosets F Γ σ) (hq : q ∉ T) :
      seedTerm F Γ σ τ s (ptX F x) q = 0 := by
    have hqi := hqnot i hi q hq
    have hheight := hbelow i x hx q hqi
    simp [seedTerm, hτ.2.2.1 _ hheight]
  unfold eisSeed
  exact tsum_eq_sum (s := T) hzero


def seedAux_seedRadialDefect (r : ℝ) (τ : ℝ → ℝ) (s : ℂ) (h : ℝ) : ℂ :=
  -(r : ℂ) *
    (((h : ℂ) ^ 2 * deriv (deriv (fun t : ℝ => (τ t : ℂ))) h +
      (1 + 4 * s) * (h : ℂ) * deriv (fun t : ℝ => (τ t : ℂ)) h) *
      (h : ℂ) ^ (1 + 2 * s))

theorem seedAux_seedRadialDefect_compact_bcf_entire
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F))
    (τ : ℝ → ℝ) (hτ : ContDiff ℝ ∞ τ)
    (K : Set (Coord F)) (hK : IsCompact K) (hKpos : K ⊆ posSet F)
    (q : CuspCosets F Γ σ) :
    ∃ Φ : ℂ → (K →ᵇ ℂ), AnalyticOnNhd ℂ Φ Set.univ ∧
      ∀ s p, Φ s p = seedAux_seedRadialDefect (placeCount F) τ s
        (normHeight F (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ptX F p.1))) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let b : SL(2,F) := σ⁻¹ * toSLF F ((q.out : Γ) : SL(2,𝓞 F))
  let H : Coord F → ℝ := fun p =>
    normHeight F (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ptX F p))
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
    exact seedAux_seedNormHeight_pos
      (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ptX F p))
  have hHcont : Continuous (fun p : K => H p.1) :=
    hH.continuousOn.comp_continuous continuous_subtype_val
      (fun p => hKpos p.2)
  let τC : ℝ → ℂ := fun t => (τ t : ℂ)
  have hτC : ContDiff ℝ ∞ τC := Complex.ofRealCLM.contDiff.comp hτ
  have hτ₁ : ContDiff ℝ ∞ (deriv τC) := hτC.deriv'
  have hτ₂ : ContDiff ℝ ∞ (deriv (deriv τC)) := hτ₁.deriv'
  let hCoord : C(K,ℂ) := ⟨fun p => (H p.1 : ℂ),
    Complex.ofRealCLM.continuous.comp hHcont⟩
  let logCoord : C(K,ℂ) := ⟨fun p => (Real.log (H p.1) : ℂ), by
    have hlog : Continuous (fun p : K => Real.log (H p.1)) :=
      hHcont.log (fun p => (hHpos p.1 (hKpos p.2)).ne')
    exact Complex.ofRealCLM.continuous.comp hlog⟩
  let d₁Coord : C(K,ℂ) := ⟨fun p => deriv τC (H p.1),
    hτ₁.continuous.comp hHcont⟩
  let d₂Coord : C(K,ℂ) := ⟨fun p => deriv (deriv τC) (H p.1),
    hτ₂.continuous.comp hHcont⟩
  let hB : K →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact hCoord
  let logB : K →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact logCoord
  let d₁B : K →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact d₁Coord
  let d₂B : K →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact d₂Coord
  let B₀ : K →ᵇ ℂ := hB ^ 2 * d₂B + hB * d₁B
  let B₁ : K →ᵇ ℂ := (4 : ℂ) • hB * d₁B
  let Φ : ℂ → (K →ᵇ ℂ) := fun s =>
    (-(placeCount F : ℂ)) •
      ((B₀ + s • B₁) * NormedSpace.exp ((1 + 2 * s) • logB))
  have hBval (p : K) : hB p = (H p.1 : ℂ) := by
    rfl
  have hd₁val (p : K) : d₁B p = deriv τC (H p.1) := by
    rfl
  have hd₂val (p : K) : d₂B p = deriv (deriv τC) (H p.1) := by
    rfl
  have hB₀val (p : K) : B₀ p =
      (H p.1 : ℂ) ^ 2 * deriv (deriv τC) (H p.1) +
        (H p.1 : ℂ) * deriv τC (H p.1) := by
    simp [B₀, hBval, hd₁val, hd₂val]
  have hB₁val (p : K) : B₁ p =
      4 * (H p.1 : ℂ) * deriv τC (H p.1) := by
    simp [B₁, hBval, hd₁val]
    ring
  have hSum : AnalyticOnNhd ℂ (fun s : ℂ => B₀ + s • B₁) Set.univ := by
    intro s hs
    fun_prop
  have hArg : AnalyticOnNhd ℂ (fun s : ℂ => (1 + 2 * s) • logB) Set.univ := by
    intro s hs
    fun_prop
  have hExp : AnalyticOnNhd ℂ
      (fun s : ℂ => NormedSpace.exp ((1 + 2 * s) • logB)) Set.univ := by
    intro s hs
    exact (NormedSpace.exp_analytic _).comp (hArg s hs)
  have hPhi : AnalyticOnNhd ℂ Φ Set.univ := by
    intro s hs
    have hconst : AnalyticAt ℂ (fun _ : ℂ => (-(placeCount F : ℂ))) s := by
      fun_prop
    change AnalyticAt ℂ
      (fun z : ℂ => (-(placeCount F : ℂ)) •
        ((B₀ + z • B₁) * NormedSpace.exp ((1 + 2 * z) • logB))) s
    exact hconst.smul ((hSum s hs).mul (hExp s hs))
  refine ⟨Φ, hPhi, ?_⟩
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
    rw [hmap, ← Complex.exp_eq_exp_ℂ]
    congr 1
  have hpow : (H p.1 : ℂ) ^ (1 + 2 * s) =
      Complex.exp ((1 + 2 * s) * (Real.log (H p.1) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr
      (hHpos p.1 (hKpos p.2)).ne')]
    rw [← Complex.ofReal_log (le_of_lt (hHpos p.1 (hKpos p.2))), mul_comm]
  have hheight : H p.1 = normHeight F
      (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ptX F p.1)) := rfl
  dsimp [Φ]
  change -(placeCount F : ℂ) *
      ((B₀ p + s * B₁ p) * (NormedSpace.exp ((1 + 2 * s) • logB)) p) = _
  rw [hexp, ← hheight]
  dsimp [seedAux_seedRadialDefect]
  rw [hB₀val, hB₁val]
  rw [hpow]
  ring



end ArtinPrimitiveRoots.Proofs.spec_seed_p

import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part023

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

open ArtinPrimitiveRoots.A1.Spec
open Submodule
theorem seedAux_eisSeed_compact_local_sum
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F))
    (A : ℝ) (hA : 0 < A) (τ : ℝ → ℝ) (hτ : IsCuspCutoff A τ)
    (K : Set (Coord F)) (hK : IsCompact K) (hKpos : K ⊆ posSet F) :
    ∃ T : Finset (CuspCosets F Γ σ),
      ∀ s p, p ∈ K → eisSeed F Γ σ τ s (ptX F p) =
        ∑ q ∈ T, seedTerm F Γ σ τ s (ptX F p) q := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rcases G1_h3_basics (F := F) with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hchart⟩
  obtain ⟨e, he, _⟩ := hchart
  let posCoord : K → seedAux_PosCoord (F := F) := fun p => ⟨p.1, hKpos p.2⟩
  have hposCoord : Continuous posCoord :=
    Continuous.subtype_mk continuous_subtype_val (fun p => hKpos p.2)
  have hpt : Continuous (fun p : K => ptX F p.1) := by
    exact e.continuous.comp hposCoord |>.congr fun p => by
      simpa [posCoord] using he (posCoord p)
  let Kx : Set (X F) := Set.range (fun p : K => ptX F p.1)
  have hKx : IsCompact Kx := by
    change IsCompact (Set.range (fun p : K => ptX F p.1))
    exact isCompact_range hpt
  let Q : Set (CuspCosets F Γ σ) :=
    {q | ∃ z ∈ Kx, A ≤ normHeight F
      (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • z))}
  have hQ : Q.Finite :=
    (R10_cusp_separation (F := F) Γ).2.2 σ Kx hKx A hA
  let T : Finset (CuspCosets F Γ σ) := hQ.toFinset
  have hzero (s : ℂ) (p : Coord F) (hp : p ∈ K)
      (q : CuspCosets F Γ σ) (hq : q ∉ T) :
      seedTerm F Γ σ τ s (ptX F p) q = 0 := by
    have hqQ : q ∉ Q := by simpa [T] using hq
    have hptmem : ptX F p ∈ Kx := ⟨⟨p, hp⟩, rfl⟩
    have hnot : ¬ A ≤ normHeight F
        (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ptX F p)) := by
      intro hhigh
      exact hqQ ⟨ptX F p, hptmem, hhigh⟩
    have hlt : normHeight F
        (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ptX F p)) < A := lt_of_not_ge hnot
    simp [seedTerm, hτ.2.2.1 _ hlt.le]
  refine ⟨T, ?_⟩
  intro s p hp
  unfold eisSeed
  exact tsum_eq_sum (s := T) (fun q hq => hzero s p hp q hq)

theorem seedAux_eisSeed_compact_bcf_entire
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F))
    (A : ℝ) (hA : 0 < A) (τ : ℝ → ℝ) (hτ : IsCuspCutoff A τ)
    (K : Set (Coord F)) (hK : IsCompact K) (hKpos : K ⊆ posSet F) :
    ∃ Φ : ℂ → (K →ᵇ ℂ), AnalyticOnNhd ℂ Φ Set.univ ∧
      ∀ s p, Φ s p = eisSeed F Γ σ τ s (ptX F p.1) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨T, hlocal⟩ := seedAux_eisSeed_compact_local_sum Γ σ A hA τ hτ K hK hKpos
  let f : CuspCosets F Γ σ → ℂ → (K →ᵇ ℂ) := fun q =>
    Classical.choose (seedAux_seedTerm_compact_bcf_entire Γ σ A τ hτ K hK hKpos q)
  have hfa (q : CuspCosets F Γ σ) (hq : q ∈ T) :
      AnalyticOnNhd ℂ (f q) Set.univ := by
    exact (Classical.choose_spec
      (seedAux_seedTerm_compact_bcf_entire Γ σ A τ hτ K hK hKpos q)).1
  have hfval (q : CuspCosets F Γ σ) (s : ℂ) (p : K) :
      f q s p = seedTerm F Γ σ τ s (ptX F p.1) q :=
    (Classical.choose_spec
      (seedAux_seedTerm_compact_bcf_entire Γ σ A τ hτ K hK hKpos q)).2 s p
  let Φ : ℂ → (K →ᵇ ℂ) := ∑ q ∈ T, f q
  have hΦ : AnalyticOnNhd ℂ Φ Set.univ := by
    exact Finset.analyticOnNhd_sum T (fun q hq => hfa q hq)
  refine ⟨Φ, hΦ, ?_⟩
  intro s p
  calc
    Φ s p = ∑ q ∈ T, seedTerm F Γ σ τ s (ptX F p.1) q := by
      simp only [Φ, Finset.sum_apply, BoundedContinuousFunction.sum_apply]
      apply Finset.sum_congr rfl
      intro q hq
      exact hfval q s p
    _ = eisSeed F Γ σ τ s (ptX F p.1) := (hlocal s p.1 p.2).symm

set_option maxHeartbeats 1000000 in
theorem seedAux_eisSeed_compact_deriv_bcf_entire
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F))
    (A : ℝ) (hA : 0 < A) (τ : ℝ → ℝ) (hτ : IsCuspCutoff A τ)
    (K : Set (Coord F)) (hK : IsCompact K) (hKpos : K ⊆ posSet F)
    (n : ℕ) (v : Fin n → Coord F) :
    ∃ Φ : ℂ → (K →ᵇ ℂ), AnalyticOnNhd ℂ Φ Set.univ ∧
      ∀ s p, Φ s p = iteratedFDeriv ℝ n
        (fun q => eisSeed F Γ σ τ s (ptX F q)) p.1 v := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨T, hlocal⟩ := seedAux_eisSeed_compact_local_sum_open Γ σ A hA τ hτ K hK hKpos
  let f : CuspCosets F Γ σ → ℂ → (K →ᵇ ℂ) := fun q =>
    Classical.choose
      (seedAux_seedTerm_compact_deriv_bcf_entire Γ σ A τ hτ K hK hKpos q n v)
  have hfa (q : CuspCosets F Γ σ) (hq : q ∈ T) :
      AnalyticOnNhd ℂ (f q) Set.univ := by
    exact (Classical.choose_spec
      (seedAux_seedTerm_compact_deriv_bcf_entire Γ σ A τ hτ K hK hKpos q n v)).1
  have hfval (q : CuspCosets F Γ σ) (s : ℂ) (p : K) :
      f q s p = iteratedFDeriv ℝ n
        (fun x => seedTerm F Γ σ τ s (ptX F x) q) p.1 v :=
    (Classical.choose_spec
      (seedAux_seedTerm_compact_deriv_bcf_entire Γ σ A τ hτ K hK hKpos q n v)).2 s p
  let Φ : ℂ → (K →ᵇ ℂ) := ∑ q ∈ T, f q
  have hΦ : AnalyticOnNhd ℂ Φ Set.univ :=
    Finset.analyticOnNhd_sum T (fun q hq => hfa q hq)
  refine ⟨Φ, hΦ, ?_⟩
  intro s p
  obtain ⟨U, hUopen, hpU, hUpos, hlocalSeed⟩ := hlocal p.1 p.2
  have hlocalEq :
      (fun x => eisSeed F Γ σ τ s (ptX F x)) =ᶠ[𝓝 p.1]
        (fun x => ∑ q ∈ T, seedTerm F Γ σ τ s (ptX F x) q) := by
    filter_upwards [hUopen.mem_nhds hpU] with x hx
    exact hlocalSeed s x hx
  have hderivEq := hlocalEq.iteratedFDeriv ℝ n
  have hderivAt := congrArg (fun D => D v) hderivEq.eq_of_nhds
  have htermAt (q : CuspCosets F Γ σ) (hq : q ∈ T) :
      ContDiffAt ℝ ∞ (fun x => seedTerm F Γ σ τ s (ptX F x) q) p.1 := by
    have hsmooth : IsSmoothX F (fun z => seedTerm F Γ σ τ s z q) := by
      simpa only [one_smul] using seedAux_seedTerm_smooth_action Γ σ 1 τ hτ.1 s q
    change ContDiffOn ℝ ∞ (fun x => seedTerm F Γ σ τ s (ptX F x) q) (posSet F) at hsmooth
    exact (hsmooth p.1 (hKpos p.2)).contDiffAt
      (ArtinPrimitiveRoots.Proofs.spec_seed_p.seedAux_posSet_isOpen.mem_nhds (hKpos p.2))
  have hsumDeriv :
      iteratedFDeriv ℝ n (fun x => ∑ q ∈ T, seedTerm F Γ σ τ s (ptX F x) q) p.1 =
        ∑ q ∈ T, iteratedFDeriv ℝ n
          (fun x => seedTerm F Γ σ τ s (ptX F x) q) p.1 :=
    iteratedFDeriv_fun_sum_apply (fun q hq => (htermAt q hq).of_le (by simp))
  have hsumAt0 := congrArg (fun D => D v) hsumDeriv
  have hsumEval :
      (∑ q ∈ T, iteratedFDeriv ℝ n
        (fun x => seedTerm F Γ σ τ s (ptX F x) q) p.1) v =
        ∑ q ∈ T, (iteratedFDeriv ℝ n
          (fun x => seedTerm F Γ σ τ s (ptX F x) q) p.1) v := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert q T hq ih =>
        simp [Finset.sum_insert, hq, ih]
  have hsumAt :
      (iteratedFDeriv ℝ n
        (fun x => ∑ q ∈ T, seedTerm F Γ σ τ s (ptX F x) q) p.1) v =
        ∑ q ∈ T, (iteratedFDeriv ℝ n
          (fun x => seedTerm F Γ σ τ s (ptX F x) q) p.1) v :=
    hsumAt0.trans hsumEval
  calc
    Φ s p = ∑ q ∈ T, iteratedFDeriv ℝ n
        (fun x => seedTerm F Γ σ τ s (ptX F x) q) p.1 v := by
      simp only [Φ, Finset.sum_apply, BoundedContinuousFunction.sum_apply]
      apply Finset.sum_congr rfl
      intro q hq
      exact hfval q s p
    _ = iteratedFDeriv ℝ n
        (fun x => ∑ q ∈ T, seedTerm F Γ σ τ s (ptX F x) q) p.1 v := by
      exact hsumAt.symm
    _ = iteratedFDeriv ℝ n
        (fun x => eisSeed F Γ σ τ s (ptX F x)) p.1 v := hderivAt.symm

theorem e5AnalyticClauses
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F))
    (σ : SL(2,F)) (A₀ A : ℝ) (hA₀ : 1 ≤ A₀) (hA : A₀ ≤ A)
    (hsep : ∀ γ γ' : Γ, ∀ z : X F,
      A₀ ≤ normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) →
      A₀ ≤ normHeight F (σ⁻¹ • ((γ' : SL(2,𝓞 F)) • z)) →
      γ' * γ⁻¹ ∈ cuspStab F Γ σ)
    (τ : ℝ → ℝ) (hτ : IsCuspCutoff A τ) :
    (∃ G : ℂ → L2Space F D, AnalyticOnNhd ℂ G Set.univ ∧
      ∀ s, ∀ᵐ z ∂(volX F), z ∈ D → G s z = eisSeedDefect F Γ σ τ s z) ∧
    (∀ K : Set (Coord F), IsCompact K → K ⊆ posSet F →
      ∀ n : ℕ, ∀ v : Fin n → Coord F,
        ∃ Φ : ℂ → (K →ᵇ ℂ), AnalyticOnNhd ℂ Φ Set.univ ∧
          ∀ s p, Φ s p = iteratedFDeriv ℝ n
            (fun q => eisSeed F Γ σ τ s (ptX F q)) p v) := by
  refine ⟨?_, ?_⟩
  · exact seedAux_eisSeedDefect_l2_entire Γ D hD σ A₀ A hA₀ hA hsep τ hτ
  · intro K hK hKpos n v
    exact seedAux_eisSeed_compact_deriv_bcf_entire Γ σ A (lt_of_lt_of_le
      (by norm_num : (0 : ℝ) < 1) (le_trans hA₀ hA)) τ hτ K hK hKpos n v



end ArtinPrimitiveRoots.Proofs.spec_seed_p

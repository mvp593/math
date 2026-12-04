import ArtinPrimitiveRoots.Spec.EnergyPart22

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
theorem energyAux_t3_mul_hasCompactSupportX (φ g : X F → ℂ)
    (hφcompact : HasCompactSupportX F φ) :
    HasCompactSupportX F (fun z => φ z * g z) := by
  rcases hφcompact with ⟨K, hK, hφsupport⟩
  refine ⟨K, hK, ?_⟩
  intro z hz
  apply hφsupport
  intro hφzero
  apply hz
  simp [hφzero]

theorem energyAux_t3_compact_mul_integrable (ψ : X F → ℝ) (hψcont : Continuous ψ)
    (hψcompact : HasCompactSupportX F (fun z => (ψ z : ℂ)))
    (H : X F → ℂ) (hHcont : Continuous H) :
    Integrable (fun z => (ψ z : ℂ) * H z) (volX F) := by
  let q : X F → ℂ := fun z => (ψ z : ℂ) * H z
  have hqcont : Continuous q := by
    dsimp [q]
    exact Complex.ofRealCLM.continuous.comp hψcont |>.mul hHcont
  have hqcompact : HasCompactSupport q := by
    rcases hψcompact with ⟨K, hK, hψsupport⟩
    have hKclosed := energyAux_t2_compact_isClosed hK
    have hsupport : Function.support q ⊆ K := by
      intro z hz
      apply hψsupport
      have hψne : (ψ z : ℂ) ≠ 0 := by
        intro hzero
        apply hz
        simp [q, hzero]
      exact hψne
    change IsCompact (tsupport q)
    exact hK.of_isClosed_subset (isClosed_tsupport _) <|
      closure_minimal hsupport hKclosed
  simpa [q] using energyAux_t3_continuous_compact_integrable q hqcont hqcompact

theorem energyAux_t3_partition_gradient_correction_zero
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F))
    (K : Set (X F)) (hK : IsCompact K)
    (ψ : X F → ℝ) (hψ : IsSmoothRealX F ψ)
    (hψcompact : HasCompactSupportX F (fun z => (ψ z : ℂ)))
    (U : Set (X F)) (hU : IsOpen U)
    (hUsat : orbitSaturation F Γ K ⊆ U)
    (hpartition : ∀ z ∈ U,
      ∑' γ : Γ, ψ ((γ : SL(2,𝓞 F)) • z) = 1)
    (a u : X F → ℂ) (haCont : Continuous a)
    (haInv : IsGammaInvariant F Γ a)
    (hOffSupport : ∀ z, z ∉ orbitSaturation F Γ K →
      a z = 0 ∨ ∀ x, x ∉ orbitSaturation F Γ K → u x = 0)
    (hu : IsGammaInvariant F Γ u) (huSmooth : IsSmoothX F u)
    (w : InfinitePlace F) :
    (∫ z, a z * placeGradInner F w u (fun x => (ψ x : ℂ)) z ∂(volX F) = 0) ∧
      Integrable (fun z => a z * placeGradInner F w u (fun x => (ψ x : ℂ)) z)
        (volX F) := by
  classical
  let ψC : X F → ℂ := fun z => (ψ z : ℂ)
  let Q : X F → ℂ := fun z => a z * placeGradInner F w u ψC z
  have hψCsmooth : IsSmoothX F ψC := energyAux_t3_ofReal_smooth ψ hψ
  have hinnerCont : Continuous (placeGradInner F w u ψC) :=
    energyAux_t3_placeGradInner_continuous w u ψC huSmooth hψCsmooth
  have hQcont : Continuous Q := by
    dsimp [Q]
    exact haCont.mul hinnerCont
  have hQcompact : HasCompactSupport Q := by
    rcases hψcompact with ⟨Kψ, hKψ, hψsupport⟩
    have hKψclosed := energyAux_t2_compact_isClosed hKψ
    have hQsupport : Function.support Q ⊆ Kψ := by
      intro z hz
      by_contra hzK
      have hgrad := energyAux_t3_placeGradient_zero_of_not_compact w ψ Kψ hKψ hψsupport hzK
      have hgrad' : placeGradient F w ψC z = 0 := by
        simpa [ψC] using hgrad
      have hinner : placeGradInner F w u ψC z = 0 := by
        simp [placeGradInner, hgrad']
      have hQzero : Q z = 0 := by simp [Q, hinner]
      have hQne : Q z ≠ 0 := by simpa [Function.mem_support] using hz
      exact hQne hQzero
    change IsCompact (tsupport Q)
    exact hKψ.of_isClosed_subset (isClosed_tsupport _) <|
      closure_minimal hQsupport hKψclosed
  have hQint := energyAux_t3_continuous_compact_integrable Q hQcont hQcompact
  have hG4pair (γ : Γ) (z : X F) :
      placeGradInner F w u (fun x => (ψ ((γ : SL(2,𝓞 F)) • x) : ℂ)) z =
        placeGradInner F w u ψC ((γ : SL(2,𝓞 F)) • z) := by
    let gAct : InfinitePlace F → SL(2,ℂ) := toInf F (toSLF F (γ : SL(2,𝓞 F)))
    have hact (x : X F) : actAtPlaces F gAct x =
        (γ : SL(2,𝓞 F)) • x := rfl
    have hucomp : (fun x => u (actAtPlaces F gAct x)) = u := by
      funext x
      rw [hact]
      exact hu γ γ.property x
    have hψcomp : (fun x => ψC (actAtPlaces F gAct x)) =
        (fun x => (ψ ((γ : SL(2,𝓞 F)) • x) : ℂ)) := by
      funext x
      rw [hact]
    have hG := (G4_energy gAct u ψC huSmooth hψCsmooth).1 w z
    calc
      placeGradInner F w u (fun x => (ψ ((γ : SL(2,𝓞 F)) • x) : ℂ)) z =
          placeGradInner F w (fun x => u (actAtPlaces F gAct x))
            (fun x => ψC (actAtPlaces F gAct x)) z := by
        rw [hucomp, hψcomp]
      _ = placeGradInner F w u ψC (actAtPlaces F gAct z) := hG
      _ = placeGradInner F w u ψC ((γ : SL(2,𝓞 F)) • z) := by rw [hact]
  have hPone (x : X F) (hx : x ∈ U) :
      (energyAux_t2_periodize Γ ψ x : ℂ) = 1 := by
    have hreal : energyAux_t2_periodize Γ ψ x = 1 := by
      simpa [energyAux_t2_periodize] using hpartition x hx
    exact_mod_cast hreal
  have hPgrad (z : X F) (hz : z ∈ U) :
      placeGradient F w (fun x => (energyAux_t2_periodize Γ ψ x : ℂ)) z = 0 := by
    have hcongr := energyAux_t3_placeGradient_congr_open w
      (fun x => (energyAux_t2_periodize Γ ψ x : ℂ)) (fun _ => (1 : ℂ)) U hU hz hPone
    have hgradOne : placeGradient F w (fun _ => (1 : ℂ)) z = 0 := by
      ext j
      simp [placeGradient, Function.comp_def]
    exact hcongr.trans hgradOne
  have hPinner (z : X F) (hz : z ∈ U) :
      placeGradInner F w u (fun x => (energyAux_t2_periodize Γ ψ x : ℂ)) z = 0 := by
    simp [placeGradInner, hPgrad z hz]
  have hsumInner (z : X F) :=
    energyAux_t3_periodize_gradInner Γ w u huSmooth ψ hψ hψcompact z
  have htermEq (γ : Γ) (z : X F) : Q ((γ : SL(2,𝓞 F)) • z) =
      a z * placeGradInner F w u
        (fun x => (ψ ((γ : SL(2,𝓞 F)) • x) : ℂ)) z := by
    dsimp [Q]
    rw [haInv γ γ.property z, ← hG4pair γ z]
  have hSatClosed := energyAux_t2_orbitSaturation_closed Γ K hK
  have hsumZero (z : X F) : ∑' γ : Γ, Q ((γ : SL(2,𝓞 F)) • z) = 0 := by
    by_cases hzSat : z ∈ orbitSaturation F Γ K
    · have hzU := hUsat hzSat
      calc
        _ = ∑' γ : Γ, a z * placeGradInner F w u
              (fun x => (ψ ((γ : SL(2,𝓞 F)) • x) : ℂ)) z :=
            tsum_congr (fun γ => htermEq γ z)
        _ = a z * ∑' γ : Γ, placeGradInner F w u
              (fun x => (ψ ((γ : SL(2,𝓞 F)) • x) : ℂ)) z := tsum_mul_left
        _ = a z * placeGradInner F w u
              (fun x => (energyAux_t2_periodize Γ ψ x : ℂ)) z := by rw [hsumInner z]
        _ = 0 := by rw [hPinner z hzU]; simp
    · rcases hOffSupport z hzSat with ha0 | huZero
      · have hterm (γ : Γ) : Q ((γ : SL(2,𝓞 F)) • z) = 0 := by
          rw [htermEq γ z, ha0]
          simp
        have hfun : (fun γ : Γ => Q ((γ : SL(2,𝓞 F)) • z)) = 0 := by
          funext γ
          exact hterm γ
        rw [hfun]
        change (∑' γ : Γ, (0 : ℂ)) = 0
        exact tsum_zero
      · have hgradU : placeGradient F w u z = 0 := by
          have hUzero : IsOpen (orbitSaturation F Γ K)ᶜ := hSatClosed.isOpen_compl
          have hcongr := energyAux_t3_placeGradient_congr_open w u (fun _ => (0 : ℂ))
            (orbitSaturation F Γ K)ᶜ hUzero hzSat (fun x hx => huZero x hx)
          have hzeroGrad : placeGradient F w (fun _ => (0 : ℂ)) z = 0 := by
            ext j
            simp [placeGradient, Function.comp_def]
          exact hcongr.trans hzeroGrad
        have hterm (γ : Γ) : Q ((γ : SL(2,𝓞 F)) • z) = 0 := by
          rw [htermEq γ z]
          simp [placeGradInner, hgradU]
        have hfun : (fun γ : Γ => Q ((γ : SL(2,𝓞 F)) • z)) = 0 := by
          funext γ
          exact hterm γ
        rw [hfun]
        change (∑' γ : Γ, (0 : ℂ)) = 0
        exact tsum_zero
  refine ⟨?_, hQint⟩
  change ∫ z, Q z ∂(volX F) = 0
  calc
    ∫ z, Q z ∂(volX F) =
        ∫ z in D, (∑' γ : Γ, Q ((γ : SL(2,𝓞 F)) • z)) ∂(volX F) :=
      (energyAux_t3_integral_unfold Γ D hD Q hQint).symm
    _ = ∫ z in D, (0 : ℂ) ∂(volX F) := by
      apply integral_congr_ae
      exact ae_of_all _ hsumZero
    _ = 0 := by simp


end ArtinPrimitiveRoots.A1.Spec

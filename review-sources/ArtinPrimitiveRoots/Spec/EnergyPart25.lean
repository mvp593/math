import ArtinPrimitiveRoots.Spec.EnergyPart24

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
/-- T3 `spec:green-q` — P-SPEC.md:230, 349–352. Green's identity on a finite-volume
fundamental domain with one test factor and one invariant smooth factor. -/
theorem T3_green_q (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F)) :
    (∀ f : X F → ℂ, f ∈ testSubmodule F Γ →
      ∀ g : X F → ℂ, IsGammaInvariant F Γ g → IsSmoothX F g →
      ∀ w : InfinitePlace F,
        ∫ z in D, star (f z) * partialLap F w g z ∂(volX F) =
          ∫ z in D, placeGradInner F w f g z ∂(volX F)) ∧
    (∀ f : X F → ℂ, f ∈ testSubmodule F Γ →
      ∀ g : X F → ℂ, IsGammaInvariant F Γ g → IsSmoothX F g →
      ∀ w : InfinitePlace F,
        ∫ z in D, star (partialLap F w f z) * g z ∂(volX F) =
          ∫ z in D, placeGradInner F w f g z ∂(volX F)) := by
  classical
  rcases T2_tests Γ D hD with ⟨hmem, ⟨toL2, gradL2, hmassRep, hgradRep, hpart⟩⟩
  have hBoth : ∀ f : X F → ℂ, f ∈ testSubmodule F Γ →
      ∀ g : X F → ℂ, IsGammaInvariant F Γ g → IsSmoothX F g →
      ∀ w : InfinitePlace F,
        (∫ z in D, star (f z) * partialLap F w g z ∂(volX F) =
          ∫ z in D, placeGradInner F w f g z ∂(volX F)) ∧
        (∫ z in D, star (partialLap F w f z) * g z ∂(volX F) =
          ∫ z in D, placeGradInner F w f g z ∂(volX F)) := by
    intro f hf g hgInv hgSmooth w
    rcases (hmem f).mp hf with ⟨hfInv, hfSmooth, hfSupportMod⟩
    rcases hfSupportMod with ⟨K, hK, hfSupport⟩
    rcases hpart K hK with
      ⟨ψ, hψsmooth, hψcompact, hψnonneg, hψlocal,
        ⟨U, hUopen, hUsat, hpartitionU⟩, hReconstruct⟩
    let ψC : X F → ℂ := fun z => (ψ z : ℂ)
    let fStar : X F → ℂ := fun z => star (f z)
    let gStar : X F → ℂ := fun z => star (g z)
    let H₁ : X F → ℂ := fun z => star (f z) * partialLap F w g z
    let H₂ : X F → ℂ := fun z => star (partialLap F w f z) * g z
    let J : X F → ℂ := placeGradInner F w f g
    have hψCsmooth : IsSmoothX F ψC := energyAux_t3_ofReal_smooth ψ hψsmooth
    have hψCcompact : HasCompactSupportX F ψC := by simpa [ψC] using hψcompact
    have hψcont : Continuous ψ := energyAux_t2_realSmooth_continuous ψ hψsmooth
    have hpartSat : ∀ z ∈ orbitSaturation F Γ K,
        ∑' γ : Γ, ψ ((γ : SL(2,𝓞 F)) • z) = 1 := by
      intro z hz
      exact hpartitionU z (hUsat hz)
    have hSatClosed : IsClosed (orbitSaturation F Γ K) :=
      energyAux_t2_orbitSaturation_closed Γ K hK
    have hLapFInv : IsGammaInvariant F Γ (partialLap F w f) := by
      intro γ hγ z
      exact energyAux_t3_partialLap_invariant Γ ψ hψsmooth hψcompact f hfInv hfSmooth
        ⟨γ, hγ⟩ w z
    have hLapGInv : IsGammaInvariant F Γ (partialLap F w g) := by
      intro γ hγ z
      exact energyAux_t3_partialLap_invariant Γ ψ hψsmooth hψcompact g hgInv hgSmooth
        ⟨γ, hγ⟩ w z
    have hLapFSupport : {z | partialLap F w f z ≠ 0} ⊆ orbitSaturation F Γ K := by
      intro z hz
      by_contra hzSat
      have hzero : ∀ x ∈ (orbitSaturation F Γ K)ᶜ, f x = 0 := by
        intro x hx
        by_contra hne
        exact hx (hfSupport hne)
      have hLapZero := energyAux_t3_partialLap_zero_of_open_zero w f
        (orbitSaturation F Γ K)ᶜ hSatClosed.isOpen_compl hzSat hzero
      exact hz hLapZero
    have hJSupport : {z | J z ≠ 0} ⊆ orbitSaturation F Γ K := by
      intro z hz
      by_contra hzSat
      have hzero : ∀ x ∈ (orbitSaturation F Γ K)ᶜ, f x = 0 := by
        intro x hx
        by_contra hne
        exact hx (hfSupport hne)
      have hgradZero := energyAux_t3_placeGradient_congr_open w f (fun _ => (0 : ℂ))
        (orbitSaturation F Γ K)ᶜ hSatClosed.isOpen_compl hzSat hzero
      have hzeroGrad : placeGradient F w (fun _ => (0 : ℂ)) z = 0 := by
        ext j
        simp [placeGradient, Function.comp_def]
      have hJzero : J z = 0 := by
        change placeGradInner F w f g z = 0
        simp [placeGradInner, hgradZero, hzeroGrad]
      exact hz hJzero
    have hH₁support : {z | H₁ z ≠ 0} ⊆ orbitSaturation F Γ K := by
      intro z hz
      by_contra hzSat
      have hfz : f z = 0 := by
        by_contra hne
        exact hzSat (hfSupport hne)
      exact hz (by simp [H₁, hfz])
    have hH₂support : {z | H₂ z ≠ 0} ⊆ orbitSaturation F Γ K := by
      intro z hz
      by_contra hzSat
      have hLapZero : partialLap F w f z = 0 := by
        by_contra hne
        exact hzSat (hLapFSupport hne)
      exact hz (by simp [H₂, hLapZero])
    have hfcont : Continuous f := energyAux_t2_smooth_continuous f hfSmooth
    have hgcont : Continuous g := energyAux_t2_smooth_continuous g hgSmooth
    have hLapFcont : Continuous (partialLap F w f) := energyAux_t3_partialLap_continuous w f hfSmooth
    have hLapGcont : Continuous (partialLap F w g) := energyAux_t3_partialLap_continuous w g hgSmooth
    have hH₁cont : Continuous H₁ := by
      dsimp [H₁]
      exact (continuous_star.comp hfcont).mul hLapGcont
    have hH₂cont : Continuous H₂ := by
      dsimp [H₂]
      exact (continuous_star.comp hLapFcont).mul hgcont
    have hJcont : Continuous J := by
      dsimp [J]
      exact energyAux_t3_placeGradInner_continuous w f g hfSmooth hgSmooth
    have hH₁inv : ∀ γ ∈ Γ, ∀ z, H₁ ((γ : SL(2,𝓞 F)) • z) = H₁ z := by
      intro γ hγ z
      simp [H₁, hfInv γ hγ z, hLapGInv γ hγ z]
    have hH₂inv : ∀ γ ∈ Γ, ∀ z, H₂ ((γ : SL(2,𝓞 F)) • z) = H₂ z := by
      intro γ hγ z
      simp [H₂, hLapFInv γ hγ z, hgInv γ hγ z]
    have hJinv : ∀ γ ∈ Γ, ∀ z, J ((γ : SL(2,𝓞 F)) • z) = J z := by
      intro γ hγ z
      let gAct : InfinitePlace F → SL(2,ℂ) := toInf F (toSLF F (γ : SL(2,𝓞 F)))
      have hact (x : X F) : actAtPlaces F gAct x =
          (γ : SL(2,𝓞 F)) • x := rfl
      have hfcomp : (fun x => f (actAtPlaces F gAct x)) = f := by
        funext x
        rw [hact]
        exact hfInv γ hγ x
      have hgcomp : (fun x => g (actAtPlaces F gAct x)) = g := by
        funext x
        rw [hact]
        exact hgInv γ hγ x
      have hG4 := (G4_energy gAct f g hfSmooth hgSmooth).1 w z
      calc
        J ((γ : SL(2,𝓞 F)) • z) = J (actAtPlaces F gAct z) := by rw [hact]
        _ = placeGradInner F w (fun x => f (actAtPlaces F gAct x))
              (fun x => g (actAtPlaces F gAct x)) z := hG4.symm
        _ = J z := by rw [hfcomp, hgcomp]
    have hWeight₁ := energyAux_t3_quotient_weight Γ D hD K ψ hψsmooth hψcompact
      hpartSat H₁ hH₁cont hH₁inv hH₁support
    have hWeight₂ := energyAux_t3_quotient_weight Γ D hD K ψ hψsmooth hψcompact
      hpartSat H₂ hH₂cont hH₂inv hH₂support
    have hWeightJ := energyAux_t3_quotient_weight Γ D hD K ψ hψsmooth hψcompact
      hpartSat J hJcont hJinv hJSupport
    have hPsiJint : Integrable (fun z => ψC z * J z) (volX F) :=
      energyAux_t3_compact_mul_integrable ψ hψcont hψcompact J hJcont
    let φ₁ : X F → ℂ := fun z => ψC z * fStar z
    let φ₂ : X F → ℂ := fun z => ψC z * g z
    have hfStarSmooth : IsSmoothX F fStar := energyAux_t3_star_smooth f hfSmooth
    have hgStarSmooth : IsSmoothX F gStar := energyAux_t3_star_smooth g hgSmooth
    have hφ₁smooth : IsSmoothX F φ₁ := energyAux_t3_mul_smooth ψC fStar hψCsmooth hfStarSmooth
    have hφ₂smooth : IsSmoothX F φ₂ := energyAux_t3_mul_smooth ψC g hψCsmooth hgSmooth
    have hφ₁compact : HasCompactSupportX F φ₁ := by
      simpa [φ₁, ψC] using energyAux_t3_mul_hasCompactSupportX ψC fStar hψCcompact
    have hφ₂compact : HasCompactSupportX F φ₂ := by
      simpa [φ₂] using energyAux_t3_mul_hasCompactSupportX ψC g hψCcompact
    have hBcorrG (z : X F) :
        placeGradBilinear F w g ψC z = placeGradInner F w gStar ψC z := by
      simpa [gStar] using energyAux_t3_placeGradBilinear_star_left w
        (fun x => star (g x)) ψC (energyAux_t3_star_smooth g hgSmooth) hψCsmooth z
    have hB₁point (z : X F) :
        placeGradBilinear F w g φ₁ z =
          ψC z * J z + fStar z * placeGradInner F w gStar ψC z := by
      rw [show φ₁ = fun x => ψC x * fStar x by rfl]
      rw [energyAux_t3_placeGradBilinear_mul_right w g ψC fStar hgSmooth hψCsmooth hfStarSmooth z]
      rw [energyAux_t3_placeGradBilinear_star_right w f g hfSmooth hgSmooth z, hBcorrG z]
    have hB₂point (z : X F) :
        placeGradBilinear F w fStar φ₂ z =
          ψC z * J z + g z * placeGradInner F w f ψC z := by
      rw [show φ₂ = fun x => ψC x * g x by rfl]
      rw [energyAux_t3_placeGradBilinear_mul_right w fStar ψC g hfStarSmooth hψCsmooth hgSmooth z]
      rw [energyAux_t3_placeGradBilinear_star_left w f g hfSmooth hgSmooth z,
        energyAux_t3_placeGradBilinear_star_left w f ψC hfSmooth hψCsmooth z]
    have hStarFcont : Continuous fStar := continuous_star.comp hfcont
    have hStarGcont : Continuous gStar := continuous_star.comp hgcont
    have hStarFInv : IsGammaInvariant F Γ fStar := by
      intro γ hγ z
      simp [fStar, hfInv γ hγ z]
    have hStarGInv : IsGammaInvariant F Γ gStar := by
      intro γ hγ z
      simp [gStar, hgInv γ hγ z]
    have hOffStarF : ∀ z, z ∉ orbitSaturation F Γ K →
        fStar z = 0 ∨ ∀ x, x ∉ orbitSaturation F Γ K → gStar x = 0 := by
      intro z hz
      left
      have hfz : f z = 0 := by
        by_contra hne
        exact hz (hfSupport hne)
      simp [fStar, hfz]
    have hOffG : ∀ z, z ∉ orbitSaturation F Γ K →
        g z = 0 ∨ ∀ x, x ∉ orbitSaturation F Γ K → f x = 0 := by
      intro z hz
      right
      intro x hx
      by_contra hne
      exact hx (hfSupport hne)
    have hCorr₁ := energyAux_t3_partition_gradient_correction_zero Γ D hD K hK ψ hψsmooth
      hψcompact U hUopen hUsat hpartitionU fStar gStar hStarFcont hStarFInv
      hOffStarF hStarGInv hgStarSmooth w
    have hCorr₂ := energyAux_t3_partition_gradient_correction_zero Γ D hD K hK ψ hψsmooth
      hψcompact U hUopen hUsat hpartitionU g f hgcont hgInv hOffG hfInv hfSmooth w
    have hA₁int : Integrable (fun z => ψC z * J z) (volX F) := hPsiJint
    have hB₁int : Integrable (fun z => fStar z * placeGradInner F w gStar ψC z)
        (volX F) := by simpa [fStar, gStar, ψC] using hCorr₁.2
    have hB₂int : Integrable (fun z => g z * placeGradInner F w f ψC z)
        (volX F) := by simpa [ψC] using hCorr₂.2
    have hGreen₁ := (G5_green_x g φ₁ hgSmooth hφ₁smooth hφ₁compact).1 w
    have hGreen₂ := (G5_green_x fStar φ₂ hfStarSmooth hφ₂smooth hφ₂compact).1 w
    have hLeft₁ :
        ∫ z, ψC z * H₁ z ∂(volX F) =
          ∫ z, partialLap F w g z * φ₁ z ∂(volX F) := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => by simp [H₁, φ₁, ψC, fStar]; ring
    have hRight₁ :
        ∫ z, placeGradBilinear F w g φ₁ z ∂(volX F) =
          ∫ z, ψC z * J z + fStar z * placeGradInner F w gStar ψC z ∂(volX F) := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => hB₁point z
    have hRight₂ :
        ∫ z, placeGradBilinear F w fStar φ₂ z ∂(volX F) =
          ∫ z, ψC z * J z + g z * placeGradInner F w f ψC z ∂(volX F) := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => hB₂point z
    have hExpand₁ :
        ∫ z, ψC z * J z + fStar z * placeGradInner F w gStar ψC z ∂(volX F) =
          ∫ z, ψC z * J z ∂(volX F) +
            ∫ z, fStar z * placeGradInner F w gStar ψC z ∂(volX F) :=
      integral_add hA₁int hB₁int
    have hExpand₂ :
        ∫ z, ψC z * J z + g z * placeGradInner F w f ψC z ∂(volX F) =
          ∫ z, ψC z * J z ∂(volX F) +
            ∫ z, g z * placeGradInner F w f ψC z ∂(volX F) :=
      integral_add hA₁int hB₂int
    have hWhole₁ :
        ∫ z, ψC z * H₁ z ∂(volX F) = ∫ z, ψC z * J z ∂(volX F) := by
      calc
        _ = ∫ z, partialLap F w g z * φ₁ z ∂(volX F) := hLeft₁
        _ = ∫ z, placeGradBilinear F w g φ₁ z ∂(volX F) := hGreen₁
        _ = ∫ z, ψC z * J z + fStar z * placeGradInner F w gStar ψC z ∂(volX F) := hRight₁
        _ = ∫ z, ψC z * J z ∂(volX F) +
              ∫ z, fStar z * placeGradInner F w gStar ψC z ∂(volX F) := hExpand₁
        _ = ∫ z, ψC z * J z ∂(volX F) := by rw [hCorr₁.1]; simp
    have hWhole₂ :
        ∫ z, ψC z * H₂ z ∂(volX F) = ∫ z, ψC z * J z ∂(volX F) := by
      calc
        _ = ∫ z, partialLap F w fStar z * φ₂ z ∂(volX F) := by
          apply integral_congr_ae
          exact ae_of_all _ fun z => by
            change ψC z * (star (partialLap F w f z) * g z) =
              partialLap F w (fun x => star (f x)) z * (ψC z * g z)
            rw [energyAux_t3_partialLap_star w f hfSmooth z]
            ring
        _ = ∫ z, placeGradBilinear F w fStar φ₂ z ∂(volX F) := hGreen₂
        _ = ∫ z, ψC z * J z + g z * placeGradInner F w f ψC z ∂(volX F) := hRight₂
        _ = ∫ z, ψC z * J z ∂(volX F) +
              ∫ z, g z * placeGradInner F w f ψC z ∂(volX F) := hExpand₂
        _ = ∫ z, ψC z * J z ∂(volX F) := by rw [hCorr₂.1]; simp
    refine ⟨?_, ?_⟩
    · calc
        ∫ z in D, H₁ z ∂(volX F) = ∫ z, ψC z * H₁ z ∂(volX F) := hWeight₁
        _ = ∫ z, ψC z * J z ∂(volX F) := hWhole₁
        _ = ∫ z in D, J z ∂(volX F) := hWeightJ.symm
    · calc
        ∫ z in D, H₂ z ∂(volX F) = ∫ z, ψC z * H₂ z ∂(volX F) := hWeight₂
        _ = ∫ z, ψC z * J z ∂(volX F) := hWhole₂
        _ = ∫ z in D, J z ∂(volX F) := hWeightJ.symm
  constructor
  · intro f hf g hgInv hgSmooth w
    exact (hBoth f hf g hgInv hgSmooth w).1
  · intro f hf g hgInv hgSmooth w
    exact (hBoth f hf g hgInv hgSmooth w).2


end ArtinPrimitiveRoots.A1.Spec

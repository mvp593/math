import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part006

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem seedAux_partialLap_normHeight_realProfile (ψ : ℝ → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (p : ArtinPrimitiveRoots.A1.Spec.Coord F)
    (hp : p ∈ ArtinPrimitiveRoots.A1.Spec.posSet F) (w : InfinitePlace F) :
    ArtinPrimitiveRoots.A1.Spec.partialLap F w
      (fun z => (ψ (ArtinPrimitiveRoots.A1.Spec.normHeight F z) : ℂ))
      (ArtinPrimitiveRoots.A1.Spec.ptX F p) =
      (((seedAux_coordHeightProduct (F := F) Finset.univ p * deriv ψ
            (seedAux_coordHeightProduct (F := F) Finset.univ p) -
          (seedAux_coordHeightProduct (F := F) Finset.univ p) ^ 2 *
            deriv (deriv ψ) (seedAux_coordHeightProduct (F := F) Finset.univ p) : ℝ) : ℂ)) := by
  classical
  let H : ArtinPrimitiveRoots.A1.Spec.Coord F → ℝ :=
    seedAux_coordHeightProduct (F := F) Finset.univ
  let u : ArtinPrimitiveRoots.A1.Spec.Coord F → ℝ := ψ ∘ H
  have hH : H = seedAux_coordHeightProduct (F := F) Finset.univ := by rfl
  have hHs : ContDiff ℝ ∞ H := by
    rw [hH]
    exact seedAux_coordHeightProduct_smooth Finset.univ
  have hu : ContDiff ℝ ∞ u := hψ.comp hHs
  have hchart : (fun q : ArtinPrimitiveRoots.A1.Spec.Coord F =>
      ((ψ (ArtinPrimitiveRoots.A1.Spec.normHeight F
        (ArtinPrimitiveRoots.A1.Spec.ptX F q)) : ℝ) : ℂ)) =ᶠ[𝓝 p]
      (fun q => (u q : ℂ)) := by
    filter_upwards [(seedAux_posSet_isOpen (F := F)).mem_nhds hp] with q hq
    rw [seedAux_coordNormHeight_ptX q hq]
    rfl
  have h1 := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hchart
  have h2 := (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hchart 2).self_of_nhds
  have hψder : ContDiff ℝ ∞ (deriv ψ) := hψ.deriv'
  have hψHas (t : ℝ) : HasDerivAt ψ (deriv ψ t) t :=
    (hψ.differentiable (by simp) t).hasDerivAt
  have hψderHas (t : ℝ) : HasDerivAt (deriv ψ) (deriv (deriv ψ) t) t :=
    (hψder.differentiable (by simp) t).hasDerivAt
  have hHgrad (j : Fin 3) :
      fderiv ℝ H p (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j) =
        if j = 2 then ∏ v ∈ Finset.univ.erase w, seedAux_coordY (F := F) v p else 0 := by
    rw [hH]
    rw [seedAux_coordHeightProduct_fderiv]
    by_cases hj : j = 2 <;> simp [hj]
  have hHhess (j : Fin 3) :
      seedAux_coordHessian (F := F) H p (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j)
        (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j) = 0 := by
    rw [hH]
    exact seedAux_coordHeightProduct_hessian Finset.univ w j p
  have hHderivErase :
      (p w).2 * (∏ v ∈ Finset.univ.erase w, seedAux_coordY (F := F) v p) = H p := by
    rw [hH]
    change (p w).2 * (∏ v ∈ Finset.univ.erase w, seedAux_coordY (F := F) v p) =
      ∏ v ∈ Finset.univ, seedAux_coordY (F := F) v p
    exact Finset.mul_prod_erase Finset.univ (fun v => seedAux_coordY (F := F) v p)
      (Finset.mem_univ w)
  have hUgrad (j : Fin 3) :
      fderiv ℝ u p (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j) =
        deriv ψ (H p) * fderiv ℝ H p (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j) := by
    exact seedAux_coordFDeriv_realCompAt p (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j)
      (hHs.differentiable (by simp) p) hψHas
  have hUhess (j : Fin 3) :
      seedAux_coordHessian (F := F) u p (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j)
        (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j) =
        deriv (deriv ψ) (H p) *
          fderiv ℝ H p (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j) *
            fderiv ℝ H p (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j) +
        deriv ψ (H p) * seedAux_coordHessian (F := F) H p
          (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j)
          (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j) := by
    simpa [u] using seedAux_coordHessian_scalar_comp hHs hψHas hψderHas p
      (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j)
      (ArtinPrimitiveRoots.A1.Spec.placeDirection F w j)
  have hreal : ArtinPrimitiveRoots.A1.Spec.partialLap F w
      (fun z => (u (ArtinPrimitiveRoots.A1.Spec.coordsX F z) : ℂ))
      (ArtinPrimitiveRoots.A1.Spec.ptX F p) =
      ((H p * deriv ψ (H p) - H p ^ 2 * deriv (deriv ψ) (H p) : ℝ) : ℂ) := by
    rw [seedAux_partialLap_realChart u hu p hp w]
    rw [hUgrad 2]
    rw [hUhess 0, hUhess 1, hUhess 2]
    simp_rw [hHhess, hHgrad]
    push_cast
    have hprodC :
        (↑(p w).2 : ℂ) *
          (∏ i ∈ Finset.univ.erase w, (seedAux_coordY (F := F) i p : ℂ)) = (H p : ℂ) := by
      exact_mod_cast hHderivErase
    have hfirst :
        (↑(p w).2 : ℂ) *
            (((deriv ψ (H p) : ℝ) : ℂ) *
              ∏ i ∈ Finset.univ.erase w, (seedAux_coordY (F := F) i p : ℂ)) =
          (H p : ℂ) * ((deriv ψ (H p) : ℝ) : ℂ) := by
      calc
        _ = ((deriv ψ (H p) : ℝ) : ℂ) *
            ((↑(p w).2 : ℂ) *
              ∏ i ∈ Finset.univ.erase w, (seedAux_coordY (F := F) i p : ℂ)) := by ring
        _ = _ := by rw [hprodC]; ring
    have hsecond :
        (↑(p w).2 : ℂ) ^ 2 *
            (((deriv (deriv ψ) (H p) : ℝ) : ℂ) *
              (∏ i ∈ Finset.univ.erase w, (seedAux_coordY (F := F) i p : ℂ)) ^ 2) =
          (H p : ℂ) ^ 2 * ((deriv (deriv ψ) (H p) : ℝ) : ℂ) := by
      calc
        _ = ((deriv (deriv ψ) (H p) : ℝ) : ℂ) *
            ((↑(p w).2 : ℂ) *
              ∏ i ∈ Finset.univ.erase w, (seedAux_coordY (F := F) i p : ℂ)) ^ 2 := by ring
        _ = _ := by rw [hprodC]; ring
    ring_nf
    linear_combination hfirst - hsecond
  have hfun : (fun z => (ψ (ArtinPrimitiveRoots.A1.Spec.normHeight F z) : ℂ)) =
      (fun z => (u (ArtinPrimitiveRoots.A1.Spec.coordsX F z) : ℂ)) := by
    funext z
    simp [u, H, seedAux_coordHeightProduct, seedAux_coordY,
      ArtinPrimitiveRoots.A1.Spec.normHeight, ArtinPrimitiveRoots.A1.Spec.coordsX]
  rw [hfun]
  simpa [H, u] using hreal

def seedAux_coordinateLap (u : ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ)
    (p : ArtinPrimitiveRoots.A1.Spec.Coord F) (w : InfinitePlace F) : ℂ :=
  (p w).2 • fderiv ℝ u p (ArtinPrimitiveRoots.A1.Spec.placeDirection F w 2) -
    (p w).2 ^ 2 •
      (iteratedFDeriv ℝ 2 u p ![ArtinPrimitiveRoots.A1.Spec.placeDirection F w 0,
        ArtinPrimitiveRoots.A1.Spec.placeDirection F w 0] +
       iteratedFDeriv ℝ 2 u p ![ArtinPrimitiveRoots.A1.Spec.placeDirection F w 1,
        ArtinPrimitiveRoots.A1.Spec.placeDirection F w 1] +
       iteratedFDeriv ℝ 2 u p ![ArtinPrimitiveRoots.A1.Spec.placeDirection F w 2,
        ArtinPrimitiveRoots.A1.Spec.placeDirection F w 2])

theorem seedAux_partialLap_from_chart
    (f : ArtinPrimitiveRoots.A1.Spec.X F → ℂ)
    (u : ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ)
    (p : ArtinPrimitiveRoots.A1.Spec.Coord F) (hp : p ∈ ArtinPrimitiveRoots.A1.Spec.posSet F)
    (w : InfinitePlace F)
    (hEq : (fun q => f (ArtinPrimitiveRoots.A1.Spec.ptX F q)) =ᶠ[𝓝 p] u) :
    ArtinPrimitiveRoots.A1.Spec.partialLap F w f (ArtinPrimitiveRoots.A1.Spec.ptX F p) =
      seedAux_coordinateLap u p w := by
  have hcoords : ArtinPrimitiveRoots.A1.Spec.coordsX F
      (ArtinPrimitiveRoots.A1.Spec.ptX F p) = p := by
    rcases ArtinPrimitiveRoots.A1.Spec.G1_h3_basics (F := F) with
      ⟨_, _, _, _, _, _, hcoords, _, _, _, _, _⟩
    exact hcoords p hp
  have h1 := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hEq
  have h2 := (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEq 2).self_of_nhds
  unfold ArtinPrimitiveRoots.A1.Spec.partialLap seedAux_coordinateLap
  simp only [Function.comp_def]
  rw [hcoords, h1, h2]
  simp only [ArtinPrimitiveRoots.A1.Spec.placeDirection]
  simp only [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_pow]
  rfl

theorem seedAux_coordinateLap_add
    (u v : ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (p : ArtinPrimitiveRoots.A1.Spec.Coord F) (w : InfinitePlace F) :
    seedAux_coordinateLap (u + v) p w = seedAux_coordinateLap u p w + seedAux_coordinateLap v p w := by
  have hu1 := hu.contDiffAt (x := p)
  have hv1 := hv.contDiffAt (x := p)
  have hfd := fderiv_add
    ((hu1.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).differentiableAt (by norm_num))
    ((hv1.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).differentiableAt (by norm_num))
  have h2 := iteratedFDeriv_add_apply
    (hu1.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞))
    (hv1.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞))
  unfold seedAux_coordinateLap
  rw [hfd, h2]
  simp only [ContinuousLinearMap.add_apply, smul_add]
  module

theorem seedAux_coordinateLap_clm (L : ℂ →L[ℝ] ℂ)
    (u : ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ)
    (hu : ContDiff ℝ ∞ u) (p : ArtinPrimitiveRoots.A1.Spec.Coord F)
    (w : InfinitePlace F) :
    seedAux_coordinateLap (L ∘ u) p w = L (seedAux_coordinateLap u p w) := by
  have huAt := hu.contDiffAt (x := p)
  have hdiff := (huAt.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).differentiableAt (by norm_num)
  have hfd : fderiv ℝ (L ∘ u) p = L.comp (fderiv ℝ u p) := by
    have h := (L.hasFDerivAt.comp p hdiff.hasFDerivAt).fderiv
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using h
  have h2 : iteratedFDeriv ℝ 2 (L ∘ u) p =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 u p) :=
    L.iteratedFDeriv_comp_left huAt (by norm_num : 2 ≤ (∞ : ℕ∞ω))
  unfold seedAux_coordinateLap
  rw [hfd, h2]
  simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  calc
    _ = (p w).2 • L (fderiv ℝ u p (ArtinPrimitiveRoots.A1.Spec.placeDirection F w 2)) -
        (p w).2 ^ 2 • L (
          iteratedFDeriv ℝ 2 u p ![ArtinPrimitiveRoots.A1.Spec.placeDirection F w 0,
            ArtinPrimitiveRoots.A1.Spec.placeDirection F w 0] +
          iteratedFDeriv ℝ 2 u p ![ArtinPrimitiveRoots.A1.Spec.placeDirection F w 1,
            ArtinPrimitiveRoots.A1.Spec.placeDirection F w 1] +
          iteratedFDeriv ℝ 2 u p ![ArtinPrimitiveRoots.A1.Spec.placeDirection F w 2,
            ArtinPrimitiveRoots.A1.Spec.placeDirection F w 2]) := by
      rw [← map_add, ← map_add]
    _ = L ((p w).2 • fderiv ℝ u p (ArtinPrimitiveRoots.A1.Spec.placeDirection F w 2) -
        (p w).2 ^ 2 • (
          iteratedFDeriv ℝ 2 u p ![ArtinPrimitiveRoots.A1.Spec.placeDirection F w 0,
            ArtinPrimitiveRoots.A1.Spec.placeDirection F w 0] +
          iteratedFDeriv ℝ 2 u p ![ArtinPrimitiveRoots.A1.Spec.placeDirection F w 1,
            ArtinPrimitiveRoots.A1.Spec.placeDirection F w 1] +
          iteratedFDeriv ℝ 2 u p ![ArtinPrimitiveRoots.A1.Spec.placeDirection F w 2,
            ArtinPrimitiveRoots.A1.Spec.placeDirection F w 2])) := by
      rw [map_sub, map_smul, map_smul]



end ArtinPrimitiveRoots.Proofs.spec_seed_p

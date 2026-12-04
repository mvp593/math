import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part015

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

open ArtinPrimitiveRoots.A1.Spec
open Submodule
theorem seedAux_seedTerm_lap_defect
    (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) (τ : ℝ → ℝ)
    (hτ : ContDiff ℝ ∞ τ) (s : ℂ)
    (q : CuspCosets F Γ σ) (z : X F) :
    let h := normHeight F (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • z))
    totalLap F (fun x => seedTerm F Γ σ τ s x q) z -
        spectralParameter F s * seedTerm F Γ σ τ s z q =
      -(placeCount F : ℂ) *
        ((((h : ℝ) : ℂ) ^ 2 * deriv (deriv (fun t : ℝ => (τ t : ℂ))) h +
          (1 + 4 * s) * ((h : ℝ) : ℂ) * deriv (fun t : ℝ => (τ t : ℂ)) h) *
          ((h : ℝ) : ℂ) ^ (1 + 2 * s)) := by
  let b : SL(2,F) := σ⁻¹ * toSLF F ((q.out : Γ) : SL(2,𝓞 F))
  let a : ℂ := 1 + 2 * s
  let h : ℝ := normHeight F (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • z))
  let N : ℝ := normHeight F (b • z)
  let δ : ℝ := N / 2
  let ψ : ℝ → ℂ := seedAux_seedProfile τ a δ
  have hh : h = N := by
    dsimp [h, N, b]
    rw [show σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • z) =
      (σ⁻¹ * toSLF F ((q.out : Γ) : SL(2,𝓞 F))) • z by
        rw [mul_smul]
        rfl]
  have hh' : normHeight F
      (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • z)) = N := by
    simpa [h] using hh
  have hN : 0 < N := by dsimp [N]; exact seedAux_seedNormHeight_pos _
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδN : δ < N := by dsimp [δ]; linarith
  have hvalue : seedTerm F Γ σ τ s z q = (τ N : ℂ) * (N : ℂ) ^ a := by
    dsimp [seedTerm, a]
    rw [← hh]
  have hpartial (w : InfinitePlace F) :
      partialLap F w (fun x => seedTerm F Γ σ τ s x q) z =
        ((N : ℝ) : ℂ) * deriv ψ N - ((N : ℝ) : ℂ) ^ 2 * deriv (deriv ψ) N := by
    simpa [N, ψ, b, a] using seedAux_seedTerm_partialLap_action Γ σ τ hτ s q z w
  have htotal : totalLap F (fun x => seedTerm F Γ σ τ s x q) z =
      (placeCount F : ℂ) *
        (((N : ℝ) : ℂ) * deriv ψ N - ((N : ℝ) : ℂ) ^ 2 * deriv (deriv ψ) N) := by
    unfold totalLap
    simp_rw [hpartial]
    simp [placeCount, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  obtain ⟨hψ', hψ''⟩ := seedAux_seedProfile_derivatives τ a δ hτ hδ N hδN
  have hpow1 : ((N : ℝ) : ℂ) * ((N : ℝ) : ℂ) ^ (a - 1) =
      ((N : ℝ) : ℂ) ^ a := by
    calc
      _ = ((N : ℝ) : ℂ) ^ (a - 1) * ((N : ℝ) : ℂ) := by ring
      _ = ((N : ℝ) : ℂ) ^ (a - 1) * ((N : ℝ) : ℂ) ^ (1 : ℂ) := by simp
      _ = ((N : ℝ) : ℂ) ^ ((a - 1) + 1) :=
        (Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hN.ne')).symm
      _ = ((N : ℝ) : ℂ) ^ a := by congr 1 <;> ring
  have hpow2 : ((N : ℝ) : ℂ) ^ 2 * ((N : ℝ) : ℂ) ^ (a - 2) =
      ((N : ℝ) : ℂ) ^ a := by
    calc
      _ = ((N : ℝ) : ℂ) ^ (2 : ℂ) * ((N : ℝ) : ℂ) ^ (a - 2) := by
        rw [← Complex.cpow_two]
      _ = ((N : ℝ) : ℂ) ^ ((2 : ℂ) + (a - 2)) :=
        (Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hN.ne')).symm
      _ = ((N : ℝ) : ℂ) ^ a := by congr 1 <;> ring
  have hcoef : a * (2 - a) = 1 - 4 * s ^ 2 := by dsimp [a]; ring
  have hcoef' : 2 * a - 1 = 1 + 4 * s := by dsimp [a]; ring
  have hcoefU : a - a * (a - 1) = 1 - 4 * s ^ 2 := by
    calc
      _ = a * (2 - a) := by ring
      _ = _ := hcoef
  have hcoefV : 1 - 2 * a + (1 + 4 * s) = 0 := by
    rw [← hcoef']
    ring
  let x : ℂ := (N : ℂ)
  let u : ℂ := (τ N : ℂ)
  let u₁ : ℂ := deriv (fun y : ℝ => (τ y : ℂ)) N
  let u₂ : ℂ := deriv (deriv (fun y : ℝ => (τ y : ℂ))) N
  have hmon1 : x * (u * (a * x ^ (a - 1))) = u * a * x ^ a := by
    calc
      _ = u * a * (x * x ^ (a - 1)) := by ring
      _ = u * a * x ^ a := by rw [hpow1]
  have hmon2 : x ^ 2 * (u * (a * (a - 1) * x ^ (a - 2))) =
      u * a * (a - 1) * x ^ a := by
    calc
      _ = u * a * (a - 1) * (x ^ 2 * x ^ (a - 2)) := by ring
      _ = u * a * (a - 1) * x ^ a := by rw [hpow2]
  have hmon3 : x ^ 2 * (2 * u₁ * (a * x ^ (a - 1))) =
      2 * u₁ * a * x * x ^ a := by
    calc
      _ = 2 * u₁ * a * (x * (x * x ^ (a - 1))) := by ring
      _ = 2 * u₁ * a * x * x ^ a := by
        rw [hpow1]
        all_goals ring
  dsimp [h]
  rw [hh']
  rw [htotal, hvalue, spectralParameter, hψ', hψ'']
  change (placeCount F : ℂ) *
      (x * (u₁ * x ^ a + u * (a * x ^ (a - 1))) -
        x ^ 2 * (u₂ * x ^ a + 2 * u₁ * (a * x ^ (a - 1)) +
          u * (a * (a - 1) * x ^ (a - 2)))) -
      (placeCount F : ℂ) * (1 - 4 * s ^ 2) * (u * x ^ a) =
    -(placeCount F : ℂ) *
      ((x ^ 2 * u₂ + (1 + 4 * s) * x * u₁) * x ^ a)
  simp only [mul_add]
  rw [hmon1, hmon2, hmon3]
  linear_combination (placeCount F : ℂ) * (u * x ^ a) * hcoefU +
    (placeCount F : ℂ) * (x * u₁ * x ^ a) * hcoefV

theorem seedAux_seedCutoffDeriv_zero_below (A : ℝ) (τ : ℝ → ℝ)
    (hτ : IsCuspCutoff A τ) (t : ℝ) (ht : t < A) :
    deriv (fun u : ℝ => (τ u : ℂ)) t = 0 := by
  have heq : (fun u : ℝ => (τ u : ℂ)) =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with u hu
    simp [hτ.2.2.1 u hu.le]
  rw [heq.deriv_eq]
  simp

theorem seedAux_seedCutoffDeriv2_zero_below (A : ℝ) (τ : ℝ → ℝ)
    (hτ : IsCuspCutoff A τ) (t : ℝ) (ht : t < A) :
    deriv (deriv (fun u : ℝ => (τ u : ℂ))) t = 0 := by
  have heq : (fun u : ℝ => (τ u : ℂ)) =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with u hu
    simp [hτ.2.2.1 u hu.le]
  have heq' := heq.deriv
  rw [heq'.deriv_eq]
  simp

theorem seedAux_seedCutoffDeriv_zero_above (A : ℝ) (τ : ℝ → ℝ)
    (hτ : IsCuspCutoff A τ) (t : ℝ) (ht : 2 * A < t) :
    deriv (fun u : ℝ => (τ u : ℂ)) t = 0 := by
  have heq : (fun u : ℝ => (τ u : ℂ)) =ᶠ[𝓝 t] fun _ => (1 : ℂ) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    simp [hτ.2.2.2 u hu.le]
  rw [heq.deriv_eq]
  simp

theorem seedAux_seedCutoffDeriv2_zero_above (A : ℝ) (τ : ℝ → ℝ)
    (hτ : IsCuspCutoff A τ) (t : ℝ) (ht : 2 * A < t) :
    deriv (deriv (fun u : ℝ => (τ u : ℂ))) t = 0 := by
  have heq : (fun u : ℝ => (τ u : ℂ)) =ᶠ[𝓝 t] fun _ => (1 : ℂ) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    simp [hτ.2.2.2 u hu.le]
  have heq' := heq.deriv
  rw [heq'.deriv_eq]
  simp

theorem seedAux_seedTermDefect_height_band
    (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) (A : ℝ) (τ : ℝ → ℝ)
    (hτ : IsCuspCutoff A τ) (s : ℂ)
    (q : CuspCosets F Γ σ) (z : X F)
    (hneq : totalLap F (fun x => seedTerm F Γ σ τ s x q) z -
        spectralParameter F s * seedTerm F Γ σ τ s z q ≠ 0) :
    A ≤ normHeight F (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • z)) ∧
      normHeight F (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • z)) ≤ 2 * A := by
  let t := normHeight F (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • z))
  by_cases htlo : t < A
  · have hz := seedAux_seedTerm_lap_defect Γ σ τ hτ.1 s q z
    have hd1 := seedAux_seedCutoffDeriv_zero_below A τ hτ t htlo
    have hd2 := seedAux_seedCutoffDeriv2_zero_below A τ hτ t htlo
    have hzero : totalLap F (fun x => seedTerm F Γ σ τ s x q) z -
        spectralParameter F s * seedTerm F Γ σ τ s z q = 0 := by
      rw [hz]
      simp [t, hd1, hd2]
    exact (hneq hzero).elim
  by_cases hthi : 2 * A < t
  · have hz := seedAux_seedTerm_lap_defect Γ σ τ hτ.1 s q z
    have hd1 := seedAux_seedCutoffDeriv_zero_above A τ hτ t hthi
    have hd2 := seedAux_seedCutoffDeriv2_zero_above A τ hτ t hthi
    have hzero : totalLap F (fun x => seedTerm F Γ σ τ s x q) z -
        spectralParameter F s * seedTerm F Γ σ τ s z q = 0 := by
      rw [hz]
      simp [t, hd1, hd2]
    exact (hneq hzero).elim
  constructor
  · exact le_of_not_gt htlo
  · exact le_of_not_gt hthi

theorem seedAux_coordinateLap_addAt
    (u v : Coord F → ℂ) (p : Coord F)
    (hu : ContDiffAt ℝ ∞ u p) (hv : ContDiffAt ℝ ∞ v p)
    (w : InfinitePlace F) :
    seedAux_coordinateLap (u + v) p w = seedAux_coordinateLap u p w + seedAux_coordinateLap v p w := by
  have hfd := fderiv_add
    ((hu.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).differentiableAt (by norm_num))
    ((hv.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).differentiableAt (by norm_num))
  have h2 := iteratedFDeriv_add_apply
    (hu.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞))
    (hv.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞))
  unfold seedAux_coordinateLap
  rw [hfd, h2]
  simp only [ContinuousLinearMap.add_apply, smul_add]
  module



end ArtinPrimitiveRoots.Proofs.spec_seed_p

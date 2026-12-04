import ArtinPrimitiveRoots.Theta.LocalIntComplex06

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

/-! ## P-LOCAL-INT at complex places -/

section ComplexInt

theorem localIntAux_jacquetKernelC_integral_translate (y : ℂˣ) (v : ℂ) (t : ℝ) :
    (∫ x : ℂ, localIntAux_jacquetKernelC y v t x) =
      psiC ((y : ℂ) * ((t : ℝ) • v)) *
        jacquetC (rtr (aC y) (sphC (1 / 6))) := by
  let u : ℂ := (t : ℝ) • v
  let f : PGL2 ℂ → ℂ := rtr (aC y) (sphC (1 / 6))
  have hf : IsSectionC (1 / 6) f := by
    intro x z g
    simpa [f, rtr, mul_assoc] using
      (sphC_isSection (1 / 6)).1 x z (g * aC y)
  have hmul : Continuous (fun g : PGL2 ℂ => g * aC y) := by fun_prop
  have hcont : Continuous f := by
    change Continuous (fun g : PGL2 ℂ => sphC (1 / 6) (g * aC y))
    exact (sphC_isSection (1 / 6)).2.comp hmul
  have hact : rtr (aC y * nC u) (sphC (1 / 6)) =
      rtr (nC ((y : ℂ) * u)) f := by
    funext g
    simp [f, rtr, localIntAux_aC_nC, mul_assoc]
  have hkernel : (∫ x : ℂ, localIntAux_jacquetKernelC y v t x) =
      jacquetC (rtr (aC y * nC u) (sphC (1 / 6))) := by
    simp [localIntAux_jacquetKernelC, jacquetC, rtr, u, mul_assoc]
  calc
    (∫ x : ℂ, localIntAux_jacquetKernelC y v t x) =
        jacquetC (rtr (aC y * nC u) (sphC (1 / 6))) := hkernel
    _ = jacquetC (rtr (nC ((y : ℂ) * u)) f) := by rw [hact]
    _ = psiC ((y : ℂ) * u) * jacquetC f :=
      jacquetC_equiv (1 / 6) (by norm_num) f hf hcont ((y : ℂ) * u)
    _ = _ := by rfl

theorem localIntAux_jacquetKernelC_line_deriv_integrable (y : ℂˣ) (v : ℂ)
    (hv : ‖v‖ = 1) :
    Integrable (localIntAux_jacquetKernelC_deriv y v 0) ∧
      (∫ x : ℂ, localIntAux_jacquetKernelC_deriv y v 0 x) =
        (-(4 * Real.pi * Complex.I) *
          Complex.ofReal (((y : ℂ) * v).re)) *
          jacquetC (rtr (aC y) (sphC (1 / 6))) := by
  classical
  let K : ℂ → ℂ := OAI.CubicEisenstein.hyperbolicKernel (11 / 6)
  let bound : ℂ → ℝ := fun x => localIntAux_jacquetKernelC_majorantConst y * ‖K x‖
  have hF_meas : ∀ᶠ t in nhds (0 : ℝ),
      AEStronglyMeasurable (localIntAux_jacquetKernelC y v t) volume := by
    filter_upwards [] with t
    exact (localIntAux_jacquetKernelC_continuous y v t).aestronglyMeasurable
  have hF_int : Integrable (localIntAux_jacquetKernelC y v 0) volume :=
    localIntAux_jacquetKernelC_integrable_zero y v
  have hF'_meas : AEStronglyMeasurable (localIntAux_jacquetKernelC_deriv y v 0) volume :=
    (localIntAux_jacquetKernelC_deriv_continuous y v 0).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖localIntAux_jacquetKernelC_deriv y v t x‖ ≤ bound x := by
    filter_upwards [] with x
    intro t ht
    simpa [bound, K] using localIntAux_jacquetKernelC_deriv_bound y v t x hv ht
  have hK_int : Integrable K := by
    dsimp [K]
    exact OAI.CubicEisenstein.hyperbolicKernel_integrable (11 / 6) (by norm_num)
  have hbound_int : Integrable bound := by
    dsimp [bound]
    have h := hK_int.norm.const_mul (localIntAux_jacquetKernelC_majorantConst y)
    simpa [mul_comm] using h
  have h_diff : ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (localIntAux_jacquetKernelC y v · x) (localIntAux_jacquetKernelC_deriv y v t x) t := by
    filter_upwards [] with x
    intro t ht
    exact localIntAux_jacquetKernelC_hasDerivAt y v t x
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t : ℝ => localIntAux_jacquetKernelC y v t)
    (F' := fun t : ℝ => localIntAux_jacquetKernelC_deriv y v t)
    (s := Metric.ball (0 : ℝ) 1) (x₀ := 0) (bound := bound) (μ := volume)
    (Metric.ball_mem_nhds 0 (by norm_num)) hF_meas hF_int hF'_meas h_bound
    hbound_int h_diff
  let J : ℂ := jacquetC (rtr (aC y) (sphC (1 / 6)))
  have hline : (fun t : ℝ => ∫ x : ℂ, localIntAux_jacquetKernelC y v t x) =
      fun t => psiC ((y : ℂ) * ((t : ℝ) • v)) * J := by
    funext t
    exact localIntAux_jacquetKernelC_integral_translate y v t
  have hchar := (localIntAux_psiC_direction_hasDerivAt y v).mul_const J
  have hchar' : HasDerivAt (fun t : ℝ => ∫ x : ℂ, localIntAux_jacquetKernelC y v t x)
      ((-(4 * Real.pi * Complex.I) *
        Complex.ofReal (((y : ℂ) * v).re)) * J) 0 := by
    rw [hline]
    simpa [J] using hchar
  have heq := hparam.2.unique hchar'
  exact ⟨hparam.1, by simpa [J] using heq⟩

/-- **jq:complex-derivative** (eq:theta-complex-derivative, 03:292–312). -/
theorem jacquetC_derivative (m : ℤ) (hm : m = 1 ∨ m = -1) (y : ℂˣ) :
    jacquetC (rtr (aC y) (derivVecC m (sphC (1 / 6)))) =
      -(4 * Real.pi * Complex.I) * besselConst * (Complex.normSq (y : ℂ) : ℂ) * omegaAng m y *
        (besselK (1 / 3) (4 * Real.pi * ‖(y : ℂ)‖) : ℂ) := by
  classical
  let J : ℂ := jacquetC (rtr (aC y) (sphC (1 / 6)))
  let D₁ : ℂ → ℂ := localIntAux_jacquetKernelC_deriv y 1 0
  let Dᵢ : ℂ → ℂ := localIntAux_jacquetKernelC_deriv y Complex.I 0
  have h₁ := localIntAux_jacquetKernelC_line_deriv_integrable y 1 (by simp)
  have hᵢ := localIntAux_jacquetKernelC_line_deriv_integrable y Complex.I (by simp)
  have hpoint (x : ℂ) : D₁ x - (m : ℂ) * Complex.I * Dᵢ x =
      psiC (-x) * derivVecC m (sphC (1 / 6)) (wC * nC x * aC y) := by
    dsimp only [D₁, Dᵢ]
    rw [localIntAux_jacquetKernelC_deriv_zero_eq y 1 x,
      localIntAux_jacquetKernelC_deriv_zero_eq y Complex.I x]
    simp only [derivVecC]
    ring
  have h_integral : jacquetC (rtr (aC y) (derivVecC m (sphC (1 / 6)))) =
      (∫ x : ℂ, D₁ x) - (m : ℂ) * Complex.I * (∫ x : ℂ, Dᵢ x) := by
    calc
      jacquetC (rtr (aC y) (derivVecC m (sphC (1 / 6)))) =
          ∫ x : ℂ, psiC (-x) * derivVecC m (sphC (1 / 6)) (wC * nC x * aC y) := by
            simp [jacquetC, rtr, mul_assoc]
      _ = ∫ x : ℂ, D₁ x - (m : ℂ) * Complex.I * Dᵢ x := by
            apply integral_congr_ae
            filter_upwards [] with x
            exact (hpoint x).symm
      _ = (∫ x : ℂ, D₁ x) - (m : ℂ) * Complex.I * (∫ x : ℂ, Dᵢ x) := by
            rw [integral_sub h₁.1 (hᵢ.1.const_mul ((m : ℂ) * Complex.I)),
              integral_const_mul]
  have hD₁ : (∫ x : ℂ, D₁ x) =
      -(4 * Real.pi * Complex.I) * ((y : ℂ).re : ℂ) * J := by
    simpa [D₁, J] using h₁.2
  have hReᵢ : (((y : ℂ) * Complex.I).re) = -(y : ℂ).im := by
    simp [Complex.mul_re]
  have hDᵢ : (∫ x : ℂ, Dᵢ x) =
      (4 * Real.pi * Complex.I) * ((y : ℂ).im : ℂ) * J := by
    calc
      _ = -(4 * Real.pi * Complex.I) *
          Complex.ofReal (((y : ℂ) * Complex.I).re) * J := by
            simpa [Dᵢ, J] using hᵢ.2
      _ = _ := by rw [hReᵢ, Complex.ofReal_neg]; ring
  have hcomb₁ : (∫ x : ℂ, D₁ x) - (1 : ℂ) * Complex.I * (∫ x : ℂ, Dᵢ x) =
      -(4 * Real.pi * Complex.I) * (y : ℂ) * J := by
    rw [hD₁, hDᵢ]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  have hcomb_neg1 : (∫ x : ℂ, D₁ x) - (-1 : ℂ) * Complex.I * (∫ x : ℂ, Dᵢ x) =
      -(4 * Real.pi * Complex.I) * star (y : ℂ) * J := by
    rw [hD₁, hDᵢ]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  let r : ℝ := ‖(y : ℂ)‖
  have hr : 0 < r := by
    dsimp [r]
    exact norm_pos_iff.mpr y.ne_zero
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hnormSq : (Complex.normSq (y : ℂ) : ℂ) = star (y : ℂ) * (y : ℂ) := by
    simp [Complex.normSq_eq_conj_mul_self]
  have hAng₁ : omegaAng 1 (y : ℂ) = (y : ℂ) / (r : ℂ) := by
    simp [omegaAng, r]
  have hAng_neg1 : omegaAng (-1) (y : ℂ) = (r : ℂ) / (y : ℂ) := by
    simp [omegaAng, r, zpow_neg_one]
  have hpolar₁ : (y : ℂ) * (r : ℂ) =
      (Complex.normSq (y : ℂ) : ℂ) * omegaAng 1 (y : ℂ) := by
    rw [hAng₁]
    have hnorm : (Complex.normSq (y : ℂ) : ℂ) = (r : ℂ) ^ 2 := by
      simp [Complex.normSq_eq_norm_sq, r]
    rw [hnorm]
    field_simp [hrne]
  have hpolar_neg1 : star (y : ℂ) * (r : ℂ) =
      (Complex.normSq (y : ℂ) : ℂ) * omegaAng (-1) (y : ℂ) := by
    rw [hAng_neg1, hnormSq]
    field_simp [hrne, y.ne_zero]
  rcases hm with hm | hm
  · subst m
    calc
      jacquetC (rtr (aC y) (derivVecC 1 (sphC (1 / 6)))) =
          (∫ x : ℂ, D₁ x) - (1 : ℂ) * Complex.I * (∫ x : ℂ, Dᵢ x) := by
            simpa using h_integral
      _ = -(4 * Real.pi * Complex.I) * (y : ℂ) * J := hcomb₁
      _ = -(4 * Real.pi * Complex.I) * besselConst *
            (Complex.normSq (y : ℂ) : ℂ) * omegaAng 1 (y : ℂ) *
              (besselK (1 / 3) (4 * Real.pi * r) : ℂ) := by
            rw [show J = ((besselConst * r *
              besselK (1 / 3) (4 * Real.pi * r) : ℝ) : ℂ) by
                dsimp [J, r]
                exact jacquetC_spherical y]
            have hpolar : (y : ℂ) *
                ((besselConst * r * besselK (1 / 3) (4 * Real.pi * r) : ℝ) : ℂ) =
                (besselConst : ℂ) * (Complex.normSq (y : ℂ) : ℂ) *
                  omegaAng 1 (y : ℂ) *
                    (besselK (1 / 3) (4 * Real.pi * r) : ℂ) := by
              calc
                _ = (besselConst : ℂ) * ((y : ℂ) * (r : ℂ)) *
                    (besselK (1 / 3) (4 * Real.pi * r) : ℂ) := by push_cast; ring
                _ = _ := by rw [hpolar₁]; ring
            calc
              _ = -(4 * Real.pi * Complex.I) *
                  ((y : ℂ) *
                    ((besselConst * r * besselK (1 / 3) (4 * Real.pi * r) : ℝ) : ℂ)) := by ring
              _ = -(4 * Real.pi * Complex.I) *
                  ((besselConst : ℂ) * (Complex.normSq (y : ℂ) : ℂ) *
                    omegaAng 1 (y : ℂ) *
                      (besselK (1 / 3) (4 * Real.pi * r) : ℂ)) := by rw [hpolar]
              _ = _ := by ring
  · subst m
    calc
      jacquetC (rtr (aC y) (derivVecC (-1) (sphC (1 / 6)))) =
          (∫ x : ℂ, D₁ x) - (-1 : ℂ) * Complex.I * (∫ x : ℂ, Dᵢ x) := by
            simpa using h_integral
      _ = -(4 * Real.pi * Complex.I) * star (y : ℂ) * J := hcomb_neg1
      _ = -(4 * Real.pi * Complex.I) * besselConst *
            (Complex.normSq (y : ℂ) : ℂ) * omegaAng (-1) (y : ℂ) *
              (besselK (1 / 3) (4 * Real.pi * r) : ℂ) := by
            rw [show J = ((besselConst * r *
              besselK (1 / 3) (4 * Real.pi * r) : ℝ) : ℂ) by
                dsimp [J, r]
                exact jacquetC_spherical y]
            have hpolar : star (y : ℂ) *
                ((besselConst * r * besselK (1 / 3) (4 * Real.pi * r) : ℝ) : ℂ) =
                (besselConst : ℂ) * (Complex.normSq (y : ℂ) : ℂ) *
                  omegaAng (-1) (y : ℂ) *
                    (besselK (1 / 3) (4 * Real.pi * r) : ℂ) := by
              calc
                _ = (besselConst : ℂ) * (star (y : ℂ) * (r : ℂ)) *
                    (besselK (1 / 3) (4 * Real.pi * r) : ℂ) := by push_cast; ring
                _ = _ := by rw [hpolar_neg1]; ring
            calc
              _ = -(4 * Real.pi * Complex.I) *
                  (star (y : ℂ) *
                    ((besselConst * r * besselK (1 / 3) (4 * Real.pi * r) : ℝ) : ℂ)) := by ring
              _ = -(4 * Real.pi * Complex.I) *
                  ((besselConst : ℂ) * (Complex.normSq (y : ℂ) : ℂ) *
                    omegaAng (-1) (y : ℂ) *
                      (besselK (1 / 3) (4 * Real.pi * r) : ℂ)) := by rw [hpolar]
              _ = _ := by ring


end ComplexInt

end ArtinPrimitiveRoots.A1.Theta

import ArtinPrimitiveRoots.Theta.LocalIntComplex05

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

theorem localIntAux_jacquetKernelC_integrable_zero (y : ℂˣ) (v : ℂ) :
    Integrable (localIntAux_jacquetKernelC y v 0) := by
  let r : ℝ := ‖(y : ℂ)‖
  let A : ℝ := min (r ^ 2) 1
  let C0 : ℝ := (r / A) ^ (4 / 3 : ℝ)
  let K : ℂ → ℂ := OAI.CubicEisenstein.hyperbolicKernel (4 / 3)
  have hr : 0 < r := by
    dsimp [r]
    exact norm_pos_iff.mpr y.ne_zero
  have hA : 0 < A := by
    dsimp [A]
    exact lt_min (sq_pos_of_pos hr) zero_lt_one
  have hu0 : upperM ℂ (0 : ℂ) = 1 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperM]
  have hn0 : nC (0 : ℂ) = 1 := by
    change ((upperM ℂ 0 : GL (Fin 2) ℂ) : PGL2 ℂ) = 1
    rw [hu0]
    simp
  have hkernel (x : ℂ) :
      localIntAux_jacquetKernelC y v 0 x =
        psiC (-x) * (((r / (r ^ 2 + ‖x‖ ^ 2) : ℝ) : ℂ) ^ (4 / 3 : ℂ)) := by
    change psiC (-x) *
        sphC (1 / 6) (wC * nC x * aC y * nC ((0 : ℝ) • v)) = _
    rw [zero_smul, hn0, mul_one, localIntAux_sphC_w_n_a]
  have hphase (x : ℂ) : ‖psiC (-x)‖ = 1 := by
    rw [localIntAux_psiC_neg_eq_breveE, OAI.CubicEisenstein.breveE_norm]
  have hKint : Integrable K := by
    dsimp [K]
    exact OAI.CubicEisenstein.hyperbolicKernel_integrable (4 / 3) (by norm_num)
  have hKnorm (x : ℂ) : ‖K x‖ = (1 + ‖x‖ ^ 2) ^ (-(4 / 3 : ℝ)) := by
    dsimp [K, OAI.CubicEisenstein.hyperbolicKernel]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    norm_num
  have hbasepos (x : ℂ) : 0 < r / (r ^ 2 + ‖x‖ ^ 2) := by
    exact div_pos hr (by positivity)
  have hF0norm (x : ℂ) :
      ‖localIntAux_jacquetKernelC y v 0 x‖ =
        (r / (r ^ 2 + ‖x‖ ^ 2)) ^ (4 / 3 : ℝ) := by
    rw [hkernel, norm_mul, hphase, one_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (hbasepos x)]
    norm_num
  have hdenlower (x : ℂ) : A * (1 + ‖x‖ ^ 2) ≤ r ^ 2 + ‖x‖ ^ 2 := by
    by_cases hr2 : r ^ 2 ≤ 1
    · rw [show A = r ^ 2 by simp [A, min_eq_left hr2]]
      nlinarith [mul_nonneg (sq_nonneg ‖x‖) (sub_nonneg.mpr hr2)]
    · have hr2' : 1 ≤ r ^ 2 := le_of_not_ge hr2
      rw [show A = 1 by simp [A, min_eq_right hr2']]
      nlinarith [sq_nonneg ‖x‖]
  have hbasele (x : ℂ) :
      r / (r ^ 2 + ‖x‖ ^ 2) ≤ (r / A) / (1 + ‖x‖ ^ 2) := by
    have hD : 0 < r ^ 2 + ‖x‖ ^ 2 := by positivity
    have hAD : 0 < A * (1 + ‖x‖ ^ 2) := mul_pos hA (by positivity)
    rw [div_div]
    apply (div_le_div_iff₀ hD hAD).2
    have hmul := mul_le_mul_of_nonneg_left (hdenlower x) hr.le
    nlinarith [hmul]
  have hpowle (x : ℂ) :
      (r / (r ^ 2 + ‖x‖ ^ 2)) ^ (4 / 3 : ℝ) ≤
        C0 * (1 + ‖x‖ ^ 2) ^ (-(4 / 3 : ℝ)) := by
    calc
      _ ≤ ((r / A) / (1 + ‖x‖ ^ 2)) ^ (4 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (hbasele x) (by norm_num)
      _ = C0 * (1 + ‖x‖ ^ 2) ^ (-(4 / 3 : ℝ)) := by
        rw [Real.div_rpow (by positivity) (by positivity)]
        change (r / A) ^ (4 / 3 : ℝ) *
          ((1 + ‖x‖ ^ 2) ^ (4 / 3 : ℝ))⁻¹ = _
        rw [← Real.rpow_neg (by positivity) (4 / 3 : ℝ)]
  have hmajor : Integrable (fun x : ℂ => C0 * ‖K x‖) := by
    have h := hKint.norm.const_mul C0
    simpa [mul_comm] using h
  have hmeas : AEStronglyMeasurable (localIntAux_jacquetKernelC y v 0) volume := by
    have hnCcont : Continuous nC := localIntAux_continuous_nC_complex
    have harg : Continuous (fun x : ℂ => wC * nC x * aC y * nC ((0 : ℝ) • v)) := by
      fun_prop
    have hcont : Continuous (localIntAux_jacquetKernelC y v 0) := by
      change Continuous (fun x : ℂ =>
        psiC (-x) * sphC (1 / 6) (wC * nC x * aC y * nC ((0 : ℝ) • v)))
      have hphase : Continuous fun x : ℂ => psiC (-x) := by
        unfold psiC
        fun_prop
      exact hphase.mul
        ((sphC_isSection (1 / 6)).2.comp harg)
    exact hcont.aestronglyMeasurable
  apply hmajor.mono' hmeas
  filter_upwards [] with x
  calc
    ‖localIntAux_jacquetKernelC y v 0 x‖ = (r / (r ^ 2 + ‖x‖ ^ 2)) ^ (4 / 3 : ℝ) := hF0norm x
    _ ≤ C0 * (1 + ‖x‖ ^ 2) ^ (-(4 / 3 : ℝ)) := hpowle x
    _ = C0 * ‖K x‖ := by rw [hKnorm]

theorem localIntAux_psiC_direction_hasDerivAt (y : ℂˣ) (v : ℂ) :
    HasDerivAt (fun t : ℝ => psiC ((y : ℂ) * ((t : ℝ) • v)))
      (-(4 * Real.pi * Complex.I) *
        Complex.ofReal (((y : ℂ) * v).re)) 0 := by
  let a : ℝ := ((y : ℂ) * v).re
  let c : ℂ := -(4 * Real.pi * Complex.I * (a : ℂ))
  have hsmul (t : ℝ) : (t : ℝ) • v = (t : ℂ) * v := by
    simp [smul_eq_mul]
  have hRe (t : ℝ) : ((y : ℂ) * ((t : ℝ) • v)).re = t * a := by
    rw [hsmul]
    have hmul : (y : ℂ) * ((t : ℂ) * v) = (t : ℂ) * ((y : ℂ) * v) := by ring
    rw [hmul, Complex.mul_re]
    simp [a]
  have harg (t : ℝ) :
      -(4 * Real.pi * Complex.I *
        (((y : ℂ) * ((t : ℝ) • v)).re : ℂ)) = (t : ℂ) * c := by
    rw [hRe]
    dsimp [c, a]
    rw [Complex.ofReal_mul]
    ring
  have hfun : (fun t : ℝ => psiC ((y : ℂ) * ((t : ℝ) • v))) =
      fun t : ℝ => Complex.exp ((t : ℂ) * c) := by
    funext t
    unfold psiC
    rw [harg]
  have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 :=
    Complex.ofRealCLM.hasDerivAt
  have hmul := hcast.const_mul c
  have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * c) c 0 := by
    have hfun : (fun t : ℝ => (t : ℂ) * c) = fun t : ℝ => c * (t : ℂ) := by
      funext t
      ring
    rw [hfun]
    simpa using hmul
  have hExpF := (Complex.hasDerivAt_exp (0 : ℂ)).hasFDerivAt.restrictScalars ℝ
  have hcompExp := HasFDerivAt.comp_hasDerivAt_of_eq
    (f := fun t : ℝ => (t : ℂ) * c) (0 : ℝ) (y := (0 : ℂ)) hExpF hlin (by simp)
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * c)) c 0 := by
    simpa [Function.comp_def, hExpF] using hcompExp
  have hchar : HasDerivAt (fun t : ℝ => psiC ((y : ℂ) * ((t : ℝ) • v))) c 0 := by
    rw [hfun]
    simpa using hexp
  simpa [c, a] using hchar

theorem localIntAux_jacquetKernelC_deriv_zero_eq (y : ℂˣ) (v : ℂ) (x : ℂ) :
    localIntAux_jacquetKernelC_deriv y v 0 x =
      psiC (-x) * fderiv ℝ
        (fun z : ℂ => sphC (1 / 6) (wC * nC x * aC y * nC z)) 0 v := by
  let G : GL (Fin 2) ℂ := localIntAux_jacquetMatrixC y x
  have hq : wC * nC x * aC y = QuotientGroup.mk G := by
    simpa [G, localIntAux_jacquetMatrixC] using localIntAux_jacquetMatrixC_mk y x
  let h : ℂ → ℂ := fun z => sphC (1 / 6) (QuotientGroup.mk G * nC z)
  have hdiff : DifferentiableAt ℝ h 0 := localIntAux_sphC_right_n_differentiableAt G 0
  have hv : HasDerivAt (fun t : ℝ => (t : ℝ) • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hcomp : HasDerivAt (fun t : ℝ => h ((t : ℝ) • v))
      (fderiv ℝ h 0 v) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp)
  have hcomp' := hcomp.const_mul (psiC (-x))
  have hfun : (fun t : ℝ => localIntAux_jacquetKernelC y v t x) =
      fun t => psiC (-x) * h ((t : ℝ) • v) := by
    funext t
    simp [localIntAux_jacquetKernelC, h, hq]
  have hevent : (fun t : ℝ => localIntAux_jacquetKernelC y v t x) =ᶠ[nhds (0 : ℝ)]
      fun t => psiC (-x) * h ((t : ℝ) • v) :=
    Filter.Eventually.of_forall (fun t => congrFun hfun t)
  have hcompKernel : HasDerivAt (fun t : ℝ => localIntAux_jacquetKernelC y v t x)
      (psiC (-x) * fderiv ℝ h 0 v) 0 :=
    (Filter.EventuallyEq.hasDerivAt_iff hevent).2 hcomp'
  have heval := (localIntAux_jacquetKernelC_hasDerivAt y v 0 x).unique hcompKernel
  simpa [h, hq, localIntAux_jacquetKernelC_deriv] using heval


end ComplexInt

end ArtinPrimitiveRoots.A1.Theta

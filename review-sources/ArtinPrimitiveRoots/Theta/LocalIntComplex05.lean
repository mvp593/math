import ArtinPrimitiveRoots.Theta.LocalIntComplex04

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

theorem localIntAux_jacquetKernelC_deriv_continuous (y : ℂˣ) (v : ℂ) (t : ℝ) :
    Continuous (localIntAux_jacquetKernelC_deriv y v t) := by
  let G : ℂ → GL (Fin 2) ℂ := fun x =>
    localIntAux_jacquetMatrixC y x * upperM ℂ ((t : ℝ) • v)
  let B : ℂ → ℝ := fun x =>
    Complex.normSq ((G x : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
      Complex.normSq ((G x : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
  have hU : Continuous (upperM ℂ) := localIntAux_continuous_upperM_complex
  have hG : Continuous G := by
    dsimp [G, localIntAux_jacquetMatrixC]
    fun_prop
  have hB : Continuous B := by
    dsimp [B]
    fun_prop
  have hBpos (x : ℂ) : 0 < B x := by
    simpa [B, G] using localIntAux_sphC_bottom_norm_pos (G x)
  have hBne (x : ℂ) : (B x : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (hBpos x))
  have hcoef : Continuous fun x : ℂ =>
      -((4 / 3 : ℂ) / (B x : ℂ)) := by
    exact (continuous_const.div (Complex.continuous_ofReal.comp hB) hBne).neg
  have hsph : Continuous fun x : ℂ => sphericalC (1 / 6) (G x) :=
    (localIntAux_sphericalC_continuous (1 / 6)).comp hG
  have hdir : Continuous fun x : ℂ =>
      ((2 * (v * (G x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
        star ((G x : Matrix (Fin 2) (Fin 2) ℂ) 1 1)).re : ℝ) : ℂ) := by
    fun_prop
  have hphase : Continuous fun x : ℂ => psiC (-x) := by
    unfold psiC
    fun_prop
  change Continuous fun x : ℂ =>
    psiC (-x) * (-((4 / 3 : ℂ) / (B x : ℂ))) *
      sphericalC (1 / 6) (G x) *
        ((2 * (v * (G x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
          star ((G x : Matrix (Fin 2) (Fin 2) ℂ) 1 1)).re : ℝ) : ℂ)
  exact ((hphase.mul hcoef).mul hsph).mul hdir

theorem localIntAux_jacquetKernelC_hasDerivAt (y : ℂˣ) (v : ℂ) (t : ℝ) (x : ℂ) :
    HasDerivAt (fun t' : ℝ => localIntAux_jacquetKernelC y v t' x)
      (localIntAux_jacquetKernelC_deriv y v t x) t := by
  let u : ℂ := (t : ℝ) • v
  let G : GL (Fin 2) ℂ := localIntAux_jacquetMatrixC y x
  let G' : GL (Fin 2) ℂ := G * upperM ℂ u
  have hq : wC * nC x * aC y = QuotientGroup.mk G := by
    simpa [G, localIntAux_jacquetMatrixC] using localIntAux_jacquetMatrixC_mk y x
  let h : ℂ → ℂ := fun z => sphC (1 / 6) (QuotientGroup.mk G * nC z)
  have hdiff : DifferentiableAt ℝ h u := localIntAux_sphC_right_n_differentiableAt G u
  have hv : HasDerivAt (fun t' : ℝ => (t' : ℝ) • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  have hcomp : HasDerivAt (fun t' : ℝ => h ((t' : ℝ) • v))
      (fderiv ℝ h u v) t :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq t hv (by simp [u])
  have hfd : fderiv ℝ h u v =
      -((4 / 3 : ℂ) /
        ((Complex.normSq ((G' : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
          Complex.normSq ((G' : Matrix (Fin 2) (Fin 2) ℂ) 1 1) : ℝ) : ℂ)) *
        sphericalC (1 / 6) G' *
          ((2 * (v * (G' : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
            star ((G' : Matrix (Fin 2) (Fin 2) ℂ) 1 1)).re : ℝ) : ℂ) := by
    rw [localIntAux_sphC_right_n_fderiv_at]
    have hbase := localIntAux_sphC_right_n_fderiv (1 / 6) G' v
    change fderiv ℝ (fun z : ℂ =>
      sphC (1 / 6) (QuotientGroup.mk (G * upperM ℂ u) * nC z)) 0 v = _ at hbase
    have hcomm :
        (((G' : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * v *
          star ((G' : Matrix (Fin 2) (Fin 2) ℂ) 1 1)).re =
        (v * ((G' : Matrix (Fin 2) (Fin 2) ℂ) 1 0) *
          star ((G' : Matrix (Fin 2) (Fin 2) ℂ) 1 1)).re := by
      congr 1
      ring
    rw [hcomm] at hbase
    rw [show (1 : ℂ) + 2 * (1 / 6 : ℂ) = (4 / 3 : ℂ) by norm_num] at hbase
    exact hbase
  have hcomp' := hcomp.const_mul (psiC (-x))
  have hfun : (fun t' : ℝ => localIntAux_jacquetKernelC y v t' x) =
      fun t' => psiC (-x) * h ((t' : ℝ) • v) := by
    funext t'
    simp [localIntAux_jacquetKernelC, h, hq]
  have hval : localIntAux_jacquetKernelC_deriv y v t x =
      psiC (-x) * fderiv ℝ h u v := by
    change psiC (-x) *
        (-((4 / 3 : ℂ) /
          ((Complex.normSq ((G' : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
            Complex.normSq ((G' : Matrix (Fin 2) (Fin 2) ℂ) 1 1) : ℝ) : ℂ))) *
          sphericalC (1 / 6) G' *
            ((2 * (v * (G' : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
              star ((G' : Matrix (Fin 2) (Fin 2) ℂ) 1 1)).re : ℝ) : ℂ) =
      psiC (-x) * fderiv ℝ h u v
    rw [hfd]
    ring
  rw [hfun, hval]
  exact hcomp'

theorem localIntAux_jacquetMatrixC_bottom (y : ℂˣ) (x u : ℂ) :
    ((localIntAux_jacquetMatrixC y x * upperM ℂ u : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
        (y : ℂ) ∧
      ((localIntAux_jacquetMatrixC y x * upperM ℂ u : GL (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
        x + (y : ℂ) * u := by
  constructor
  · simp [localIntAux_jacquetMatrixC, weylM, upperM, diagM, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [localIntAux_jacquetMatrixC, weylM, upperM, diagM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem localIntAux_jacquetMatrixC_spherical (y : ℂˣ) (x u : ℂ) :
    sphericalC (1 / 6) (localIntAux_jacquetMatrixC y x * upperM ℂ u) =
      ((‖(y : ℂ)‖ / (‖(y : ℂ)‖ ^ 2 + ‖x + (y : ℂ) * u‖ ^ 2) : ℝ) : ℂ) ^
        (4 / 3 : ℂ) := by
  let G : GL (Fin 2) ℂ := localIntAux_jacquetMatrixC y x
  let G' : GL (Fin 2) ℂ := G * upperM ℂ u
  have hq : wC * nC x * aC y = QuotientGroup.mk G := by
    simpa [G, localIntAux_jacquetMatrixC] using localIntAux_jacquetMatrixC_mk y x
  have hroot : (wC * nC x * aC y) * nC u =
      wC * nC (x + (y : ℂ) * u) * aC y := by
    calc
      (wC * nC x * aC y) * nC u =
          wC * nC x * (aC y * nC u) := by rw [mul_assoc]
      _ = wC * nC x * (nC ((y : ℂ) * u) * aC y) := by rw [localIntAux_aC_nC]
      _ = wC * (nC x * nC ((y : ℂ) * u)) * aC y := by simp [mul_assoc]
      _ = wC * nC (x + (y : ℂ) * u) * aC y := by rw [localIntAux_nC_add]
  have hmul : QuotientGroup.mk G * nC u = QuotientGroup.mk G' := by
    change (G : PGL2 ℂ) * ((upperM ℂ u : GL (Fin 2) ℂ) : PGL2 ℂ) =
      ((G * upperM ℂ u : GL (Fin 2) ℂ) : PGL2 ℂ)
    rw [← QuotientGroup.mk_mul]
  have hG' : QuotientGroup.mk G' = wC * nC (x + (y : ℂ) * u) * aC y := by
    calc
      QuotientGroup.mk G' = QuotientGroup.mk G * nC u := hmul.symm
      _ = (wC * nC x * aC y) * nC u := by rw [hq]
      _ = _ := hroot
  calc
    sphericalC (1 / 6) (localIntAux_jacquetMatrixC y x * upperM ℂ u) =
        sphericalC (1 / 6) G' := by rfl
    _ = sphC (1 / 6) (QuotientGroup.mk G') := (sphC_mk (1 / 6) G').symm
    _ = sphC (1 / 6) (wC * nC (x + (y : ℂ) * u) * aC y) :=
      congrArg (sphC (1 / 6)) hG'
    _ = _ := localIntAux_sphC_w_n_a y (x + (y : ℂ) * u)

def localIntAux_jacquetKernelC_majorantConst (y : ℂˣ) : ℝ :=
  let r : ℝ := ‖(y : ℂ)‖
  let c : ℝ := (min (r ^ 2) 1) / (3 + 2 * r ^ 2)
  2 * (4 / 3 : ℝ) * r * (r / c) ^ (4 / 3 : ℝ) * c ^ (-(1 / 2 : ℝ))

theorem localIntAux_jacquetKernelC_deriv_bound (y : ℂˣ) (v : ℂ) (t : ℝ) (x : ℂ)
    (hv : ‖v‖ = 1) (ht : t ∈ Metric.ball (0 : ℝ) 1) :
    ‖localIntAux_jacquetKernelC_deriv y v t x‖ ≤
      localIntAux_jacquetKernelC_majorantConst y *
        ‖OAI.CubicEisenstein.hyperbolicKernel (11 / 6) x‖ := by
  let r : ℝ := ‖(y : ℂ)‖
  let u : ℂ := (t : ℝ) • v
  let d : ℂ := x + (y : ℂ) * u
  let D : ℝ := r ^ 2 + ‖d‖ ^ 2
  let q : ℝ := ‖x‖ ^ 2
  let c : ℝ := (min (r ^ 2) 1) / (3 + 2 * r ^ 2)
  let p : ℝ := 4 / 3
  have hr : 0 < r := by
    dsimp [r]
    exact norm_pos_iff.mpr y.ne_zero
  have ht' : ‖t‖ < 1 := by
    simpa [Metric.mem_ball] using ht
  have hu : ‖u‖ ≤ 1 := by
    calc
      ‖u‖ = ‖(t : ℝ)‖ * ‖v‖ := by simp [u, norm_smul]
      _ = ‖t‖ := by rw [hv]; simp
      _ ≤ 1 := ht'.le
  have hyu : ‖(y : ℂ) * u‖ ≤ r := by
    calc
      ‖(y : ℂ) * u‖ = ‖(y : ℂ)‖ * ‖u‖ := norm_mul _ _
      _ = r * ‖u‖ := by rfl
      _ ≤ r := by nlinarith [hu]
  have hxle : ‖x‖ ≤ ‖d‖ + r := by
    have hx : x = d - (y : ℂ) * u := by
      dsimp [d]
      ring
    rw [hx]
    exact (norm_sub_le _ _).trans (by nlinarith [hyu])
  have hxq : q ≤ 2 * ‖d‖ ^ 2 + 2 * r ^ 2 := by
    dsimp [q]
    have hsq : ‖x‖ ^ 2 ≤ (‖d‖ + r) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) hr.le)).2 hxle
    nlinarith [hsq, sq_nonneg (‖d‖ - r)]
  have hcpos : 0 < c := by
    dsimp [c]
    positivity
  have hDpos : 0 < D := by
    dsimp [D]
    positivity
  have hDlower : c * (1 + q) ≤ D := by
    have hA : 0 < min (r ^ 2) 1 := lt_min (sq_pos_of_pos hr) zero_lt_one
    have hA1 : min (r ^ 2) 1 ≤ 1 := min_le_right _ _
    have hA2 : min (r ^ 2) 1 ≤ r ^ 2 := min_le_left _ _
    have hDaux : min (r ^ 2) 1 * (1 + ‖d‖ ^ 2) ≤ D := by
      dsimp [D]
      nlinarith [mul_nonneg (sq_nonneg ‖d‖) (sub_nonneg.mpr hA1), hA2]
    have haux : 1 + q ≤ (3 + 2 * r ^ 2) * (1 + ‖d‖ ^ 2) := by
      dsimp [q]
      nlinarith [hxq, sq_nonneg ‖d‖]
    calc
      c * (1 + q) ≤ c * ((3 + 2 * r ^ 2) * (1 + ‖d‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left haux (le_of_lt hcpos)
      _ = min (r ^ 2) 1 * (1 + ‖d‖ ^ 2) := by
        dsimp [c]
        field_simp
      _ ≤ D := hDaux
  have hbasele : r / D ≤ (r / c) / (1 + q) := by
    have hright : 0 < c * (1 + q) := mul_pos hcpos (by positivity)
    rw [div_div]
    apply (div_le_div_iff₀ hDpos hright).2
    have hmul := mul_le_mul_of_nonneg_left hDlower hr.le
    nlinarith [hmul]
  have hbasepow : (r / D) ^ p ≤ (r / c) ^ p * (1 + q) ^ (-p) := by
    calc
      (r / D) ^ p ≤ ((r / c) / (1 + q)) ^ p :=
        Real.rpow_le_rpow (by positivity) hbasele (by norm_num [p])
      _ = (r / c) ^ p * (1 + q) ^ (-p) := by
        rw [Real.div_rpow (by positivity) (by positivity)]
        change (r / c) ^ p * ((1 + q) ^ p)⁻¹ = _
        rw [← Real.rpow_neg (by positivity) p]
  have hdsq : ‖d‖ ^ 2 ≤ D := by
    dsimp [D]
    nlinarith [sq_nonneg r]
  have hdroot : ‖d‖ ≤ Real.sqrt D := by
    have h := Real.sqrt_le_sqrt hdsq
    simpa [Real.sqrt_sq (norm_nonneg d)] using h
  have hrootdiv : Real.sqrt D / D = D ^ (-(1 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hDpos]
    norm_num
  have hdirpow : ‖d‖ / D ≤ D ^ (-(1 / 2 : ℝ)) := by
    calc
      ‖d‖ / D ≤ Real.sqrt D / D := div_le_div_of_nonneg_right hdroot (le_of_lt hDpos)
      _ = _ := hrootdiv
  have hdirpow' : ‖d‖ / D ≤ c ^ (-(1 / 2 : ℝ)) * (1 + q) ^ (-(1 / 2 : ℝ)) := by
    calc
      ‖d‖ / D ≤ (c * (1 + q)) ^ (-(1 / 2 : ℝ)) :=
        hdirpow.trans (Real.rpow_le_rpow_of_nonpos (by positivity) hDlower (by norm_num))
      _ = _ := by
        rw [Real.mul_rpow (le_of_lt hcpos) (by positivity)]
  have hphase : ‖psiC (-x)‖ = 1 := by
    rw [localIntAux_psiC_neg_eq_breveE, OAI.CubicEisenstein.breveE_norm]
  have hden : 0 < r ^ 2 + ‖d‖ ^ 2 := by positivity
  have hrows := localIntAux_jacquetMatrixC_bottom y x ((t : ℝ) • v)
  have hcM :
      (((localIntAux_jacquetMatrixC y x : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        ((upperM ℂ ((t : ℂ) * v) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 =
        (y : ℂ) := by
    simpa [smul_eq_mul] using hrows.1
  have hdM :
      (((localIntAux_jacquetMatrixC y x : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        ((upperM ℂ ((t : ℂ) * v) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 =
        d := by
    simpa [smul_eq_mul, d, u] using hrows.2
  have hkernelval : localIntAux_jacquetKernelC_deriv y v t x =
      psiC (-x) * (-((4 / 3 : ℂ) / ((r ^ 2 + ‖d‖ ^ 2 : ℝ) : ℂ))) *
        (((r / (r ^ 2 + ‖d‖ ^ 2) : ℝ) : ℂ) ^ (4 / 3 : ℂ)) *
          ((2 * (v * (y : ℂ) * star d).re : ℝ) : ℂ) := by
    dsimp [localIntAux_jacquetKernelC_deriv]
    rw [hcM, hdM]
    have hsph : sphericalC (1 / 6)
        (localIntAux_jacquetMatrixC y x * upperM ℂ ((t : ℂ) * v)) =
        (((r / (r ^ 2 + ‖d‖ ^ 2) : ℝ) : ℂ) ^ (4 / 3 : ℂ)) := by
      simpa [smul_eq_mul, r, D, d, u, Complex.normSq_eq_norm_sq] using
        localIntAux_jacquetMatrixC_spherical y x ((t : ℝ) • v)
    rw [hsph]
    simp [smul_eq_mul, r, D, d, u, Complex.normSq_eq_norm_sq]
  have hcoefnorm :
      ‖-((4 / 3 : ℂ) / ((r ^ 2 + ‖d‖ ^ 2 : ℝ) : ℂ))‖ =
        (4 / 3 : ℝ) / (r ^ 2 + ‖d‖ ^ 2) := by
    have hnum : ‖(4 / 3 : ℂ)‖ = (4 / 3 : ℝ) := by norm_num
    have hdennorm :
        ‖((r ^ 2 + ‖d‖ ^ 2 : ℝ) : ℂ)‖ = |r ^ 2 + ‖d‖ ^ 2| :=
      RCLike.norm_ofReal _
    calc
      _ = ‖(4 / 3 : ℂ)‖ / ‖((r ^ 2 + ‖d‖ ^ 2 : ℝ) : ℂ)‖ := by rw [norm_neg, norm_div]
      _ = _ := by rw [hnum, hdennorm, abs_of_pos hden]
  have hsphnorm :
      ‖(((r / (r ^ 2 + ‖d‖ ^ 2 : ℝ) : ℝ) : ℂ) ^ (4 / 3 : ℂ))‖ =
        (r / (r ^ 2 + ‖d‖ ^ 2)) ^ p := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hr hden)]
    norm_num [p]
  have hdirnorm :
      ‖((2 * (v * (y : ℂ) * star d).re : ℝ) : ℂ)‖ ≤ 2 * r * ‖d‖ := by
    calc
      ‖((2 * (v * (y : ℂ) * star d).re : ℝ) : ℂ)‖ =
          |2 * (v * (y : ℂ) * star d).re| := RCLike.norm_ofReal _
      _ =
          2 * |(v * (y : ℂ) * star d).re| := by rw [abs_mul, abs_of_pos (by norm_num)]
      _ ≤ 2 * ‖v * (y : ℂ) * star d‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
      _ = 2 * r * ‖d‖ := by simp [norm_mul, norm_star, hv, r, mul_assoc]
  have hrough :
      ‖localIntAux_jacquetKernelC_deriv y v t x‖ ≤
        2 * (4 / 3 : ℝ) * r * (r / D) ^ p * (‖d‖ / D) := by
    have hleft : 0 ≤ ((4 / 3 : ℝ) / D) * (r / D) ^ p := by positivity
    calc
      _ = ((4 / 3 : ℝ) / D) * (r / D) ^ p *
          ‖((2 * (v * (y : ℂ) * star d).re : ℝ) : ℂ)‖ := by
        rw [hkernelval, norm_mul, norm_mul, norm_mul, hphase, one_mul, hcoefnorm, hsphnorm] <;> ring
      _ ≤ ((4 / 3 : ℝ) / D) * (r / D) ^ p * (2 * r * ‖d‖) :=
        mul_le_mul_of_nonneg_left hdirnorm hleft
      _ = _ := by
        field_simp [ne_of_gt hDpos] <;> ring
  have hprod : (r / D) ^ p * (‖d‖ / D) ≤
      ((r / c) ^ p * (1 + q) ^ (-p)) *
        (c ^ (-(1 / 2 : ℝ)) * (1 + q) ^ (-(1 / 2 : ℝ))) := by
    calc
      _ ≤ (r / D) ^ p *
          (c ^ (-(1 / 2 : ℝ)) * (1 + q) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hdirpow' (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hbasepow (by positivity)
  have hcoef : 0 ≤ 2 * (4 / 3 : ℝ) * r := by positivity
  have hpow : (1 + q) ^ (-p) * (1 + q) ^ (-(1 / 2 : ℝ)) =
      (1 + q) ^ (-(11 / 6 : ℝ)) := by
    rw [← Real.rpow_add (by positivity : 0 < 1 + q)]
    norm_num [p]
  have hmain :
      ‖localIntAux_jacquetKernelC_deriv y v t x‖ ≤
        2 * (4 / 3 : ℝ) * r * (r / c) ^ p * c ^ (-(1 / 2 : ℝ)) *
          (1 + q) ^ (-(11 / 6 : ℝ)) := by
    calc
      _ ≤ 2 * (4 / 3 : ℝ) * r * ((r / D) ^ p * (‖d‖ / D)) := by
        simpa [mul_assoc] using hrough
      _ ≤ 2 * (4 / 3 : ℝ) * r *
          (((r / c) ^ p * (1 + q) ^ (-p)) *
            (c ^ (-(1 / 2 : ℝ)) * (1 + q) ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hprod hcoef
      _ = (2 * (4 / 3 : ℝ) * r * (r / c) ^ p * c ^ (-(1 / 2 : ℝ))) *
            ((1 + q) ^ (-p) * (1 + q) ^ (-(1 / 2 : ℝ))) := by ring
      _ = _ := by rw [hpow]
  have hK11 :
      ‖OAI.CubicEisenstein.hyperbolicKernel (11 / 6) x‖ =
        (1 + ‖x‖ ^ 2) ^ (-(11 / 6 : ℝ)) := by
    unfold OAI.CubicEisenstein.hyperbolicKernel
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    norm_num
  simpa [localIntAux_jacquetKernelC_majorantConst, r, c, q, hK11, p] using hmain


end ComplexInt

end ArtinPrimitiveRoots.A1.Theta

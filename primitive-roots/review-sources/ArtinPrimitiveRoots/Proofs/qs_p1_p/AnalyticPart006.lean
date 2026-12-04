import ArtinPrimitiveRoots.Proofs.qs_p1_p.AnalyticPart005


/-!
# P1 analytic helpers

The initial helper proves absolute convergence of the transformed ideal series. The contour and
Mellin continuation arguments are added below as they are established.
-/

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain MeasureTheory
open Asymptotics
open Set
open Filter Topology
open scoped FourierTransform
open scoped Interval

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {K : Type} [Field K] [NumberField K]

theorem qsP1Aux_qs_p1_expWeight_deriv1 (c u : ℝ) :
    deriv (fun v : ℝ => (Real.exp (-c * v) : ℝ) : ℝ → ℂ) u =
      ((-c * Real.exp (-c * u) : ℝ) : ℂ) := by
  let f : ℝ → ℝ := fun v => Real.exp (-c * v)
  have hreal : deriv (𝕜 := ℝ) (F := ℝ) f u = -c * Real.exp (-c * u) := by
    have h := congrFun (iteratedDeriv_exp_const_mul 1 (-c : ℝ)) u
    simpa [f, iteratedDeriv_one, mul_comm] using h
  have hhas : HasDerivAt f (deriv (𝕜 := ℝ) (F := ℝ) f u) u :=
    (by fun_prop : DifferentiableAt ℝ f u).hasDerivAt
  have hcast : HasDerivAt (fun v : ℝ => (f v : ℂ)) ((deriv f u : ℝ) : ℂ) u :=
    HasDerivAt.ofReal_comp hhas
  change deriv (fun v : ℝ => (f v : ℂ)) u = _
  rw [hcast.deriv, hreal]

theorem qsP1Aux_qs_p1_expWeight_deriv2 (c u : ℝ) :
    iteratedDeriv 2 (fun v : ℝ => (Real.exp (-c * v) : ℝ) : ℝ → ℂ) u =
      ((c ^ 2 * Real.exp (-c * u) : ℝ) : ℂ) := by
  let f : ℝ → ℝ := fun v => Real.exp (-c * v)
  let E : ℝ → ℂ := fun v => (f v : ℂ)
  have hEderiv : deriv (𝕜 := ℝ) (F := ℂ) E =
      fun v => (deriv (𝕜 := ℝ) (F := ℝ) f v : ℂ) := by
    funext v
    have hhas : HasDerivAt f (deriv (𝕜 := ℝ) (F := ℝ) f v) v :=
      (by fun_prop : DifferentiableAt ℝ f v).hasDerivAt
    have hcast : HasDerivAt (fun w : ℝ => (f w : ℂ))
        ((deriv (𝕜 := ℝ) (F := ℝ) f v : ℝ) : ℂ) v :=
      HasDerivAt.ofReal_comp hhas
    change deriv (fun w : ℝ => (f w : ℂ)) v = _
    exact hcast.deriv
  have hreal2 : deriv (𝕜 := ℝ) (F := ℝ)
      (deriv (𝕜 := ℝ) (F := ℝ) f) u =
      c ^ 2 * Real.exp (-c * u) := by
    have h := congrFun (iteratedDeriv_exp_const_mul 2 (-c : ℝ)) u
    simpa [f, iteratedDeriv_succ, iteratedDeriv_one, pow_two, mul_comm] using h
  have hderiv : HasDerivAt
      (fun v : ℝ => (deriv (𝕜 := ℝ) (F := ℝ) f v : ℂ))
      ((deriv (𝕜 := ℝ) (F := ℝ)
        (deriv (𝕜 := ℝ) (F := ℝ) f) u : ℝ) : ℂ) u := by
    have hdiff : DifferentiableAt ℝ (deriv (𝕜 := ℝ) (F := ℝ) f) u := by fun_prop
    exact HasDerivAt.ofReal_comp hdiff.hasDerivAt
  change iteratedDeriv 2 E u = _
  rw [iteratedDeriv_succ, iteratedDeriv_one, hEderiv]
  change deriv (fun v : ℝ => (deriv (𝕜 := ℝ) (F := ℝ) f v : ℂ)) u = _
  rw [hderiv.deriv, hreal2]

def qsP1Aux_qsP1LogKernelLine (c : ℝ) (h : ℝ → ℂ) (u : ℝ) : ℂ :=
  ((Real.exp (-c * u) : ℝ) : ℂ) * qsTransform K h (Real.exp (-u))

theorem qsP1Aux_qs_p1_logKernelLine_deriv1 [IsTotallyComplex K]
    (c : ℝ) (h : ℝ → ℂ) (hh : IsQSWeight h) (u : ℝ) :
    iteratedDeriv 1 (qsP1Aux_qsP1LogKernelLine (K := K) c h) u =
      ((-c * Real.exp (-c * u) : ℝ) : ℂ) * qsTransform K h (Real.exp (-u)) +
        ((Real.exp (-c * u) : ℝ) : ℂ) *
          (deriv (qsTransform K h) (Real.exp (-u)) * (-Real.exp (-u))) := by
  obtain ⟨hTdiff, _⟩ := qs_transform_bounds_P0 (K := K) h hh 1 0 1 (by norm_num)
  let E : ℝ → ℂ := fun v => (Real.exp (-c * v) : ℝ)
  let H : ℝ → ℂ := fun v => qsTransform K h (Real.exp (-v))
  have hE : ContDiffAt ℝ 1 E u := by
    change ContDiffAt ℝ 1 (fun v : ℝ => Complex.ofReal (Real.exp (-c * v))) u
    have hlin : ContDiffAt ℝ 1 (fun v : ℝ => -c * v) u := by fun_prop
    exact Complex.ofRealCLM.contDiff.comp_contDiffAt u
      (Real.contDiff_exp.contDiffAt.comp u hlin)
  have hT : ContDiffAt ℝ 1 (qsTransform K h) (Real.exp (-u)) := by
    have hT' : ContDiffOn ℝ 1 (qsTransform K h) (Set.Ioi 0) :=
      hTdiff.of_le (by norm_num)
    exact hT'.contDiffAt (isOpen_Ioi.mem_nhds (Real.exp_pos _))
  have hH : ContDiffAt ℝ 1 H u := by
    dsimp [H]
    exact hT.comp u (by fun_prop)
  have hHderiv : deriv H u =
      deriv (qsTransform K h) (Real.exp (-u)) * (-Real.exp (-u)) := by
    simpa [H, iteratedDeriv_one] using
      (qsP1Aux_qs_p1_transform_log_comp_deriv1 (K := K) h hh u)
  have hmul := deriv_mul (hE.differentiableAt (by norm_num))
    (hH.differentiableAt (by norm_num))
  change iteratedDeriv 1 (E * H) u = _
  rw [iteratedDeriv_one, hmul, qsP1Aux_qs_p1_expWeight_deriv1, hHderiv]

theorem qsP1Aux_qs_p1_logKernelLine_deriv2 [IsTotallyComplex K]
    (c : ℝ) (h : ℝ → ℂ) (hh : IsQSWeight h) (u : ℝ) :
    iteratedDeriv 2 (qsP1Aux_qsP1LogKernelLine (K := K) c h) u =
      ((c ^ 2 * Real.exp (-c * u) : ℝ) : ℂ) *
          qsTransform K h (Real.exp (-u)) +
        2 * ((-c * Real.exp (-c * u) : ℝ) : ℂ) *
          (deriv (qsTransform K h) (Real.exp (-u)) * (-Real.exp (-u))) +
        ((Real.exp (-c * u) : ℝ) : ℂ) *
          (iteratedDeriv 2 (qsTransform K h) (Real.exp (-u)) *
              (Real.exp (-u)) ^ 2 +
            deriv (qsTransform K h) (Real.exp (-u)) * Real.exp (-u)) := by
  obtain ⟨hTdiff, _⟩ := qs_transform_bounds_P0 (K := K) h hh 1 0 1 (by norm_num)
  let E : ℝ → ℂ := fun v => (Real.exp (-c * v) : ℝ)
  let H : ℝ → ℂ := fun v => qsTransform K h (Real.exp (-v))
  have hE : ContDiffAt ℝ 2 E u := by
    change ContDiffAt ℝ 2 (fun v : ℝ => Complex.ofReal (Real.exp (-c * v))) u
    have hlin : ContDiffAt ℝ 2 (fun v : ℝ => -c * v) u := by fun_prop
    exact Complex.ofRealCLM.contDiff.comp_contDiffAt u
      (Real.contDiff_exp.contDiffAt.comp u hlin)
  have hT : ContDiffAt ℝ 2 (qsTransform K h) (Real.exp (-u)) := by
    have hT' : ContDiffOn ℝ 2 (qsTransform K h) (Set.Ioi 0) :=
      hTdiff.of_le (by norm_num)
    exact hT'.contDiffAt (isOpen_Ioi.mem_nhds (Real.exp_pos _))
  have hH : ContDiffAt ℝ 2 H u := by
    dsimp [H]
    exact hT.comp u (by fun_prop)
  have hHderiv1 : deriv H u =
      deriv (qsTransform K h) (Real.exp (-u)) * (-Real.exp (-u)) := by
    simpa [H, iteratedDeriv_one] using
      (qsP1Aux_qs_p1_transform_log_comp_deriv1 (K := K) h hh u)
  have hHderiv2 : iteratedDeriv 2 H u =
      iteratedDeriv 2 (qsTransform K h) (Real.exp (-u)) * (Real.exp (-u)) ^ 2 +
        deriv (qsTransform K h) (Real.exp (-u)) * Real.exp (-u) := by
    simpa [H] using (qsP1Aux_qs_p1_transform_log_comp_deriv2 (K := K) h hh u)
  have hmul := qsP1Aux_qs_p1_iteratedDeriv_mul_two hE hH
  change iteratedDeriv 2 (E * H) u = _
  rw [hmul, qsP1Aux_qs_p1_expWeight_deriv2, qsP1Aux_qs_p1_expWeight_deriv1, hHderiv1, hHderiv2]

def qsP1Aux_qsP1LogTerm (c : ℝ) (j : ℕ) (h : ℝ → ℂ) (u : ℝ) : ℂ :=
  ((Real.exp (-c * u) : ℝ) : ℂ) *
    ((Real.exp (-u) : ℝ) : ℂ) ^ j *
      iteratedDeriv j (qsTransform K h) (Real.exp (-u))

theorem qsP1Aux_qs_p1_logTerm_integrable [IsTotallyComplex K]
    (h : ℝ → ℂ) (hh : IsQSWeight h) (c : ℝ) (hc : 0 < c)
    (j : ℕ) (A : ℕ) (hAc : c + (j : ℝ) < (A : ℝ)) :
    Integrable (qsP1Aux_qsP1LogTerm (K := K) c j h) := by
  let η : ℝ := c / 2
  let a : ℝ := (A : ℝ) - c - j
  obtain ⟨hTdiff, ⟨C, hC, hbound⟩⟩ :=
    qs_transform_bounds_P0 (K := K) h hh A j η (by dsimp [η]; linarith)
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < η := by dsimp [η]; linarith
  have hTjCont : ContinuousOn (iteratedDeriv j (qsTransform K h)) (Set.Ioi 0) := by
    have hwithin := hTdiff.continuousOn_iteratedDerivWithin
      (m := j) (by exact_mod_cast (show j ≤ (⊤ : ℕ∞) by simp)) (uniqueDiffOn_Ioi 0)
    apply hwithin.congr
    intro x hx
    symm
    have hTjAt : ContDiffAt ℝ (j : ℕ∞) (qsTransform K h) x :=
      (hTdiff.contDiffAt (isOpen_Ioi.mem_nhds hx)).of_le (by simp)
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioi 0)
      hTjAt hx
  have hargCont : Continuous (fun u : ℝ => Real.exp (-u)) := by fun_prop
  have hcompCont : Continuous
      (fun u : ℝ => iteratedDeriv j (qsTransform K h) (Real.exp (-u))) :=
    hTjCont.comp_continuous hargCont (fun u => Set.mem_Ioi.mpr (Real.exp_pos _))
  have hEcont : Continuous (fun u : ℝ => Real.exp (-c * u)) := by fun_prop
  have htermCont : Continuous (qsP1Aux_qsP1LogTerm (K := K) c j h) := by
    unfold qsP1Aux_qsP1LogTerm
    exact ((Complex.continuous_ofReal.comp hEcont).mul
      ((Complex.continuous_ofReal.comp hargCont).pow j)).mul hcompCont
  apply qsP1Aux_qs_p1_integrable_of_exponential_tails htermCont 0 0 a η C C
    (by norm_num) ha hb hC.le hC.le
  · intro u hu
    let x : ℝ := Real.exp (-u)
    have hx : 0 < x := by dsimp [x]; exact Real.exp_pos _
    have hlog : Real.log x = -u := by dsimp [x]; rw [Real.log_exp]
    have hxge : 1 ≤ x := by
      dsimp [x]
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hpow : x ^ j * x ^ (-(A : ℝ)) = Real.exp (((A : ℝ) - j) * u) := by
      calc
        x ^ j * x ^ (-(A : ℝ)) = x ^ ((j : ℝ)) * x ^ (-(A : ℝ)) := by
          rw [← Real.rpow_natCast]
        _ = x ^ ((j : ℝ) + (-(A : ℝ))) := by rw [← Real.rpow_add hx]
        _ = Real.exp (Real.log x * ((j : ℝ) - (A : ℝ))) := by
          rw [Real.rpow_def_of_pos hx]
          congr 1
        _ = Real.exp (((A : ℝ) - j) * u) := by rw [hlog]; congr 1 <;> ring
    have hnorm : ‖qsP1Aux_qsP1LogTerm (K := K) c j h u‖ =
        Real.exp (-c * u) * x ^ j *
          ‖iteratedDeriv j (qsTransform K h) x‖ := by
      unfold qsP1Aux_qsP1LogTerm
      rw [Complex.ofReal_exp, Complex.ofReal_exp, norm_mul, norm_mul,
        Complex.norm_exp_ofReal, norm_pow, Complex.norm_exp_ofReal]
    have hT := (hbound x hx).2 hxge
    calc
      ‖qsP1Aux_qsP1LogTerm (K := K) c j h u‖ =
          Real.exp (-c * u) * x ^ j * ‖iteratedDeriv j (qsTransform K h) x‖ := hnorm
      _ ≤ Real.exp (-c * u) * x ^ j * (C * x ^ (-(A : ℝ))) := by
        gcongr
      _ = C * Real.exp ((A - c - j) * u) := by
        calc
          _ = C * (Real.exp (-c * u) * (x ^ j * x ^ (-(A : ℝ)))) := by ring
          _ = C * (Real.exp (-c * u) * Real.exp (((A : ℝ) - j) * u)) := by rw [hpow]
          _ = C * Real.exp ((A - c - j) * u) := by
            rw [← Real.exp_add]
            congr 1
            congr 1
            ring
      _ ≤ C * Real.exp (a * u) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply Real.exp_le_exp.mpr
        dsimp [a]
        have hu : u ≤ 0 := le_of_lt hu
        nlinarith
  · intro u hu
    let x : ℝ := Real.exp (-u)
    have hx : 0 < x := by dsimp [x]; exact Real.exp_pos _
    have hlog : Real.log x = -u := by dsimp [x]; rw [Real.log_exp]
    have hxle : x ≤ 1 := by
      dsimp [x]
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hpow : x ^ j * x ^ (-(j : ℝ) - η) = Real.exp (η * u) := by
      calc
        x ^ j * x ^ (-(j : ℝ) - η) = x ^ ((j : ℝ)) * x ^ (-(j : ℝ) - η) := by
          rw [← Real.rpow_natCast]
        _ = x ^ ((j : ℝ) + (-(j : ℝ) - η)) := by rw [← Real.rpow_add hx]
        _ = x ^ (-η) := by congr 1 <;> ring
        _ = Real.exp (Real.log x * (-η)) := by rw [Real.rpow_def_of_pos hx]
        _ = Real.exp (η * u) := by rw [hlog]; congr 1 <;> ring
    have hnorm : ‖qsP1Aux_qsP1LogTerm (K := K) c j h u‖ =
        Real.exp (-c * u) * x ^ j *
          ‖iteratedDeriv j (qsTransform K h) x‖ := by
      unfold qsP1Aux_qsP1LogTerm
      rw [Complex.ofReal_exp, Complex.ofReal_exp, norm_mul, norm_mul,
        Complex.norm_exp_ofReal, norm_pow, Complex.norm_exp_ofReal]
    have hT := (hbound x hx).1 hxle
    calc
      ‖qsP1Aux_qsP1LogTerm (K := K) c j h u‖ =
          Real.exp (-c * u) * x ^ j * ‖iteratedDeriv j (qsTransform K h) x‖ := hnorm
      _ ≤ Real.exp (-c * u) * x ^ j * (C * x ^ (-(j : ℝ) - η)) := by
        gcongr
      _ = C * Real.exp (-c * u) * Real.exp (η * u) := by
        calc
          _ = C * (Real.exp (-c * u) * (x ^ j * x ^ (-(j : ℝ) - η))) := by ring
          _ = C * (Real.exp (-c * u) * Real.exp (η * u)) := by rw [hpow]
          _ = C * Real.exp (-c * u) * Real.exp (η * u) := by ring
      _ = C * Real.exp (-η * u) := by
        calc
          _ = C * (Real.exp (-c * u) * Real.exp (η * u)) := by ring
          _ = C * Real.exp ((-c + η) * u) := by
            rw [← Real.exp_add]
            congr 1
            congr 1
            ring
          _ = C * Real.exp (-η * u) := by
            congr 2
            dsimp [η]
            ring



end ArtinPrimitiveRoots.A2

end

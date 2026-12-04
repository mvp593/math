import ArtinPrimitiveRoots.Proofs.qs_p1_p.AnalyticPart006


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

theorem qsP1Aux_qs_p1_logTerm_uniform_majorant [IsTotallyComplex K]
    (h : ℝ → ℂ) (hh : IsQSWeight h) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (j A : ℕ) (hbAc : b + (j : ℝ) < (A : ℝ)) :
    ∃ G : ℝ → ℝ, Integrable G ∧ ∀ c ∈ Set.Icc a b, ∀ u : ℝ,
      ‖qsP1Aux_qsP1LogTerm (K := K) c j h u‖ ≤ G u := by
  let η : ℝ := a / 2
  let q : ℝ := (A : ℝ) - b - j
  let r : ℝ := a / 2
  obtain ⟨_, ⟨C, hC, hbound⟩⟩ :=
    qs_transform_bounds_P0 (K := K) h hh A j η (by dsimp [η]; linarith)
  have hq : 0 < q := by dsimp [q]; linarith
  have hr : 0 < r := by dsimp [r]; linarith
  let G : ℝ → ℝ := fun u => C * Real.exp (q * min u 0 - r * max u 0)
  have hGcont : Continuous G := by
    have hmin : Continuous (fun u : ℝ => min u 0) :=
      continuous_id.min continuous_const
    have hmax : Continuous (fun u : ℝ => max u 0) :=
      continuous_id.max continuous_const
    change Continuous (fun u : ℝ => C * Real.exp (q * min u 0 - r * max u 0))
    exact continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul hmin).sub (continuous_const.mul hmax)))
  have hG : Integrable G := by
    have hleftBase : IntegrableOn (fun u : ℝ => C * Real.exp (q * u)) (Set.Iic 0) := by
      have h := (integrableOn_exp_mul_Iic hq 0).const_mul C
      simpa [IntegrableOn, mul_comm] using h
    have hrightBase : IntegrableOn (fun u : ℝ => C * Real.exp (-r * u)) (Set.Ioi 0) := by
      have h := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0).const_mul C
      simpa [IntegrableOn, mul_comm] using h
    have hleft : IntegrableOn G (Set.Iic 0) := by
      apply hleftBase.congr_fun
      · intro u hu
        change u ≤ 0 at hu
        change C * Real.exp (q * u) =
          C * Real.exp (q * min u 0 - r * max u 0)
        rw [min_eq_left hu, max_eq_right hu]
        ring_nf
      · exact measurableSet_Iic
    have hright : IntegrableOn G (Set.Ioi 0) := by
      apply hrightBase.congr_fun
      · intro u hu
        change 0 < u at hu
        change C * Real.exp (-r * u) =
          C * Real.exp (q * min u 0 - r * max u 0)
        rw [min_eq_right hu.le, max_eq_left hu.le]
        ring_nf
      · exact measurableSet_Ioi
    have huniv : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := by
      ext u
      simp only [Set.mem_univ, true_iff, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
      exact le_or_gt u 0
    have hU : IntegrableOn G (Set.Iic 0 ∪ Set.Ioi 0) := by
      rw [integrableOn_union]
      exact ⟨hleft, hright⟩
    have hsub : (Set.univ : Set ℝ) ⊆ Set.Iic 0 ∪ Set.Ioi 0 := by
      intro u hu
      simp only [Set.mem_univ, true_iff, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
      exact le_or_gt u 0
    exact integrableOn_univ.mp (hU.mono_set hsub)
  refine ⟨G, hG, ?_⟩
  intro c hc u
  have hca : a ≤ c := hc.1
  have hcb : c ≤ b := hc.2
  let x : ℝ := Real.exp (-u)
  have hx : 0 < x := by dsimp [x]; exact Real.exp_pos _
  have hlog : Real.log x = -u := by dsimp [x]; rw [Real.log_exp]
  have hnorm : ‖qsP1Aux_qsP1LogTerm (K := K) c j h u‖ =
      Real.exp (-c * u) * x ^ j *
        ‖iteratedDeriv j (qsTransform K h) x‖ := by
    unfold qsP1Aux_qsP1LogTerm
    rw [Complex.ofReal_exp, Complex.ofReal_exp, norm_mul, norm_mul,
      Complex.norm_exp_ofReal, norm_pow, Complex.norm_exp_ofReal]
  by_cases hu : u ≤ 0
  · have hxge : 1 ≤ x := by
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
    have hT := (hbound x hx).2 hxge
    have hbase : ‖qsP1Aux_qsP1LogTerm (K := K) c j h u‖ ≤
        C * Real.exp (((A : ℝ) - c - j) * u) := by
      rw [hnorm]
      calc
        Real.exp (-c * u) * x ^ j *
            ‖iteratedDeriv j (qsTransform K h) x‖ ≤
            Real.exp (-c * u) * x ^ j * (C * x ^ (-(A : ℝ))) := by
          gcongr
        _ = C * Real.exp (((A : ℝ) - c - j) * u) := by
          calc
            _ = C * (Real.exp (-c * u) * (x ^ j * x ^ (-(A : ℝ)))) := by ring
            _ = C * (Real.exp (-c * u) * Real.exp (((A : ℝ) - j) * u)) := by rw [hpow]
            _ = C * Real.exp (((A : ℝ) - c - j) * u) := by
              rw [← Real.exp_add]
              congr 1
              congr 1
              ring
    have hcoef : q ≤ (A : ℝ) - c - j := by dsimp [q]; linarith
    have hexp : Real.exp (((A : ℝ) - c - j) * u) ≤ Real.exp (q * u) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hcoef hu)
    have hGform : G u = C * Real.exp (q * u) := by
      simp [G, min_eq_left hu, max_eq_right hu]
    calc
      _ ≤ C * Real.exp (((A : ℝ) - c - j) * u) := hbase
      _ ≤ C * Real.exp (q * u) := mul_le_mul_of_nonneg_left hexp hC.le
      _ = G u := hGform.symm
  · have hu' : 0 < u := lt_of_not_ge hu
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
    have hT := (hbound x hx).1 hxle
    have hbase : ‖qsP1Aux_qsP1LogTerm (K := K) c j h u‖ ≤
        C * Real.exp ((-c + η) * u) := by
      rw [hnorm]
      calc
        Real.exp (-c * u) * x ^ j *
            ‖iteratedDeriv j (qsTransform K h) x‖ ≤
            Real.exp (-c * u) * x ^ j * (C * x ^ (-(j : ℝ) - η)) := by
          gcongr
        _ = C * Real.exp ((-c + η) * u) := by
          calc
            _ = C * (Real.exp (-c * u) * (x ^ j * x ^ (-(j : ℝ) - η))) := by ring
            _ = C * (Real.exp (-c * u) * Real.exp (η * u)) := by rw [hpow]
            _ = C * Real.exp ((-c + η) * u) := by
              rw [← Real.exp_add]
              congr 1
              congr 1
              ring
    have hcoef : -c + η ≤ -r := by dsimp [η, r]; linarith
    have hexp : Real.exp ((-c + η) * u) ≤ Real.exp (-r * u) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcoef hu'.le)
    have hGform : G u = C * Real.exp (-r * u) := by
      simp [G, min_eq_right hu'.le, max_eq_left hu'.le]
    calc
      _ ≤ C * Real.exp ((-c + η) * u) := hbase
      _ ≤ C * Real.exp (-r * u) := mul_le_mul_of_nonneg_left hexp hC.le
      _ = G u := hGform.symm

theorem qsP1Aux_qs_p1_logKernelLine_iteratedDeriv_integrable [IsTotallyComplex K]
    (h : ℝ → ℂ) (hh : IsQSWeight h) (c : ℝ) (hc : 0 < c)
    (A : ℕ) (hAc : c + 2 < (A : ℝ)) (j : ℕ) (hj : j ≤ 2) :
    Integrable (fun u : ℝ => iteratedDeriv j (qsP1Aux_qsP1LogKernelLine (K := K) c h) u) := by
  have hAc0 : c + (0 : ℝ) < (A : ℝ) := by
    calc
      c + 0 < c + 2 := by norm_num
      _ < (A : ℝ) := hAc
  have hAc1 : c + (1 : ℝ) < (A : ℝ) := by
    calc
      c + 1 < c + 2 := by norm_num
      _ < (A : ℝ) := hAc
  have hterm0 := qsP1Aux_qs_p1_logTerm_integrable (K := K) h hh c hc 0 A (by simpa using hAc0)
  have hterm1 := qsP1Aux_qs_p1_logTerm_integrable (K := K) h hh c hc 1 A (by simpa using hAc1)
  have hterm2 := qsP1Aux_qs_p1_logTerm_integrable (K := K) h hh c hc 2 A hAc
  interval_cases j
  · have hEq : (fun u : ℝ => iteratedDeriv 0 (qsP1Aux_qsP1LogKernelLine (K := K) c h) u) =
        qsP1Aux_qsP1LogTerm (K := K) c 0 h := by
      funext u
      simp [qsP1Aux_qsP1LogKernelLine, qsP1Aux_qsP1LogTerm, iteratedDeriv_zero]
    rw [hEq]
    exact hterm0
  · have hEq : (fun u : ℝ => iteratedDeriv 1 (qsP1Aux_qsP1LogKernelLine (K := K) c h) u) =
        fun u => (-c : ℂ) * qsP1Aux_qsP1LogTerm (K := K) c 0 h u -
          qsP1Aux_qsP1LogTerm (K := K) c 1 h u := by
      funext u
      rw [qsP1Aux_qs_p1_logKernelLine_deriv1 (K := K) c h hh u]
      simp [qsP1Aux_qsP1LogTerm, iteratedDeriv_zero, Complex.ofReal_mul, Complex.ofReal_neg]
      ring
    rw [hEq]
    exact (hterm0.const_mul (-c : ℂ)).sub hterm1
  · have hEq : (fun u : ℝ => iteratedDeriv 2 (qsP1Aux_qsP1LogKernelLine (K := K) c h) u) =
        fun u => (c ^ 2 : ℂ) * qsP1Aux_qsP1LogTerm (K := K) c 0 h u +
          ((2 * c + 1 : ℝ) : ℂ) * qsP1Aux_qsP1LogTerm (K := K) c 1 h u +
            qsP1Aux_qsP1LogTerm (K := K) c 2 h u := by
      funext u
      rw [qsP1Aux_qs_p1_logKernelLine_deriv2 (K := K) c h hh u]
      simp [qsP1Aux_qsP1LogTerm, iteratedDeriv_zero, Complex.ofReal_mul, Complex.ofReal_neg]
      ring
    rw [hEq]
    exact ((hterm0.const_mul (c ^ 2 : ℂ)).add
      (hterm1.const_mul ((2 * c + 1 : ℝ) : ℂ))).add hterm2



end ArtinPrimitiveRoots.A2

end

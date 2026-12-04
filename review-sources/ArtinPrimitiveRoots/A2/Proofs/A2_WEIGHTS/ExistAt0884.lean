import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0031

open NumberField IsDedekindDomain MeasureTheory
open Filter
open ArtinPrimitiveRoots A1 A2
open LineDeriv
open scoped FourierTransform RealInnerProductSpace
open scoped Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ArtinPrimitiveRoots.Proofs.a2_weights_p

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}
variable {D : FieldData F} {S : SData F CE condη}
variable {μ : ∀ v : FinPlace F, Theta.LocHaar v}
variable {A : AddCharData F}

private noncomputable local instance instMeasurableFS (S : SData F CE condη) :
    MeasurableSpace S.FS := borel S.FS

private local instance instBorelFS (S : SData F CE condη) : BorelSpace S.FS := ⟨rfl⟩

theorem pReCoeff_temperate :
    (fun z : ℂ => (z.re : ℂ)).HasTemperateGrowth := by
  fun_prop

theorem pImCoeff_temperate :
    (fun z : ℂ => (z.im : ℂ)).HasTemperateGrowth := by
  fun_prop

def pEulerSchwartz (f : SchwartzMap ℂ ℂ) : SchwartzMap ℂ ℂ :=
  (1 / 2 : ℂ) •
    (SchwartzMap.smulLeftCLM ℂ (fun z : ℂ => (z.re : ℂ)) (∂_{(1 : ℂ)} f) +
      SchwartzMap.smulLeftCLM ℂ (fun z : ℂ => (z.im : ℂ)) (∂_{Complex.I} f))

theorem pEulerSchwartz_apply (f : SchwartzMap ℂ ℂ) (z : ℂ) :
    pEulerSchwartz f z = (1 / 2 : ℂ) * fderiv ℝ f z z := by
  have hz : (z.re : ℝ) • (1 : ℂ) + z.im • Complex.I = z := by
    apply Complex.ext <;> simp
  change (1 / 2 : ℂ) *
      (SchwartzMap.smulLeftCLM ℂ (fun z => (z.re : ℂ)) (∂_{(1 : ℂ)} f) z +
        SchwartzMap.smulLeftCLM ℂ (fun z => (z.im : ℂ)) (∂_{Complex.I} f) z) = _
  rw [SchwartzMap.smulLeftCLM_apply_apply pReCoeff_temperate,
    SchwartzMap.smulLeftCLM_apply_apply pImCoeff_temperate,
    SchwartzMap.lineDerivOp_apply_eq_fderiv (1 : ℂ) f z,
    SchwartzMap.lineDerivOp_apply_eq_fderiv Complex.I f z]
  have hlin : fderiv ℝ f z z =
      z.re • fderiv ℝ f z 1 + z.im • fderiv ℝ f z Complex.I := by
    calc
      fderiv ℝ f z z =
          fderiv ℝ f z ((z.re : ℝ) • (1 : ℂ) + z.im • Complex.I) := by rw [hz]
      _ = _ := by rw [map_add, map_smul, map_smul]
  rw [hlin]
  change (1 / 2 : ℂ) * ((z.re : ℂ) * fderiv ℝ f z 1 +
      (z.im : ℂ) * fderiv ℝ f z Complex.I) = _
  rw [Complex.real_smul, Complex.real_smul]

def pRadialIter : ℕ → SchwartzMap ℂ ℂ → SchwartzMap ℂ ℂ
  | 0, f => f
  | n + 1, f => pEulerSchwartz (pRadialIter n f)

theorem pHasDeriv_expHalf (t : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.exp (u / 2) : ℂ))
      ((Real.exp (t / 2) / 2 : ℝ) : ℂ) t := by
  have hdiv : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) t := by
    convert (hasDerivAt_id t).div_const 2 using 1 <;> simp
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (u / 2))
      (Real.exp (t / 2) / 2) t := by
    convert (Real.hasDerivAt_exp (t / 2)).comp t hdiv using 1
    · funext u
      simp only [Function.comp_apply]
    · ring
  exact hexp.ofReal_comp

theorem pEulerChain (f : SchwartzMap ℂ ℂ) (z : ℂ) (t : ℝ) :
    deriv (fun u : ℝ => f ((Real.exp (u / 2) : ℂ) * z)) t =
      pEulerSchwartz f ((Real.exp (t / 2) : ℂ) * z) := by
  let y : ℂ := (Real.exp (t / 2) : ℂ) * z
  have hφ := (pHasDeriv_expHalf t).mul_const z
  have hf : HasFDerivAt (fun w : ℂ => f w) (fderiv ℝ f y) y :=
    f.differentiableAt.hasFDerivAt
  have hcomp := hf.comp t hφ.hasFDerivAt
  have hchain : deriv (fun u : ℝ => f ((Real.exp (u / 2) : ℂ) * z)) t =
      fderiv ℝ f y (((Real.exp (t / 2) / 2 : ℝ) : ℂ) * z) := by
    simpa [y, Function.comp_def] using hcomp.hasDerivAt.deriv
  rw [hchain, pEulerSchwartz_apply]
  have hdir : (((Real.exp (t / 2) / 2 : ℝ) : ℂ) * z) = (1 / 2 : ℝ) • y := by
    dsimp [y]
    push_cast
    ring
  rw [hdir, map_smul]
  change ((1 / 2 : ℝ) : ℂ) * fderiv ℝ f y y =
      (1 / 2 : ℂ) * fderiv ℝ f y y
  push_cast
  ring

theorem pIteratedDerivRadial (f : SchwartzMap ℂ ℂ) (n : ℕ) (z : ℂ) (t : ℝ) :
    iteratedDeriv n (fun u : ℝ => f ((Real.exp (u / 2) : ℂ) * z)) t =
      pRadialIter n f ((Real.exp (t / 2) : ℂ) * z) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv n (fun u : ℝ => f ((Real.exp (u / 2) : ℂ) * z)) =
          fun u => pRadialIter n f ((Real.exp (u / 2) : ℂ) * z) := by
        funext u
        exact ih u
      rw [hfun]
      simpa [pRadialIter] using pEulerChain (pRadialIter n f) z t

theorem pNormDerivEqRadialIter (f : SchwartzMap ℂ ℂ) (n : ℕ) (z : ℂ) :
    A1.normDeriv n f z = pRadialIter n f z := by
  unfold A1.normDeriv
  have h := pIteratedDerivRadial f n z 0
  simpa [Complex.exp_zero] using h


end ArtinPrimitiveRoots.Proofs.a2_weights_p

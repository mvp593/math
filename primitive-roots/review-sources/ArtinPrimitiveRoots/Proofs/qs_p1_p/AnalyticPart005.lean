import ArtinPrimitiveRoots.Proofs.qs_p1_p.AnalyticPart004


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

theorem qsP1Aux_qs_p1_prefactor_differentiableAt [IsTotallyComplex K]
    {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (Hecke.dedekindPrefactor K) s := by
  let d : ℂ := ((|(NumberField.discr K : ℝ)| : ℝ) : ℂ)
  have hd : d ≠ 0 := by
    dsimp [d]
    apply Complex.ofReal_ne_zero.mpr
    apply abs_ne_zero.mpr
    exact_mod_cast NumberField.discr_ne_zero K
  have hpow : DifferentiableAt ℂ (fun z : ℂ => d ^ (z / 2)) s :=
    (differentiableAt_id.div_const (2 : ℂ)).const_cpow (Or.inl hd)
  have hGamma : DifferentiableAt ℂ Complex.Gamma s := by
    apply Complex.differentiableAt_Gamma
    intro n hn
    have hre := congrArg Complex.re hn
    have hneg : ((-(n : ℂ)).re) ≤ 0 := by simp
    rw [hre] at hs
    linarith
  have hcpow : DifferentiableAt ℂ (fun z : ℂ => (2 * Real.pi : ℂ) ^ (-z)) s := by
    apply (differentiableAt_id.neg.const_cpow ?_)
    left
    exact mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hGammaC : DifferentiableAt ℂ (fun z : ℂ => Complex.Gammaℂ z) s := by
    have h := (hcpow.mul hGamma).const_mul (2 : ℂ)
    simpa [Complex.Gammaℂ_def, mul_assoc] using h
  have hEq : (fun z : ℂ => Hecke.dedekindPrefactor K z) =
      fun z : ℂ => d ^ (z / 2) * (Complex.Gammaℂ z) ^
        NumberField.InfinitePlace.nrComplexPlaces K := by
    funext z
    simp [d, Hecke.dedekindPrefactor, IsTotallyComplex.nrRealPlaces_eq_zero]
  change DifferentiableAt ℂ (fun z : ℂ => Hecke.dedekindPrefactor K z) s
  rw [hEq]
  exact hpow.mul (hGammaC.pow _)

theorem qsP1Aux_qs_p1_gammaRatio_differentiableAt [IsTotallyComplex K]
    {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (qsGammaRatio K) s := by
  have hnum := qsP1Aux_qs_p1_prefactor_differentiableAt (K := K) hs
  have hinv := qsP1Aux_qs_p1_prefactor_inv_differentiable (K := K)
  have hden : DifferentiableAt ℂ
      (fun z : ℂ => (Hecke.dedekindPrefactor K (1 - z))⁻¹) s :=
    hinv.differentiableAt.comp s (by fun_prop)
  change DifferentiableAt ℂ
    (fun z : ℂ => Hecke.dedekindPrefactor K z *
      (Hecke.dedekindPrefactor K (1 - z))⁻¹) s
  exact hnum.mul hden

theorem qsP1Aux_qs_p1_iteratedDeriv_mul_one {W V : ℝ → ℂ} {u : ℝ}
    (hW : ContDiffAt ℝ ((2 : ℕ∞) : WithTop ℕ∞) W u)
    (hV : ContDiffAt ℝ ((2 : ℕ∞) : WithTop ℕ∞) V u) :
    iteratedDeriv 1 (W * V) u = deriv W u * V u + W u * deriv V u := by
  simp only [iteratedDeriv_one]
  exact deriv_mul (hW.differentiableAt (by norm_num)) (hV.differentiableAt (by norm_num))

theorem qsP1Aux_qs_p1_iteratedDeriv_mul_two {W V : ℝ → ℂ} {u : ℝ}
    (hW : ContDiffAt ℝ ((2 : ℕ∞) : WithTop ℕ∞) W u)
    (hV : ContDiffAt ℝ ((2 : ℕ∞) : WithTop ℕ∞) V u) :
    iteratedDeriv 2 (W * V) u = iteratedDeriv 2 W u * V u +
      2 * deriv W u * deriv V u + W u * iteratedDeriv 2 V u := by
  have h := iteratedDeriv_mul hW hV
  have h' : iteratedDeriv 2 (W * V) u =
      ∑ i ∈ Finset.range 3, (Nat.choose 2 i : ℂ) * iteratedDeriv i W u *
        iteratedDeriv (2 - i) V u := by
    simpa only [show 2 + 1 = 3 by norm_num] using h
  rw [h']
  norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one]
  ring

theorem qsP1Aux_qs_p1_transform_log_comp_deriv1 [IsTotallyComplex K]
    (h : ℝ → ℂ) (hh : IsQSWeight h) (u : ℝ) :
    iteratedDeriv 1 (fun v : ℝ => qsTransform K h (Real.exp (-v))) u =
      deriv (qsTransform K h) (Real.exp (-u)) * (-Real.exp (-u)) := by
  obtain ⟨hTdiff, _⟩ := qs_transform_bounds_P0 (K := K) h hh 1 0 1 (by norm_num)
  let T : ℝ → ℂ := qsTransform K h
  let φ : ℝ → ℝ := fun v => Real.exp (-v)
  have hφ : DifferentiableAt ℝ φ u := by fun_prop
  have hTdiff' : ContDiffOn ℝ 2 T (Set.Ioi 0) := by
    change ContDiffOn ℝ 2 (qsTransform K h) (Set.Ioi 0)
    exact hTdiff.of_le (by norm_num)
  have hTu : ContDiffAt ℝ 2 T (φ u) := by
    exact hTdiff'.contDiffAt (isOpen_Ioi.mem_nhds (Real.exp_pos _))
  have hφder : deriv φ u = -Real.exp (-u) := by
    have h := congrFun (iteratedDeriv_exp_const_mul 1 (-1 : ℝ)) u
    simpa [φ, iteratedDeriv_one, mul_comm] using h
  change iteratedDeriv 1 (fun v : ℝ => T (φ v)) u =
    deriv T (Real.exp (-u)) * (-Real.exp (-u))
  rw [iteratedDeriv_one]
  have hcompD : HasDerivAt (fun v : ℝ => T (φ v))
      (deriv φ u • deriv T (φ u)) u :=
    (hTu.differentiableAt (by norm_num)).hasDerivAt.scomp u hφ.hasDerivAt
  have hcompD' : HasDerivAt (fun v : ℝ => T (φ v))
      (deriv T (φ u) * deriv φ u) u := by
    simpa [smul_eq_mul, mul_comm] using hcompD
  have hfinal := hcompD'.deriv
  rw [show φ u = Real.exp (-u) by rfl, hφder] at hfinal
  simpa [Complex.ofReal_neg, mul_comm] using hfinal

theorem qsP1Aux_qs_p1_transform_log_comp_deriv2 [IsTotallyComplex K]
    (h : ℝ → ℂ) (hh : IsQSWeight h) (u : ℝ) :
    iteratedDeriv 2 (fun v : ℝ => qsTransform K h (Real.exp (-v))) u =
      iteratedDeriv 2 (qsTransform K h) (Real.exp (-u)) * (Real.exp (-u)) ^ 2 +
        deriv (qsTransform K h) (Real.exp (-u)) * Real.exp (-u) := by
  obtain ⟨hTdiff, _⟩ := qs_transform_bounds_P0 (K := K) h hh 1 0 1 (by norm_num)
  let T : ℝ → ℂ := qsTransform K h
  let φ : ℝ → ℝ := fun v => Real.exp (-v)
  have hφAt : ContDiffAt ℝ 2 φ u := by fun_prop
  have hTdiff' : ContDiffOn ℝ 2 T (Set.Ioi 0) := by
    change ContDiffOn ℝ 2 (qsTransform K h) (Set.Ioi 0)
    exact hTdiff.of_le (by norm_num)
  have hTu : ContDiffAt ℝ 2 T (φ u) := by
    exact hTdiff'.contDiffAt (isOpen_Ioi.mem_nhds (Real.exp_pos _))
  have hφder : deriv φ u = -Real.exp (-u) := by
    have h := congrFun (iteratedDeriv_exp_const_mul 1 (-1 : ℝ)) u
    simpa [φ, iteratedDeriv_one, mul_comm] using h
  have hφder2 : iteratedDeriv 2 φ u = Real.exp (-u) := by
    have h := congrFun (iteratedDeriv_exp_const_mul 2 (-1 : ℝ)) u
    simpa [φ, mul_comm, pow_two] using h
  have hTderAt : ContDiffAt ℝ 1 (deriv T) (φ u) :=
    hTu.derivWithin (by norm_num)
  let φ' : ℝ → ℝ := deriv (𝕜 := ℝ) φ
  let A : ℝ → ℂ := fun v => deriv T (φ v)
  let B : ℝ → ℂ := fun v => (φ' v : ℂ)
  have hACont : ContDiffAt ℝ 1 A u := by
    change ContDiffAt ℝ 1 (fun v => deriv T (φ v)) u
    exact hTderAt.comp u (hφAt.of_le (by norm_num))
  have hBCont : ContDiffAt ℝ 1 B u := by
    change ContDiffAt ℝ 1 (fun v => Complex.ofReal (deriv φ v)) u
    exact Complex.ofRealCLM.contDiff.comp_contDiffAt u (hφAt.derivWithin (by norm_num))
  have hA : DifferentiableAt ℝ A u := hACont.differentiableAt (by norm_num)
  have hB : DifferentiableAt ℝ B u := hBCont.differentiableAt (by norm_num)
  have hVder : deriv (fun v : ℝ => T (φ v)) = fun v => A v * B v := by
    funext v
    have hTv : ContDiffAt ℝ 2 T (φ v) :=
      hTdiff'.contDiffAt (isOpen_Ioi.mem_nhds (Real.exp_pos _))
    have hφv : DifferentiableAt ℝ φ v := by fun_prop
    have hcompV : HasDerivAt (fun w : ℝ => T (φ w))
        (deriv φ v • deriv T (φ v)) v :=
      (hTv.differentiableAt (by norm_num)).hasDerivAt.scomp v hφv.hasDerivAt
    have hcompV' : HasDerivAt (fun w : ℝ => T (φ w))
        (deriv T (φ v) * deriv φ v) v := by
      simpa [smul_eq_mul, mul_comm] using hcompV
    change deriv (fun w : ℝ => T (φ w)) v = _
    simpa [A, B] using hcompV'.deriv
  have hAder : deriv A u = iteratedDeriv 2 T (φ u) * deriv φ u := by
    have hcompA : HasDerivAt (fun v : ℝ => deriv T (φ v))
        (deriv φ u • deriv (deriv T) (φ u)) u :=
      (hTderAt.differentiableAt (by norm_num)).hasDerivAt.scomp u
        (hφAt.differentiableAt (by norm_num)).hasDerivAt
    have hEq := hcompA.deriv
    simpa [A, iteratedDeriv_succ, iteratedDeriv_one, smul_eq_mul, mul_comm] using hEq
  have hφderAt : ContDiffAt ℝ 1 φ' u := by
    simpa [φ'] using hφAt.derivWithin (by norm_num)
  have hBder : deriv (𝕜 := ℝ) B u = (Real.exp (-u) : ℂ) := by
    have hphiSecond : deriv (𝕜 := ℝ) φ' u = Real.exp (-u) := by
      simpa [φ', iteratedDeriv_succ, iteratedDeriv_one] using hφder2
    have hcast : HasDerivAt (fun v : ℝ => (φ' v : ℂ))
        ((deriv (𝕜 := ℝ) φ' u : ℝ) : ℂ) u :=
      HasDerivAt.ofReal_comp ((hφderAt.differentiableAt (by norm_num)).hasDerivAt)
    have hEq : deriv (𝕜 := ℝ) B u = (Real.exp (-u) : ℂ) := by
      change deriv (fun v : ℝ => (φ' v : ℂ)) u = _
      rw [hcast.deriv, hphiSecond]
    exact hEq
  have hVsecond : deriv (𝕜 := ℝ) (deriv (𝕜 := ℝ) (fun v : ℝ => T (φ v))) u =
      deriv A u * B u + A u * deriv B u := by
    calc
      deriv (𝕜 := ℝ) (deriv (𝕜 := ℝ) (fun v : ℝ => T (φ v))) u =
          deriv (𝕜 := ℝ) (fun v : ℝ => A v * B v) u := by
        rw [hVder]
      _ = deriv A u * B u + A u * deriv B u := deriv_mul hA hB
  calc
    iteratedDeriv 2 (fun v : ℝ => T (φ v)) u =
        deriv (𝕜 := ℝ) (deriv (𝕜 := ℝ) (fun v : ℝ => T (φ v))) u := by
          simp [iteratedDeriv_succ, iteratedDeriv_one]
    _ = deriv A u * B u + A u * deriv B u := hVsecond
    _ = iteratedDeriv 2 T (Real.exp (-u)) * (Real.exp (-u)) ^ 2 +
        deriv T (Real.exp (-u)) * Real.exp (-u) := by
          rw [hAder, hBder]
          dsimp [A, B]
          rw [show φ u = Real.exp (-u) by rfl, hφder]
          rw [show φ' u = -Real.exp (-u) by simpa [φ'] using hφder]
          simp only [Complex.ofReal_neg]
          ring_nf



end ArtinPrimitiveRoots.A2

end

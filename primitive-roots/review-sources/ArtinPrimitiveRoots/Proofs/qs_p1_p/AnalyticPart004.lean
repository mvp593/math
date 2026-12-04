import ArtinPrimitiveRoots.Proofs.qs_p1_p.AnalyticPart003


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

theorem qsP1Aux_qs_p1_completedFactor_ne_zero [IsTotallyComplex K]
    (f : Ideal (𝓞 K)) (hf0 : f ≠ ⊥) {s : ℂ} (hs : 0 < s.re) :
    qsP1CompletedFactor f s ≠ 0 := by
  have hN : Ideal.absNorm f ≠ 0 := by
    intro h
    exact hf0 (Ideal.absNorm_eq_zero_iff.mp h)
  have hd : ((Ideal.absNorm f : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact_mod_cast hN
  have hpow : ((Ideal.absNorm f : ℝ) : ℂ) ^ (s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hd)
  have hdisc : ((|(NumberField.discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact abs_ne_zero.mpr (by exact_mod_cast NumberField.discr_ne_zero K)
  have hdiscPow : ((|(NumberField.discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hdisc)
  have hbase : (2 * Real.pi : ℂ) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hgammaPow : (2 * Real.pi : ℂ) ^ (-s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hbase)
  have hgamma : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have hGammaC : Complex.Gammaℂ s ≠ 0 := by
    rw [Complex.Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hgammaPow) hgamma
  have hprefactor : Hecke.dedekindPrefactor K s ≠ 0 := by
    rw [Hecke.dedekindPrefactor, IsTotallyComplex.nrRealPlaces_eq_zero]
    simp only [pow_zero, one_mul]
    exact mul_ne_zero hdiscPow (pow_ne_zero _ hGammaC)
  exact mul_ne_zero hpow hprefactor

/-- Dividing the completed root-number witness gives an entire continuation of the raw Hecke
Dirichlet series, with the induced functional equation on `0 < Re s < 1`. -/
theorem qs_p1_Lcont_of_root_number [IsTotallyComplex K]
    (χ : ArtinPrimitiveRoots.A1.HeckeChar K) (f : Ideal (𝓞 K))
    (hf : IsPrimitiveConductor χ f) (hsq : χ ^ 2 = 1) (hne : χ ≠ 1)
    (hinf : ∀ w : InfinitePlace K, ∀ u : w.Completionˣ, χ.locInf w u = 1) :
    ∃ Λ Lc : ℂ → ℂ, Differentiable ℂ Λ ∧ Differentiable ℂ Lc ∧
      (∀ s : ℂ, 1 < s.re → Lc s = heckeLSeries χ s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 →
        Lc s = (qsP1CompletedFactor f s)⁻¹ *
          qsP1CompletedFactor f (1 - s) * Lc (1 - s)) := by
  obtain ⟨Λ, hΛdiff, hΛseries, hΛFE, _⟩ :=
    qs_quadratic_FE_root_one χ f hf hsq hne hinf
  let Lc : ℂ → ℂ := qsP1LContinuation f Λ
  have hLdiff : Differentiable ℂ Lc := by
    change Differentiable ℂ (fun s : ℂ =>
      (qsP1CompletedFactor f s)⁻¹ * Λ s)
    exact (qsP1Aux_qs_p1_completedFactor_inv_differentiable (K := K) f hf.1).mul hΛdiff
  refine ⟨Λ, Lc, hΛdiff, hLdiff, ?_, ?_⟩
  · intro s hs
    have hQ : qsP1CompletedFactor f s ≠ 0 :=
      qsP1Aux_qs_p1_completedFactor_ne_zero (K := K) f hf.1 (by linarith)
    have hΛ : Λ s = qsP1CompletedFactor f s * heckeLSeries χ s := by
      simpa [qsP1CompletedFactor] using hΛseries s hs
    calc
      Lc s = (qsP1CompletedFactor f s)⁻¹ * Λ s := rfl
      _ = (qsP1CompletedFactor f s)⁻¹ *
          (qsP1CompletedFactor f s * heckeLSeries χ s) := by rw [hΛ]
      _ = heckeLSeries χ s := by simp [hQ, mul_assoc]
  · intro s hs0 hs1
    have hs' : 0 < (1 - s).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have hQs : qsP1CompletedFactor f s ≠ 0 :=
      qsP1Aux_qs_p1_completedFactor_ne_zero (K := K) f hf.1 hs0
    have hQ1 : qsP1CompletedFactor f (1 - s) ≠ 0 :=
      qsP1Aux_qs_p1_completedFactor_ne_zero (K := K) f hf.1 hs'
    have hQmul : qsP1CompletedFactor f (1 - s) * Lc (1 - s) = Λ (1 - s) := by
      calc
        qsP1CompletedFactor f (1 - s) * Lc (1 - s) =
            qsP1CompletedFactor f (1 - s) *
              ((qsP1CompletedFactor f (1 - s))⁻¹ * Λ (1 - s)) := rfl
        _ = Λ (1 - s) := by simp [hQ1, mul_assoc]
    calc
      Lc s = (qsP1CompletedFactor f s)⁻¹ * Λ s := rfl
      _ = (qsP1CompletedFactor f s)⁻¹ * Λ (1 - s) := by rw [← hΛFE s]
      _ = (qsP1CompletedFactor f s)⁻¹ *
          (qsP1CompletedFactor f (1 - s) * Lc (1 - s)) := by rw [← hQmul]
      _ = (qsP1CompletedFactor f s)⁻¹ *
          qsP1CompletedFactor f (1 - s) * Lc (1 - s) := by ring

theorem qsP1Aux_qs_p1_root_number_convexity_data [IsTotallyComplex K]
    (χ : ArtinPrimitiveRoots.A1.HeckeChar K) (f : Ideal (𝓞 K))
    (hf : IsPrimitiveConductor χ f) (hsq : χ ^ 2 = 1) (hne : χ ≠ 1)
    (hinf : ∀ w : InfinitePlace K, ∀ u : w.Completionˣ, χ.locInf w u = 1) :
    ∃ Λ Lc : ℂ → ℂ, Differentiable ℂ Λ ∧ Differentiable ℂ Lc ∧
      (∀ s : ℂ, 1 < s.re → Lc s = heckeLSeries χ s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 →
        Lc s = (qsP1CompletedFactor f s)⁻¹ *
          qsP1CompletedFactor f (1 - s) * Lc (1 - s)) ∧
      ∃ C α : ℝ, 0 ≤ C ∧ 0 ≤ α ∧
        ∀ s : ℂ, 3 / 1000 ≤ s.re → s.re ≤ 4 →
          ‖Lc s‖ ≤ C * (2 + |s.im|) ^ α := by
  obtain ⟨Λ, Lc, hΛdiff, hLcdiff, hAgree, hFE⟩ :=
    qs_p1_Lcont_of_root_number χ f hf hsq hne hinf
  obtain ⟨A, hA, hconvexity⟩ := ArtinPrimitiveRoots.A2.zf_convexity (F := K)
  obtain ⟨C, hC, hbound⟩ := hconvexity 1 (by norm_num)
  have hfin : IsOfFinOrder χ :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, hsq⟩
  have hLbound := hbound χ hfin hne f hf Lc ⟨hLcdiff, hAgree⟩
  have hfN : 0 ≤ (Ideal.absNorm f : ℝ) := by positivity
  let C' : ℝ := C * Real.rpow (Ideal.absNorm f : ℝ) (1 / 2 + 1)
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  refine ⟨Λ, Lc, hΛdiff, hLcdiff, hAgree, hFE, C', A, hC', hA.le, ?_⟩
  intro s hs₀ hs₁
  have h := hLbound.1 s hs₀ hs₁
  simpa [C', Real.rpow_natCast] using h

theorem qsP1Aux_qs_p1_midpoint_integrand_identity [IsTotallyComplex K]
    (χ : ArtinPrimitiveRoots.A1.HeckeChar K) (f : Ideal (𝓞 K))
    (hf : IsPrimitiveConductor χ f) (h : ℝ → ℂ) (hh : IsQSWeight h)
    (X : ℝ) (hX : 0 < X) (Lc : ℂ → ℂ)
    (hFE : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      Lc s = (qsP1CompletedFactor f s)⁻¹ *
        qsP1CompletedFactor f (1 - s) * Lc (1 - s))
    (s : ℂ) (hs : s.re = 1 / 2) :
    (X : ℂ) ^ s * Lc s * mellin h s =
      ((X / Real.sqrt (Ideal.absNorm f : ℝ) : ℝ) : ℂ) *
        (((X / (Ideal.absNorm f : ℝ) : ℝ) : ℂ) ^ (-(1 - s)) *
          Lc (1 - s) * mellin (qsTransform K h) (1 - s)) := by
  have hf0 : f ≠ ⊥ := hf.1
  have hN0 : Ideal.absNorm f ≠ 0 := by
    intro hN
    exact hf0 (Ideal.absNorm_eq_zero_iff.mp hN)
  have hN : 0 < (Ideal.absNorm f : ℝ) := Nat.cast_pos.mpr (Nat.pos_iff_ne_zero.mpr hN0)
  let nC : ℂ := ((Ideal.absNorm f : ℝ) : ℂ)
  have hnC : nC ≠ 0 := by
    dsimp [nC]
    exact Complex.ofReal_ne_zero.mpr hN.ne'
  let u : ℂ := 1 - s
  have hu0 : 0 < u.re := by
    have huRe : u.re = 1 - s.re := by simp [u]
    rw [huRe, hs]
    norm_num
  have hu1 : u.re < 1 := by
    have huRe : u.re = 1 - s.re := by simp [u]
    rw [huRe, hs]
    norm_num
  have hQratio :
      (qsP1CompletedFactor f s)⁻¹ * qsP1CompletedFactor f (1 - s) =
        nC ^ ((1 / 2 : ℂ) - s) * qsGammaRatio K u := by
    have hpow : (nC ^ (s / 2))⁻¹ * nC ^ ((1 - s) / 2) =
        nC ^ ((1 / 2 : ℂ) - s) := by
      rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ hnC]
      change nC ^ (-(s / 2) + (1 - s) / 2) = nC ^ ((1 / 2 : ℂ) - s)
      congr 1
      ring
    have hG : (Hecke.dedekindPrefactor K s)⁻¹ *
        Hecke.dedekindPrefactor K (1 - s) = qsGammaRatio K u := by
      unfold qsGammaRatio
      dsimp [u]
      rw [show 1 - (1 - s) = s by ring, div_eq_mul_inv]
      ring
    change ((nC ^ (s / 2) * Hecke.dedekindPrefactor K s)⁻¹ *
      (nC ^ ((1 - s) / 2) * Hecke.dedekindPrefactor K (1 - s))) =
        nC ^ ((1 / 2 : ℂ) - s) * qsGammaRatio K u
    calc
      _ = ((nC ^ (s / 2))⁻¹ * nC ^ ((1 - s) / 2)) *
          ((Hecke.dedekindPrefactor K s)⁻¹ * Hecke.dedekindPrefactor K (1 - s)) := by
            simp only [mul_inv]
            ring
      _ = nC ^ ((1 / 2 : ℂ) - s) * qsGammaRatio K u := by rw [hpow, hG]
  have hFE' : Lc s = nC ^ ((1 / 2 : ℂ) - s) *
      qsGammaRatio K u * Lc u := by
    calc
      Lc s = (qsP1CompletedFactor f s)⁻¹ *
          qsP1CompletedFactor f (1 - s) * Lc (1 - s) :=
            hFE s (by rw [hs]; norm_num) (by rw [hs]; norm_num)
      _ = nC ^ ((1 / 2 : ℂ) - s) * qsGammaRatio K u * Lc u := by
            rw [hQratio]
  have hP0 := qs_transform_mellin_P0 (K := K) h hh u hu0 hu1
  have hP0' : mellin (qsTransform K h) u = qsGammaRatio K u * mellin h s := by
    simpa [u] using hP0
  have hscale : (X : ℂ) ^ s * nC ^ ((1 / 2 : ℂ) - s) =
      ((X / Real.sqrt (Ideal.absNorm f : ℝ) : ℝ) : ℂ) *
        ((X / (Ideal.absNorm f : ℝ) : ℝ) : ℂ) ^ (-u) := by
    have hXc : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
    have hsqrt : (Real.sqrt (Ideal.absNorm f : ℝ) : ℂ) =
        nC ^ ((1 / 2 : ℝ) : ℂ) := by
      dsimp [nC]
      rw [Real.sqrt_eq_rpow]
      exact Complex.ofReal_cpow hN.le _
    have hXsplit : (X : ℂ) ^ s = (X : ℂ) * (X : ℂ) ^ (-u) := by
      have he : s = 1 + (-u) := by dsimp [u]; ring
      rw [he, Complex.cpow_add _ _ hXc, Complex.cpow_one]
    have hNsplit : nC ^ ((1 / 2 : ℂ) - s) = nC ^ u * nC ^ (-((1 / 2 : ℂ))) := by
      have he : (1 / 2 : ℂ) - s = u + (-((1 / 2 : ℂ))) := by dsimp [u]; ring
      rw [he, Complex.cpow_add _ _ hnC]
    have hquot' : ((X / (Ideal.absNorm f : ℝ) : ℝ) : ℂ) ^ (-u) =
        (X : ℂ) ^ (-u) * ((Ideal.absNorm f : ℝ) : ℂ) ^ u := by
      rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hX.le hN.le]
      have hden : ((Ideal.absNorm f : ℝ) : ℂ) ^ (-u) =
          (((Ideal.absNorm f : ℝ) : ℂ) ^ u)⁻¹ := by
        exact Complex.cpow_neg _ _
      rw [div_eq_mul_inv, hden]
      simp
    have hquot : ((X / (Ideal.absNorm f : ℝ) : ℝ) : ℂ) ^ (-u) =
        (X : ℂ) ^ (-u) * nC ^ u := by simpa [nC] using hquot'
    have hrootDiv : (X : ℂ) / nC ^ ((1 / 2 : ℝ) : ℂ) =
        (X : ℂ) * nC ^ (-((1 / 2 : ℝ) : ℂ)) := by
      calc
        _ = (X : ℂ) * (nC ^ ((1 / 2 : ℝ) : ℂ))⁻¹ := by rw [div_eq_mul_inv]
        _ = (X : ℂ) * nC ^ (-((1 / 2 : ℝ) : ℂ)) := by
              rw [(Complex.cpow_neg nC _).symm]
    calc
      _ = (X : ℂ) * (X : ℂ) ^ (-u) *
          (nC ^ u * nC ^ (-((1 / 2 : ℂ)))) := by rw [hXsplit, hNsplit]
      _ = ((X / Real.sqrt (Ideal.absNorm f : ℝ) : ℝ) : ℂ) *
          ((X / (Ideal.absNorm f : ℝ) : ℝ) : ℂ) ^ (-u) := by
            rw [Complex.ofReal_div, hquot, hsqrt]
            calc
              (X : ℂ) * (X : ℂ) ^ (-u) * (nC ^ u * nC ^ (-((1 / 2 : ℂ)))) =
                  ((X : ℂ) * nC ^ (-((1 / 2 : ℂ)))) *
                    ((X : ℂ) ^ (-u) * nC ^ u) := by ring
              _ = ((X : ℂ) / nC ^ ((1 / 2 : ℝ) : ℂ)) *
                    ((X : ℂ) ^ (-u) * nC ^ u) := by
                      rw [show -((1 / 2 : ℂ)) = -((1 / 2 : ℝ) : ℂ) by norm_num,
                        hrootDiv]
  have hkernel : qsGammaRatio K u * mellin h s = mellin (qsTransform K h) u := hP0'.symm
  calc
    (X : ℂ) ^ s * Lc s * mellin h s =
        ((X : ℂ) ^ s * nC ^ ((1 / 2 : ℂ) - s)) *
          (Lc u * (qsGammaRatio K u * mellin h s)) := by rw [hFE']; ring
    _ = (((X / Real.sqrt (Ideal.absNorm f : ℝ) : ℝ) : ℂ) *
          ((X / (Ideal.absNorm f : ℝ) : ℝ) : ℂ) ^ (-u)) *
          (Lc u * mellin (qsTransform K h) u) := by rw [hscale, hkernel]
    _ = ((X / Real.sqrt (Ideal.absNorm f : ℝ) : ℝ) : ℂ) *
          (((X / (Ideal.absNorm f : ℝ) : ℝ) : ℂ) ^ (-u) *
            Lc u * mellin (qsTransform K h) u) := by ring



end ArtinPrimitiveRoots.A2

end

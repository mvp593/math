import ArtinPrimitiveRoots.Theta.AnalysisSPart003

open MeasureTheory Filter
open scoped FourierTransform Topology

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-ANALYSIS-S -/

section AnalysisS

variable {CE : ℕ} {condη : Ideal (𝓞 F)} (S : SData F CE condη)

/-- **lem:sheet-profile** (03:500–620), profile part: smoothness, eq:sheet-weighted-bound,
eq:sheet-two-ended-bound, with an admissible multiplier. C4 of `sol-gate-theta` carries its norm
constant into the exact majorant; C9 uses the retained C-infinity hypothesis. -/
theorem sheet_profile [IsTotallyComplex F] (μ : ∀ v : FinPlace F, LocHaar v) (v0 : InfinitePlace F)
    (δ : ℝ) (hδ : 0 < δ) (J : ℕ) (ff : Fin J → (v : S.Sf) → v.1.adicCompletion F → ℂ)
    (fc : Fin J → InfinitePlace F → ℂ → ℂ) (hff : ∀ ℓ v, SheetHypFin v.1 δ (ff ℓ v))
    (hfc : ∀ ℓ w, SheetHypC δ (fc ℓ w)) (m : S.FS → ℂ) (hm : SheetMultiplier S m) :
    let Hf : ℝ → ℂ := sheetInt S μ v0 (fun y => m y * sumProd S J ff fc y)
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Hf (Set.Ioi 0) ∧
    (∃ Cm : ℝ, 0 ≤ Cm ∧
      ∀ (j : ℕ) (σ : ℝ), -δ < σ → ∃ C : ℝ, ∀ u : ℝ, 0 < u →
        ‖normDerivR j Hf u‖ ≤ Cm * absProfile S μ v0 J ff fc j u ∧
          absProfile S μ v0 J ff fc j u ≤ C * u ^ (-σ)) ∧
    (∀ (j : ℕ) (α A : ℝ), 0 < α → α < δ → 0 < A → ∃ C : ℝ, ∀ u : ℝ, 0 < u →
      ‖normDerivR j Hf u‖ + absProfile S μ v0 J ff fc j u ≤ C * min (u ^ α) (u ^ (-A))) := by
  dsimp only
  obtain ⟨hs, Cm, hCm, hd⟩ := analysisSAux_thsol_profile_differentiation S μ v0 δ hδ J ff fc hff hfc m hm
  refine ⟨hs, ⟨Cm, hCm, ?_⟩, ?_⟩
  · intro j σ hσ
    obtain ⟨C, _, hC⟩ := analysisSAux_thsol_profile_weighted S μ v0 δ hδ J ff fc hff hfc j σ hσ
    exact ⟨C, fun u hu => ⟨hd j u hu, (hC u hu).2⟩⟩
  · intro j α A hα hαδ hA
    obtain ⟨C₁, hC₁, h₁⟩ :=
      analysisSAux_thsol_profile_weighted S μ v0 δ hδ J ff fc hff hfc j (-α) (by linarith)
    obtain ⟨C₂, hC₂, h₂⟩ :=
      analysisSAux_thsol_profile_weighted S μ v0 δ hδ J ff fc hff hfc j A (by linarith)
    refine ⟨(Cm + 1) * max C₁ C₂, ?_⟩
    intro u hu
    have hp₁ := (h₁ u hu).2
    simp only [neg_neg] at hp₁
    have hp₂ := (h₂ u hu).2
    have hc₁ : absProfile S μ v0 J ff fc j u ≤ max C₁ C₂ * u ^ α :=
      hp₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu.le _))
    have hc₂ : absProfile S μ v0 J ff fc j u ≤ max C₁ C₂ * u ^ (-A) :=
      hp₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu.le _))
    have hd' := hd j u hu
    have hm₁ : 0 ≤ Cm + 1 := by linarith
    rcases le_total (u ^ α) (u ^ (-A)) with h | h
    · rw [min_eq_left h]
      have := mul_le_mul_of_nonneg_left hc₁ hm₁
      nlinarith
    · rw [min_eq_right h]
      have := mul_le_mul_of_nonneg_left hc₂ hm₁
      nlinarith

/-- Absolute Mellin moments `M_β(𝒦) = ∫_0^∞ |𝒦(T)| T^β dT/T`. -/
def absMoment (K : ℝ → ℂ) (β : ℝ) : ℝ := ∫ T in Set.Ioi (0 : ℝ), ‖K T‖ * T ^ β / T

theorem analysisSAux_iteratedDeriv_log_scale (Φ : ℝ → ℂ) (u : ℝ) (hu : 0 < u)
    (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun z : ℝ => Φ (u * Real.exp z)) t =
      normDerivR j Φ (u * Real.exp t) := by
  let f : ℝ → ℂ := fun s => Φ (Real.exp s)
  have hfun : (fun z : ℝ => Φ (u * Real.exp z)) = fun z => f (Real.log u + z) := by
    funext z
    dsimp [f]
    congr 1
    rw [Real.exp_add, Real.exp_log hu]
  have hlog : Real.log (u * Real.exp t) = Real.log u + t := by
    rw [Real.log_mul (ne_of_gt hu) (ne_of_gt (Real.exp_pos t)), Real.log_exp]
  rw [hfun, iteratedDeriv_comp_const_add]
  simp [normDerivR, f, hlog]

theorem analysisSAux_sheetInt_nonneg_of_real_nonneg (μ : ∀ v : FinPlace F, LocHaar v)
    (v0 : InfinitePlace F) (f : S.FS → ℝ) (hf : ∀ y, 0 ≤ f y) (u : ℝ) :
    0 ≤ (sheetInt S μ v0 (fun y => (f y : ℂ)) u).re := by
  unfold sheetInt
  simp only [integral_complex_ofReal, RCLike.ofReal_re]
  apply integral_nonneg_of_ae
  filter_upwards with p
  apply integral_nonneg_of_ae
  exact Filter.Eventually.of_forall fun θ => hf (sheetPoint S v0 u p θ)

theorem analysisSAux_absProfile_nonneg (μ : ∀ v : FinPlace F, LocHaar v)
    (v0 : InfinitePlace F) (J : ℕ)
    (ff : Fin J → (v : S.Sf) → v.1.adicCompletion F → ℂ)
    (fc : Fin J → InfinitePlace F → ℂ → ℂ) (j : ℕ) (u : ℝ) :
    0 ≤ absProfile S μ v0 J ff fc j u := by
  unfold absProfile
  apply Finset.sum_nonneg
  intro ℓ hℓ
  apply analysisSAux_sheetInt_nonneg_of_real_nonneg S μ v0
  intro y
  positivity

theorem analysisSAux_real_rpow_zpow_mul (a T : ℝ) (ha : 0 < a) (hT : 0 < T)
    (τ : ℤ) (hτ : τ = 1 ∨ τ = -1) (β : ℝ) :
    (a * T ^ τ) ^ β = a ^ β * T ^ ((τ : ℝ) * β) := by
  rw [Real.mul_rpow ha.le (by positivity : 0 ≤ T ^ τ)]
  have hpow : (T ^ τ) ^ β = T ^ ((τ : ℝ) * β) := by
    rw [← Real.rpow_zpow_comm hT.le β τ]
    rcases hτ with h | h
    · subst τ
      norm_num
    · subst τ
      norm_num
      exact (Real.rpow_neg hT.le β).symm
  rw [hpow]

/-- **lem:sheet-profile**, convolution part: for a kernel with all moments finite, both
convolutions `∫𝒦(T)H(uT^{±1})dT/T` and their absolute majorants obey the two-ended bound; and
eq:sheet-absolute-sum. C9 of `sol-gate-theta` keeps the already C-infinity `SheetHypC` input.
Kernel measurability is required for dominated differentiation. -/
theorem sheet_profile_convolution [IsTotallyComplex F] (μ : ∀ v : FinPlace F, LocHaar v)
    (v0 : InfinitePlace F) (δ : ℝ) (hδ : 0 < δ) (J : ℕ)
    (ff : Fin J → (v : S.Sf) → v.1.adicCompletion F → ℂ) (fc : Fin J → InfinitePlace F → ℂ → ℂ)
    (hff : ∀ ℓ v, SheetHypFin v.1 δ (ff ℓ v)) (hfc : ∀ ℓ w, SheetHypC δ (fc ℓ w))
    (m : S.FS → ℂ) (hm : SheetMultiplier S m) (K : ℝ → ℂ)
    (hKmeas : AEStronglyMeasurable K (volume.restrict (Set.Ioi (0 : ℝ))))
    (hK : ∀ β : ℝ, IntegrableOn (fun T => ‖K T‖ * T ^ β / T) (Set.Ioi 0)) :
    let Hf : ℝ → ℂ := sheetInt S μ v0 (fun y => m y * sumProd S J ff fc y)
    (∀ (τ : ℤ), (τ = 1 ∨ τ = -1) → ∀ (j : ℕ) (α A : ℝ), 0 < α → α < δ → 0 < A →
      ∃ C : ℝ, ∀ u : ℝ, 0 < u →
        ‖normDerivR j (fun u' => ∫ T in Set.Ioi (0 : ℝ), K T * Hf (u' * T ^ τ) / T) u‖ +
          ∫ T in Set.Ioi (0 : ℝ), ‖K T‖ * absProfile S μ v0 J ff fc j (u * T ^ τ) / T ≤
        C * min (u ^ α) (u ^ (-A))) ∧
    (∀ (σ : ℝ), -δ < σ → ∃ C : ℝ, ∀ (τ : ℤ), (τ = 1 ∨ τ = -1) → ∀ (ι : Type) (x : ι → ℝ)
      (a : ι → ℂ), (∀ i, 0 < x i) → Summable (fun i => ‖a i‖ * x i ^ (-σ)) → ∀ u : ℝ, 0 < u →
        ∫ T in Set.Ioi (0 : ℝ), ‖K T‖ *
            (∑' i, ‖a i‖ * absProfile S μ v0 J ff fc 0 (u * x i * T ^ τ)) / T ≤
          C * u ^ (-σ) * absMoment K (-(τ : ℝ) * σ) * ∑' i, ‖a i‖ * x i ^ (-σ)) := by
  let Hf : ℝ → ℂ := sheetInt S μ v0 (fun y => m y * sumProd S J ff fc y)
  obtain ⟨hHs, ⟨Cm, hCm, hCmW⟩, hTwo⟩ :=
    sheet_profile S μ v0 δ hδ J ff fc hff hfc m hm
  constructor
  · intro τ hτ j α A hα hαδ hA
    have hSep (n : ℕ) : ∃ Cn : ℝ, 0 ≤ Cn ∧ ∀ v : ℝ, 0 < v →
        ‖normDerivR n Hf v‖ ≤ Cn * min (v ^ α) (v ^ (-A)) ∧
          absProfile S μ v0 J ff fc n v ≤ Cn * min (v ^ α) (v ^ (-A)) := by
      obtain ⟨Cn, hCn⟩ := hTwo n α A hα hαδ hA
      have hCnnonneg : 0 ≤ Cn := by
        have h1 := hCn 1 (by norm_num)
        have hn : 0 ≤ ‖normDerivR n Hf 1‖ := norm_nonneg _
        have hp : 0 ≤ absProfile S μ v0 J ff fc n 1 :=
          analysisSAux_absProfile_nonneg S μ v0 J ff fc n 1
        have h1' : ‖normDerivR n Hf 1‖ + absProfile S μ v0 J ff fc n 1 ≤ Cn := by
          simpa using h1
        linarith
      refine ⟨Cn, hCnnonneg, ?_⟩
      intro v hv
      have hp : 0 ≤ absProfile S μ v0 J ff fc n v :=
        analysisSAux_absProfile_nonneg S μ v0 J ff fc n v
      have hn : 0 ≤ ‖normDerivR n Hf v‖ := norm_nonneg _
      have hh := hCn v hv
      exact ⟨by linarith, by linarith⟩
    let Dconst : ℕ → ℝ := fun n => Classical.choose (hSep n)
    have hDspec (n : ℕ) : 0 ≤ Dconst n ∧ ∀ v : ℝ, 0 < v →
        ‖normDerivR n Hf v‖ ≤ Dconst n * min (v ^ α) (v ^ (-A)) ∧
          absProfile S μ v0 J ff fc n v ≤ Dconst n * min (v ^ α) (v ^ (-A)) :=
      Classical.choose_spec (hSep n)
    let θ : ℝ := (τ : ℝ)
    let ψ : ℝ → ℂ := fun y => Hf (Real.exp y)
    have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := by
      simpa [ψ, Function.comp_def] using hHs.comp_contDiff
        (by fun_prop : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : ℝ => Real.exp y))
        (fun y => Real.exp_pos y)
    have hExpPowT (T q : ℝ) (hT : 0 < T) : Real.exp (q * Real.log T) = T ^ q := by
      rw [Real.rpow_def_of_pos hT]
      congr 1
      ring
    have hDpoint (n : ℕ) (x0 T : ℝ) (hT : 0 < T) :
        ‖iteratedDeriv n ψ (x0 + θ * Real.log T)‖ ≤
          Dconst n * (Real.exp (α * x0) * T ^ (θ * α) +
            Real.exp (-A * x0) * T ^ (-A * θ)) := by
      let y : ℝ := x0 + θ * Real.log T
      have hArg : normDerivR n Hf (Real.exp y) = iteratedDeriv n ψ y := by
        simp [normDerivR, ψ, Real.log_exp]
      have hbase : ‖iteratedDeriv n ψ y‖ ≤
          Dconst n * min ((Real.exp y) ^ α) ((Real.exp y) ^ (-A)) := by
        rw [← hArg]
        exact (hDspec n).2 (Real.exp y) (Real.exp_pos y) |>.1
      have hmin : min ((Real.exp y) ^ α) ((Real.exp y) ^ (-A)) ≤
          (Real.exp y) ^ α + (Real.exp y) ^ (-A) := by
        calc
          min ((Real.exp y) ^ α) ((Real.exp y) ^ (-A)) ≤ (Real.exp y) ^ α := min_le_left _ _
          _ ≤ (Real.exp y) ^ α + (Real.exp y) ^ (-A) :=
            le_add_of_nonneg_right (Real.rpow_nonneg (Real.exp_pos y).le _)
      have hpowα : (Real.exp y) ^ α = Real.exp (α * x0) * T ^ (θ * α) := by
        calc
          (Real.exp y) ^ α = Real.exp (α * y) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos y)]
            simp [Real.log_exp, mul_comm]
          _ = Real.exp (α * x0) * Real.exp ((θ * α) * Real.log T) := by
            rw [show α * y = α * x0 + (θ * α) * Real.log T by dsimp [y]; ring,
              Real.exp_add]
          _ = Real.exp (α * x0) * T ^ (θ * α) := by rw [hExpPowT T (θ * α) hT]
      have hpowA : (Real.exp y) ^ (-A) = Real.exp (-A * x0) * T ^ (-A * θ) := by
        calc
          (Real.exp y) ^ (-A) = Real.exp ((-A) * y) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos y)]
            simp [Real.log_exp, mul_comm]
          _ = Real.exp ((-A) * x0) * Real.exp ((-A * θ) * Real.log T) := by
            rw [show (-A) * y = (-A) * x0 + (-A * θ) * Real.log T by dsimp [y]; ring,
              Real.exp_add]
          _ = Real.exp (-A * x0) * T ^ (-A * θ) := by rw [hExpPowT T (-A * θ) hT]
      calc
        ‖iteratedDeriv n ψ y‖ ≤ Dconst n * min ((Real.exp y) ^ α) ((Real.exp y) ^ (-A)) := hbase
        _ ≤ Dconst n * ((Real.exp y) ^ α + (Real.exp y) ^ (-A)) :=
          mul_le_mul_of_nonneg_left hmin (hDspec n).1
        _ = Dconst n * (Real.exp (α * x0) * T ^ (θ * α) +
              Real.exp (-A * x0) * T ^ (-A * θ)) := by rw [hpowα, hpowA]
    let momentFun : ℝ → ℝ → ℝ := fun β T => ‖K T‖ * T ^ β / T
    have hMomInt (β : ℝ) : Integrable (momentFun β) (volume.restrict (Set.Ioi 0)) := by
      exact hK β
    let F : ℕ → ℝ → ℝ → ℂ := fun n x T =>
      (K T * (T : ℂ)⁻¹) * iteratedDeriv n ψ (x + θ * Real.log T)
    let G : ℕ → ℝ → ℂ := fun n x => ∫ T, F n x T ∂(volume.restrict (Set.Ioi 0))
    let boundAt : ℕ → ℝ → ℝ → ℝ := fun n x T =>
      Dconst n * (Real.exp (α * x) * momentFun (θ * α) T +
        Real.exp (-A * x) * momentFun (-A * θ) T)
    have hBoundAtInt (n : ℕ) (x0 : ℝ) :
        Integrable (boundAt n x0) (volume.restrict (Set.Ioi 0)) := by
      have h1 := (hMomInt (θ * α)).const_mul (Dconst n * Real.exp (α * x0))
      have h2 := (hMomInt (-A * θ)).const_mul (Dconst n * Real.exp (-A * x0))
      convert h1.add h2 using 1 <;> ext T <;> dsimp [boundAt] <;> ring
    have hFmeas (n : ℕ) (x0 : ℝ) :
        AEStronglyMeasurable (F n x0) (volume.restrict (Set.Ioi 0)) := by
      have hInvCont : ContinuousOn (fun T : ℝ => (T : ℂ)⁻¹) (Set.Ioi 0) := by
        exact Complex.continuous_ofReal.continuousOn.inv₀
          (fun T hT => Complex.ofReal_ne_zero.mpr hT.ne')
      have hInvMeas : AEStronglyMeasurable (fun T : ℝ => (T : ℂ)⁻¹)
          (volume.restrict (Set.Ioi 0)) :=
        hInvCont.aestronglyMeasurable (μ := volume) measurableSet_Ioi
      have hlogCont : ContinuousOn (fun T : ℝ => x0 + θ * Real.log T) (Set.Ioi 0) := by
        exact continuousOn_const.add (continuousOn_const.mul
          (Real.continuousOn_log.mono (fun T hT => ne_of_gt hT)))
      have hfacCont : ContinuousOn (fun T : ℝ => iteratedDeriv n ψ (x0 + θ * Real.log T))
          (Set.Ioi 0) := (hψ.continuous_iteratedDeriv n (by simp)).comp_continuousOn hlogCont
      have hfacMeas : AEStronglyMeasurable
          (fun T : ℝ => iteratedDeriv n ψ (x0 + θ * Real.log T))
          (volume.restrict (Set.Ioi 0)) :=
        hfacCont.aestronglyMeasurable (μ := volume) measurableSet_Ioi
      change AEStronglyMeasurable
        ((K * (fun T : ℝ => (T : ℂ)⁻¹)) *
          (fun T : ℝ => iteratedDeriv n ψ (x0 + θ * Real.log T)))
        (volume.restrict (Set.Ioi 0))
      exact (hKmeas.mul hInvMeas).mul hfacMeas
    have hFnormBound (n : ℕ) (x0 T : ℝ) (hT : 0 < T) :
        ‖F n x0 T‖ ≤ boundAt n x0 T := by
      have hD := hDpoint n x0 T hT
      have hcoeff : ‖K T * (T : ℂ)⁻¹‖ = ‖K T‖ / T := by
        simp [norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos hT]
        ring
      calc
        ‖F n x0 T‖ = (‖K T‖ / T) *
            ‖iteratedDeriv n ψ (x0 + θ * Real.log T)‖ := by
              calc
                ‖F n x0 T‖ = ‖K T * (T : ℂ)⁻¹‖ *
                    ‖iteratedDeriv n ψ (x0 + θ * Real.log T)‖ := by simp [F, norm_mul]
                _ = _ := by rw [hcoeff]
        _ ≤ (‖K T‖ / T) *
            (Dconst n * (Real.exp (α * x0) * T ^ (θ * α) +
              Real.exp (-A * x0) * T ^ (-A * θ))) :=
          mul_le_mul_of_nonneg_left hD (by positivity)
        _ = boundAt n x0 T := by dsimp [boundAt, momentFun]; ring
    have hGint (n : ℕ) (x0 : ℝ) :
        Integrable (F n x0) (volume.restrict (Set.Ioi 0)) := by
      apply (hBoundAtInt n x0).mono' (hFmeas n x0)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
      exact hFnormBound n x0 T hT
    have hFderiv (n : ℕ) (x0 T : ℝ) :
        HasDerivAt (fun x => F n x T) (F (n + 1) x0 T) x0 := by
      let c : ℝ := θ * Real.log T
      have hDdiff : Differentiable ℝ (iteratedDeriv n ψ) :=
        hψ.differentiable_iteratedDeriv n
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
      have hAt : DifferentiableAt ℝ (iteratedDeriv n ψ) (x0 + c) := hDdiff.differentiableAt
      have hShift := hAt.hasDerivAt.comp_add_const x0 c
      have hShift' : HasDerivAt (fun x => iteratedDeriv n ψ (x + c))
          (iteratedDeriv (n + 1) ψ (x0 + c)) x0 := by
        simpa [iteratedDeriv_succ] using hShift
      simpa [F, c] using hShift'.const_mul (K T * (T : ℂ)⁻¹)
    have hGdiff (n : ℕ) (x0 : ℝ) : HasDerivAt (G n) (G (n + 1) x0) x0 := by
      let localBound : ℝ → ℝ := fun T =>
        Dconst (n + 1) *
          (Real.exp (α * x0 + α) * momentFun (θ * α) T +
            Real.exp (-A * x0 + A) * momentFun (-A * θ) T)
      have hLocalBoundInt : Integrable localBound (volume.restrict (Set.Ioi 0)) := by
        have h1 := (hMomInt (θ * α)).const_mul
          (Dconst (n + 1) * Real.exp (α * x0 + α))
        have h2 := (hMomInt (-A * θ)).const_mul
          (Dconst (n + 1) * Real.exp (-A * x0 + A))
        convert h1.add h2 using 1 <;> ext T <;> dsimp [localBound] <;> ring
      have hMeas : ∀ᶠ x in nhds x0,
          AEStronglyMeasurable (F n x) (volume.restrict (Set.Ioi 0)) :=
        Filter.Eventually.of_forall fun x => hFmeas n x
      have hBound : ∀ᵐ T ∂(volume.restrict (Set.Ioi 0)),
          ∀ x ∈ Metric.ball x0 1, ‖F (n + 1) x T‖ ≤ localBound T := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
        intro x hxball
        have hxabs : |x - x0| < 1 := by
          simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hxball
        have hxupper : x ≤ x0 + 1 := by
          have := (abs_lt.mp hxabs).2
          linarith
        have hxlower : x0 - 1 ≤ x := by
          have := (abs_lt.mp hxabs).1
          linarith
        have hexpα : Real.exp (α * x) ≤ Real.exp (α * x0 + α) := by
          apply Real.exp_le_exp.mpr
          calc
            α * x ≤ α * (x0 + 1) := mul_le_mul_of_nonneg_left hxupper hα.le
            _ = α * x0 + α := by ring
        have hexpA : Real.exp (-A * x) ≤ Real.exp (-A * x0 + A) := by
          apply Real.exp_le_exp.mpr
          calc
            (-A) * x ≤ (-A) * (x0 - 1) :=
              mul_le_mul_of_nonpos_left hxlower (by linarith)
            _ = -A * x0 + A := by ring
        have hD := hDpoint (n + 1) x T hT
        have hMomNonneg (β : ℝ) : 0 ≤ momentFun β T := by
          dsimp [momentFun]
          exact div_nonneg
            (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hT.le _)) hT.le
        have hsum : Real.exp (α * x) * momentFun (θ * α) T +
              Real.exp (-A * x) * momentFun (-A * θ) T ≤
            Real.exp (α * x0 + α) * momentFun (θ * α) T +
              Real.exp (-A * x0 + A) * momentFun (-A * θ) T :=
          add_le_add
            (mul_le_mul_of_nonneg_right hexpα (hMomNonneg (θ * α)))
            (mul_le_mul_of_nonneg_right hexpA (hMomNonneg (-A * θ)))
        calc
          ‖F (n + 1) x T‖ ≤ boundAt (n + 1) x T := hFnormBound (n + 1) x T hT
          _ ≤ localBound T := by
            dsimp [boundAt, localBound]
            exact mul_le_mul_of_nonneg_left hsum (hDspec (n + 1)).1
      have hFprimeMeas := hFmeas (n + 1) x0
      have hDiff : ∀ᵐ T ∂(volume.restrict (Set.Ioi 0)),
          ∀ x ∈ Metric.ball x0 1, HasDerivAt (F n · T) (F (n + 1) x T) x := by
        filter_upwards [] with T
        intro x hxball
        exact hFderiv n x T
      have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds x0 one_pos) hMeas (hGint n x0) hFprimeMeas hBound hLocalBoundInt hDiff
      simpa [G] using hmain.2
    have hGderiv (n : ℕ) (x0 : ℝ) : deriv (G n) x0 = G (n + 1) x0 := by
      have h := (hGdiff n x0).deriv
      simpa [G] using h
    have hGiter (n : ℕ) : iteratedDeriv n (G 0) = G n := by
      induction n with
      | zero => exact iteratedDeriv_zero
      | succ n ih =>
          funext x0
          rw [iteratedDeriv_succ, ih]
          exact hGderiv n x0
    let Conv : ℝ → ℂ := fun v =>
      ∫ T in Set.Ioi (0 : ℝ), K T * Hf (v * T ^ τ) / T
    have hlogT (T : ℝ) : Real.log (T ^ τ) = θ * Real.log T := by
      simp [θ, Real.log_zpow]
    have hlogMul (v T : ℝ) (hv : 0 < v) (hT : 0 < T) :
        Real.log (v * T ^ τ) = Real.log v + θ * Real.log T := by
      calc
        Real.log (v * T ^ τ) = Real.log v + Real.log (T ^ τ) :=
          Real.log_mul (ne_of_gt hv) (zpow_ne_zero τ (ne_of_gt hT))
        _ = Real.log v + θ * Real.log T :=
          congrArg (fun z : ℝ => Real.log v + z) (hlogT T)
    have hexpMul (x0 T : ℝ) (hT : 0 < T) :
        Real.exp (x0 + θ * Real.log T) = Real.exp x0 * T ^ τ := by
      have hv : 0 < Real.exp x0 * T ^ τ := mul_pos (Real.exp_pos x0) (zpow_pos hT τ)
      have hlog := hlogMul (Real.exp x0) T (Real.exp_pos x0) hT
      have hlog' : Real.log (Real.exp x0 * T ^ τ) = x0 + θ * Real.log T := by
        calc
          Real.log (Real.exp x0 * T ^ τ) = Real.log (Real.exp x0) + θ * Real.log T := hlog
          _ = x0 + θ * Real.log T := by rw [Real.log_exp]
      calc
        Real.exp (x0 + θ * Real.log T) = Real.exp (Real.log (Real.exp x0 * T ^ τ)) := by
          rw [← hlog']
        _ = Real.exp x0 * T ^ τ := Real.exp_log hv
    have hG0conv (x0 : ℝ) : G 0 x0 = Conv (Real.exp x0) := by
      change ∫ T, F 0 x0 T ∂(volume.restrict (Set.Ioi (0 : ℝ))) =
        ∫ T in Set.Ioi (0 : ℝ), K T * Hf (Real.exp x0 * T ^ τ) / T
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
      have hF0 : F 0 x0 T = (K T * (T : ℂ)⁻¹) * Hf (Real.exp x0 * T ^ τ) := by
        simp [F, ψ, iteratedDeriv_zero, hexpMul x0 T hT]
      rw [hF0]
      ring
    have hDshift (n : ℕ) (v T : ℝ) (hv : 0 < v) (hT : 0 < T) :
        iteratedDeriv n ψ (Real.log v + θ * Real.log T) =
          normDerivR n Hf (v * T ^ τ) := by
      unfold normDerivR
      rw [hlogMul v T hv hT]
    have hGvalue (n : ℕ) (v : ℝ) (hv : 0 < v) :
        G n (Real.log v) =
          ∫ T in Set.Ioi (0 : ℝ), K T * normDerivR n Hf (v * T ^ τ) / T := by
      change ∫ T, F n (Real.log v) T ∂(volume.restrict (Set.Ioi (0 : ℝ))) = _
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
      have hD := hDshift n v T hv hT
      change (K T * (T : ℂ)⁻¹) * iteratedDeriv n ψ (Real.log v + θ * Real.log T) = _
      rw [hD]
      ring
    have hConvDerivative (n : ℕ) (v : ℝ) (hv : 0 < v) :
        normDerivR n Conv v = G n (Real.log v) := by
      unfold normDerivR
      have hfun : (fun x0 : ℝ => Conv (Real.exp x0)) = G 0 := by
        funext x0
        exact (hG0conv x0).symm
      rw [hfun, hGiter n]
    have hConvDerivativeNorm (n : ℕ) (v : ℝ) (hv : 0 < v) :
        ‖normDerivR n Conv v‖ ≤
          ∫ T in Set.Ioi (0 : ℝ), ‖K T‖ * ‖normDerivR n Hf (v * T ^ τ)‖ / T := by
      calc
        ‖normDerivR n Conv v‖ = ‖G n (Real.log v)‖ := by rw [hConvDerivative n v hv]
        _ = ‖∫ T, F n (Real.log v) T ∂(volume.restrict (Set.Ioi (0 : ℝ)) )‖ := rfl
        _ ≤ ∫ T, ‖F n (Real.log v) T‖ ∂(volume.restrict (Set.Ioi (0 : ℝ))) := by
          simpa using norm_integral_le_integral_norm
            (μ := volume.restrict (Set.Ioi (0 : ℝ))) (F n (Real.log v))
        _ = ∫ T in Set.Ioi (0 : ℝ), ‖K T‖ *
            ‖normDerivR n Hf (v * T ^ τ)‖ / T := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
          have hTpos : 0 < T := hT
          change ‖(K T * (T : ℂ)⁻¹) *
              iteratedDeriv n ψ (Real.log v + θ * Real.log T)‖ = _
          rw [hDshift n v T hv hTpos]
          simp [norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos hTpos]
          ring_nf
    have hAbsMomentNonneg (β : ℝ) : 0 ≤ absMoment K β := by
      change 0 ≤ ∫ T, momentFun β T ∂(volume.restrict (Set.Ioi 0))
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
      dsimp [momentFun]
      exact div_nonneg
        (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hT.le _)) hT.le
    have hIntegralMomentBound (β c : ℝ) (f : ℝ → ℝ)
        (hf0 : ∀ T, 0 < T → 0 ≤ f T)
        (hfBound : ∀ T, 0 < T → f T ≤ c * T ^ β) :
        ∫ T in Set.Ioi (0 : ℝ), ‖K T‖ * f T / T ∂volume ≤
          c * absMoment K β := by
      have hleftNonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
          (fun T => ‖K T‖ * f T / T) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
        exact div_nonneg (mul_nonneg (norm_nonneg _) (hf0 T hT)) hT.le
      have hupperInt : Integrable (fun T : ℝ => c * momentFun β T)
          (volume.restrict (Set.Ioi 0)) := (hMomInt β).const_mul c
      have hpoint : (fun T : ℝ => ‖K T‖ * f T / T) ≤ᵐ[volume.restrict (Set.Ioi 0)]
          (fun T => c * momentFun β T) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
        have hmul := mul_le_mul_of_nonneg_left (hfBound T hT) (norm_nonneg (K T))
        calc
          ‖K T‖ * f T / T ≤ ‖K T‖ * (c * T ^ β) / T :=
            div_le_div_of_nonneg_right hmul hT.le
          _ = c * momentFun β T := by dsimp [momentFun]; ring
      calc
        ∫ T in Set.Ioi (0 : ℝ), ‖K T‖ * f T / T ∂volume ≤
            ∫ T, c * momentFun β T ∂(volume.restrict (Set.Ioi 0)) := by
              exact integral_mono_of_nonneg hleftNonneg hupperInt hpoint
        _ = c * absMoment K β := by
          change ∫ T, c * momentFun β T ∂(volume.restrict (Set.Ioi 0)) = _
          rw [integral_const_mul]
          rfl
    let βsmall : ℝ := θ * α
    let βlarge : ℝ := -A * θ
    let Msmall : ℝ := absMoment K βsmall
    let Mlarge : ℝ := absMoment K βlarge
    have hMsmall : 0 ≤ Msmall := hAbsMomentNonneg βsmall
    have hMlarge : 0 ≤ Mlarge := hAbsMomentNonneg βlarge
    refine ⟨2 * Dconst j * (Msmall + Mlarge), ?_⟩
    intro u hu
    have hpowSmall (T : ℝ) (hT : 0 < T) :
        (u * T ^ τ) ^ α = u ^ α * T ^ βsmall := by
      simpa [βsmall, θ] using analysisSAux_real_rpow_zpow_mul u T hu hT τ hτ α
    have hpowLarge (T : ℝ) (hT : 0 < T) :
        (u * T ^ τ) ^ (-A) = u ^ (-A) * T ^ βlarge := by
      simpa [βlarge, θ, mul_comm] using analysisSAux_real_rpow_zpow_mul u T hu hT τ hτ (-A)
    have hprofileSmall (T : ℝ) (hT : 0 < T) :
        absProfile S μ v0 J ff fc j (u * T ^ τ) ≤
          Dconst j * u ^ α * T ^ βsmall := by
      have hv : 0 < u * T ^ τ := mul_pos hu (zpow_pos hT τ)
      have hp := (hDspec j).2 (u * T ^ τ) hv |>.2
      calc
        absProfile S μ v0 J ff fc j (u * T ^ τ) ≤
            Dconst j * min ((u * T ^ τ) ^ α) ((u * T ^ τ) ^ (-A)) := hp
        _ ≤ Dconst j * (u * T ^ τ) ^ α :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (hDspec j).1
        _ = Dconst j * u ^ α * T ^ βsmall := by rw [hpowSmall T hT]; ring
    have hprofileLarge (T : ℝ) (hT : 0 < T) :
        absProfile S μ v0 J ff fc j (u * T ^ τ) ≤
          Dconst j * u ^ (-A) * T ^ βlarge := by
      have hv : 0 < u * T ^ τ := mul_pos hu (zpow_pos hT τ)
      have hp := (hDspec j).2 (u * T ^ τ) hv |>.2
      calc
        absProfile S μ v0 J ff fc j (u * T ^ τ) ≤
            Dconst j * min ((u * T ^ τ) ^ α) ((u * T ^ τ) ^ (-A)) := hp
        _ ≤ Dconst j * (u * T ^ τ) ^ (-A) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (hDspec j).1
        _ = Dconst j * u ^ (-A) * T ^ βlarge := by rw [hpowLarge T hT]; ring
    have hderivSmall (T : ℝ) (hT : 0 < T) :
        ‖normDerivR j Hf (u * T ^ τ)‖ ≤
          Dconst j * u ^ α * T ^ βsmall := by
      have hv : 0 < u * T ^ τ := mul_pos hu (zpow_pos hT τ)
      have hd := (hDspec j).2 (u * T ^ τ) hv |>.1
      calc
        ‖normDerivR j Hf (u * T ^ τ)‖ ≤
            Dconst j * min ((u * T ^ τ) ^ α) ((u * T ^ τ) ^ (-A)) := hd
        _ ≤ Dconst j * (u * T ^ τ) ^ α :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (hDspec j).1
        _ = Dconst j * u ^ α * T ^ βsmall := by rw [hpowSmall T hT]; ring
    have hderivLarge (T : ℝ) (hT : 0 < T) :
        ‖normDerivR j Hf (u * T ^ τ)‖ ≤
          Dconst j * u ^ (-A) * T ^ βlarge := by
      have hv : 0 < u * T ^ τ := mul_pos hu (zpow_pos hT τ)
      have hd := (hDspec j).2 (u * T ^ τ) hv |>.1
      calc
        ‖normDerivR j Hf (u * T ^ τ)‖ ≤
            Dconst j * min ((u * T ^ τ) ^ α) ((u * T ^ τ) ^ (-A)) := hd
        _ ≤ Dconst j * (u * T ^ τ) ^ (-A) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (hDspec j).1
        _ = Dconst j * u ^ (-A) * T ^ βlarge := by rw [hpowLarge T hT]; ring
    have hprofileIntegralSmall :
        ∫ T in Set.Ioi (0 : ℝ), ‖K T‖ * absProfile S μ v0 J ff fc j (u * T ^ τ) / T ∂volume ≤
          Dconst j * u ^ α * Msmall :=
      hIntegralMomentBound βsmall (Dconst j * u ^ α)
        (fun T => absProfile S μ v0 J ff fc j (u * T ^ τ))
        (fun T _ => analysisSAux_absProfile_nonneg S μ v0 J ff fc j (u * T ^ τ)) hprofileSmall
    have hprofileIntegralLarge :
        ∫ T in Set.Ioi (0 : ℝ), ‖K T‖ * absProfile S μ v0 J ff fc j (u * T ^ τ) / T ∂volume ≤
          Dconst j * u ^ (-A) * Mlarge :=
      hIntegralMomentBound βlarge (Dconst j * u ^ (-A))
        (fun T => absProfile S μ v0 J ff fc j (u * T ^ τ))
        (fun T _ => analysisSAux_absProfile_nonneg S μ v0 J ff fc j (u * T ^ τ)) hprofileLarge
    have hderivIntegralSmall :
        ∫ T in Set.Ioi (0 : ℝ), ‖K T‖ * ‖normDerivR j Hf (u * T ^ τ)‖ / T ∂volume ≤
          Dconst j * u ^ α * Msmall :=
      hIntegralMomentBound βsmall (Dconst j * u ^ α)
        (fun T => ‖normDerivR j Hf (u * T ^ τ)‖)
        (fun _ _ => norm_nonneg _) hderivSmall
    have hderivIntegralLarge :
        ∫ T in Set.Ioi (0 : ℝ), ‖K T‖ * ‖normDerivR j Hf (u * T ^ τ)‖ / T ∂volume ≤
          Dconst j * u ^ (-A) * Mlarge :=
      hIntegralMomentBound βlarge (Dconst j * u ^ (-A))
        (fun T => ‖normDerivR j Hf (u * T ^ τ)‖)
        (fun _ _ => norm_nonneg _) hderivLarge
    have hsmall :
        ‖normDerivR j Conv u‖ +
          ∫ T in Set.Ioi (0 : ℝ), ‖K T‖ * absProfile S μ v0 J ff fc j (u * T ^ τ) / T ∂volume ≤
          2 * Dconst j * u ^ α * Msmall := by
      have hN := (hConvDerivativeNorm j u hu).trans hderivIntegralSmall
      linarith
    have hlarge :
        ‖normDerivR j Conv u‖ +
          ∫ T in Set.Ioi (0 : ℝ), ‖K T‖ * absProfile S μ v0 J ff fc j (u * T ^ τ) / T ∂volume ≤
          2 * Dconst j * u ^ (-A) * Mlarge := by
      have hN := (hConvDerivativeNorm j u hu).trans hderivIntegralLarge
      linarith
    by_cases hmin : u ^ α ≤ u ^ (-A)
    · rw [min_eq_left hmin]
      calc
        ‖normDerivR j Conv u‖ +
            ∫ T in Set.Ioi (0 : ℝ), ‖K T‖ * absProfile S μ v0 J ff fc j (u * T ^ τ) / T ∂volume ≤
            2 * Dconst j * u ^ α * Msmall := hsmall
        _ ≤ 2 * Dconst j * (Msmall + Mlarge) * u ^ α := by
          have hle : Msmall ≤ Msmall + Mlarge := le_add_of_nonneg_right hMlarge
          calc
            2 * Dconst j * u ^ α * Msmall ≤ 2 * Dconst j * u ^ α * (Msmall + Mlarge) :=
              mul_le_mul_of_nonneg_left hle
                (mul_nonneg (mul_nonneg (by norm_num) (hDspec j).1)
                  (Real.rpow_nonneg hu.le _))
            _ = 2 * Dconst j * (Msmall + Mlarge) * u ^ α := by ring
    · have hmin' : u ^ (-A) ≤ u ^ α := le_of_not_ge hmin
      rw [min_eq_right hmin']
      calc
        ‖normDerivR j Conv u‖ +
            ∫ T in Set.Ioi (0 : ℝ), ‖K T‖ * absProfile S μ v0 J ff fc j (u * T ^ τ) / T ∂volume ≤
            2 * Dconst j * u ^ (-A) * Mlarge := hlarge
        _ ≤ 2 * Dconst j * (Msmall + Mlarge) * u ^ (-A) := by
          have hle : Mlarge ≤ Msmall + Mlarge := le_add_of_nonneg_left hMsmall
          calc
            2 * Dconst j * u ^ (-A) * Mlarge ≤ 2 * Dconst j * u ^ (-A) * (Msmall + Mlarge) :=
              mul_le_mul_of_nonneg_left hle
                (mul_nonneg (mul_nonneg (by norm_num) (hDspec j).1)
                  (Real.rpow_nonneg hu.le _))
            _ = 2 * Dconst j * (Msmall + Mlarge) * u ^ (-A) := by ring
  · intro σ hσ
    obtain ⟨Cσ, hCσ⟩ := hCmW 0 σ hσ
    have hCσnonneg : 0 ≤ Cσ := by
      have h := (hCσ 1 (by norm_num)).2
      have hprof : 0 ≤ absProfile S μ v0 J ff fc 0 1 :=
        analysisSAux_absProfile_nonneg S μ v0 J ff fc 0 1
      have h' : absProfile S μ v0 J ff fc 0 1 ≤ Cσ := by simpa using h
      linarith
    refine ⟨Cσ, ?_⟩
    intro τ hτ ι x a hx ha u hu
    let θ : ℝ := (τ : ℝ)
    let bseq : ι → ℝ := fun i => ‖a i‖ * x i ^ (-σ)
    let pseq : ℝ → ι → ℝ := fun T i =>
      ‖a i‖ * absProfile S μ v0 J ff fc 0 (u * x i * T ^ τ)
    let β : ℝ := -(τ : ℝ) * σ
    let w : ℝ → ℝ := fun T => ‖K T‖ * T ^ β / T
    let scalar : ℝ := Cσ * u ^ (-σ) * ∑' i, bseq i
    let targetIntegrand : ℝ → ℝ := fun T => ‖K T‖ * (∑' i, pseq T i) / T
    let upperIntegrand : ℝ → ℝ := fun T => scalar * w T
    have hweightsNonneg (i : ι) : 0 ≤ bseq i := by
      dsimp [bseq]
      exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (hx i).le _)
    have hweightsTsumNonneg : 0 ≤ ∑' i, bseq i := tsum_nonneg hweightsNonneg
    have hscalarNonneg : 0 ≤ scalar := by
      dsimp [scalar]
      positivity
    have hTsumBound (T : ℝ) (hT : 0 < T) :
        ∑' i, pseq T i ≤
          (Cσ * u ^ (-σ) * T ^ β) * ∑' i, bseq i := by
      let P : ℝ := Cσ * u ^ (-σ) * T ^ β
      have hP : 0 ≤ P := by dsimp [P]; positivity
      have hprofileBound (i : ι) :
          absProfile S μ v0 J ff fc 0 (u * x i * T ^ τ) ≤
            Cσ * u ^ (-σ) * x i ^ (-σ) * T ^ β := by
        have hv : 0 < u * x i * T ^ τ := mul_pos (mul_pos hu (hx i)) (zpow_pos hT τ)
        have hbase := (hCσ (u * x i * T ^ τ) hv).2
        have hp := analysisSAux_real_rpow_zpow_mul (u * x i) T (mul_pos hu (hx i)) hT τ hτ (-σ)
        calc
          absProfile S μ v0 J ff fc 0 (u * x i * T ^ τ) ≤
              Cσ * (u * x i * T ^ τ) ^ (-σ) := hbase
          _ = Cσ * u ^ (-σ) * x i ^ (-σ) * T ^ β := by
            rw [hp, Real.mul_rpow hu.le (hx i).le]
            dsimp [β, θ]
            ring_nf
      have htermBound (i : ι) : pseq T i ≤ P * bseq i := by
        have h := mul_le_mul_of_nonneg_left (hprofileBound i) (norm_nonneg (a i))
        dsimp [pseq, P, bseq]
        calc
          ‖a i‖ * absProfile S μ v0 J ff fc 0 (u * x i * T ^ τ) ≤
              ‖a i‖ * (Cσ * u ^ (-σ) * x i ^ (-σ) * T ^ β) := h
          _ = (Cσ * u ^ (-σ) * T ^ β) * (‖a i‖ * x i ^ (-σ)) := by ring
      have hupperSummable : Summable (fun i => P * bseq i) := ha.mul_left P
      have hprofileSummable : Summable (pseq T) :=
        hupperSummable.of_nonneg_of_le (fun i => by
          dsimp [pseq]
          exact mul_nonneg (norm_nonneg _) (analysisSAux_absProfile_nonneg S μ v0 J ff fc 0 _)) htermBound
      calc
        ∑' i, pseq T i ≤ ∑' i, P * bseq i := hprofileSummable.tsum_le_tsum htermBound hupperSummable
        _ = P * ∑' i, bseq i := by rw [tsum_mul_left]
    have hpoint (T : ℝ) (hT : 0 < T) : targetIntegrand T ≤ upperIntegrand T := by
      have hsum := hTsumBound T hT
      have hmul := mul_le_mul_of_nonneg_left hsum (norm_nonneg (K T))
      dsimp [targetIntegrand, upperIntegrand, scalar, w, β]
      calc
        ‖K T‖ * (∑' i, pseq T i) / T ≤
            ‖K T‖ * ((Cσ * u ^ (-σ) * T ^ (-(τ : ℝ) * σ)) * ∑' i, bseq i) / T := by
              exact div_le_div_of_nonneg_right hmul hT.le
        _ = Cσ * u ^ (-σ) * (∑' i, bseq i) * (‖K T‖ * T ^ (-(τ : ℝ) * σ) / T) := by ring
    have hleftNonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] targetIntegrand := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
      have hprof : ∀ i, 0 ≤ pseq T i := by
        intro i
        dsimp [pseq]
        exact mul_nonneg (norm_nonneg _) (analysisSAux_absProfile_nonneg S μ v0 J ff fc 0 _)
      have hsum : 0 ≤ ∑' i, pseq T i := tsum_nonneg hprof
      dsimp [targetIntegrand]
      exact div_nonneg (mul_nonneg (norm_nonneg _) hsum) (le_of_lt hT)
    have hupperIntegrable : Integrable upperIntegrand (volume.restrict (Set.Ioi (0 : ℝ))) := by
      dsimp [upperIntegrand, w, β, scalar]
      exact (hK (-(τ : ℝ) * σ)).const_mul (Cσ * u ^ (-σ) * ∑' i, bseq i)
    have hupperIntegral :
        ∫ T, upperIntegrand T ∂(volume.restrict (Set.Ioi (0 : ℝ))) =
          scalar * absMoment K (-(τ : ℝ) * σ) := by
      change ∫ T, scalar * w T ∂(volume.restrict (Set.Ioi (0 : ℝ))) = _
      rw [integral_const_mul]
      rfl
    have hIntegralBound :
        ∫ T in Set.Ioi (0 : ℝ), targetIntegrand T ∂volume ≤
          Cσ * u ^ (-σ) * absMoment K (-(τ : ℝ) * σ) * ∑' i, bseq i := by
      change ∫ T, targetIntegrand T ∂(volume.restrict (Set.Ioi (0 : ℝ))) ≤ _
      calc
        ∫ T, targetIntegrand T ∂(volume.restrict (Set.Ioi (0 : ℝ))) ≤
            ∫ T, upperIntegrand T ∂(volume.restrict (Set.Ioi (0 : ℝ))) :=
          integral_mono_of_nonneg hleftNonneg hupperIntegrable
            (by
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
              exact hpoint T hT)
        _ = scalar * absMoment K (-(τ : ℝ) * σ) := hupperIntegral
        _ = Cσ * u ^ (-σ) * absMoment K (-(τ : ℝ) * σ) * ∑' i, bseq i := by
          dsimp [scalar]
          ring
    simpa [bseq, targetIntegrand] using hIntegralBound


end AnalysisS

end ArtinPrimitiveRoots.A1.Theta

import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart012

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
open NumberField IsDedekindDomain MeasureTheory ClassFieldTheory Filter Asymptotics
open scoped ComplexOrder Topology
open Set
open scoped Classical
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section ZeroFree
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)
  (W : PoissonWeights (S := S)) (η : HeckeChar F) (U : FrequencyData S D η)
  (HA : HeckeAnalysis F) (HC : EulerCorrection R η U)

theorem zeroFreeAux_rows_principal_omittedFactors_norm_le (s : ℂ) (hs : 0 < s.re) :
    ‖∏ v ∈ S.Sf, (1 - (1 : HeckeChar F).primeValue v *
      ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))‖ ≤ 2 ^ S.Sf.card := by
  have hOne : IsOfFinOrder (1 : HeckeChar F) := by simp
  have hfactor (v : FinPlace F) :
      ‖1 - (1 : HeckeChar F).primeValue v *
        ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ ≤ 2 := by
    have hn : 0 < Ideal.absNorm v.asIdeal :=
      Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v)
    have hnreal : 1 ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hn))
    have hpow : ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ =
        (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := by
      rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hn)]
      rfl
    have hpowle : (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hnreal (by linarith)
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖(1 : HeckeChar F).primeValue v *
          ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ = 1 + ‖(1 : HeckeChar F).primeValue v‖ *
          ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ := by simp [norm_mul]
      _ ≤ 1 + 1 * 1 := by
        have hpv := zeroFreeAux_rows_primeValue_norm_le_one (1 : HeckeChar F) hOne v
        have hpow' : ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ ≤ 1 := by
          rw [hpow]
          exact hpowle
        nlinarith [norm_nonneg ((1 : HeckeChar F).primeValue v)]
      _ = 2 := by norm_num
  rw [norm_prod]
  calc
    _ ≤ ∏ _v ∈ S.Sf, (2 : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro v hv
        positivity
      · intro v hv
        exact hfactor v
    _ = 2 ^ S.Sf.card := by simp

theorem zeroFreeAux_rows_principalRegularizedLS_growth :
    ∃ AF C : ℝ, 0 ≤ AF ∧ 0 < C ∧
      ∀ s : ℂ, 3 / 1000 ≤ s.re → s.re ≤ 4 →
        ‖zeroFreeAux_rows_principalRegularizedLS (HA := HA) (S := S) s‖ ≤
          C * (2 + |s.im|) ^ AF := by
  rcases HA.2 with ⟨hAgreement, hrest⟩
  rcases hrest with ⟨hContinuation, hrest⟩
  rcases hrest with ⟨hPrincipalDiff, hrest⟩
  rcases hrest with ⟨hRegDiff, hrest⟩
  rcases hrest with ⟨hRegularization, hrest⟩
  let m0 : ClassFieldTheory.RayClassModulus F := ⟨0, ∅⟩
  let ψ0 : ClassFieldTheory.RayClassGroup m0 →* ℂˣ := 1
  obtain ⟨AF, hAF, hGrowth⟩ := Hecke.LSeriesRay_trivial_growth (K := F)
  have hAgreementRay : ∀ s : ℂ, 1 < s.re →
      HA.1.2 s = (s - 1) * Hecke.LSeriesRay ψ0 s := by
    intro s hs
    have hsne : s ≠ 1 := by
      intro h
      rw [h] at hs
      norm_num at hs
    have hHecke : HA.1.1 1 s = heckeLSeries (1 : HeckeChar F) s :=
      hAgreement 1 s hs
    have hZeta := zeroFreeAux_rows_heckeLSeries_one_eq_dedekindZeta (F := F) s hs
    have hRay : heckeLSeries (1 : HeckeChar F) s = Hecke.LSeriesRay ψ0 s := by
      calc
        _ = NumberField.dedekindZeta F s := hZeta
        _ = Hecke.LSeriesRay ψ0 s :=
          (Hecke.LSeriesRay_trivial_eq_dedekindZeta (K := F) s).symm
    calc
      HA.1.2 s = (s - 1) * HA.1.1 1 s := hRegularization s hsne
      _ = (s - 1) * heckeLSeries (1 : HeckeChar F) s := by rw [hHecke]
      _ = (s - 1) * Hecke.LSeriesRay ψ0 s := by rw [hRay]
  obtain ⟨CG, hCG, hGrowthBound⟩ := hGrowth 1 (by norm_num) (3 / 1000) (by norm_num)
  have hG := hGrowthBound m0 (fun s => HA.1.2 s) hRegDiff (by simpa [ψ0] using hAgreementRay)
  let C : ℝ := CG * 2 ^ S.Sf.card
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨AF, C, hAF, hC, ?_⟩
  intro s hslo hshi
  have hGbound : ‖HA.1.2 s‖ ≤ CG * (2 + |s.im|) ^ AF := by
    have h := hG s hslo hshi
    simpa [m0, Hecke.modulusNorm] using h
  have hFactor := zeroFreeAux_rows_principal_omittedFactors_norm_le (S := S) s
    (by linarith [hslo])
  calc
    ‖zeroFreeAux_rows_principalRegularizedLS (HA := HA) (S := S) s‖ =
        ‖HA.1.2 s‖ *
          ‖∏ v ∈ S.Sf,
            (1 - (1 : HeckeChar F).primeValue v *
              (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))‖ := by
          simp [zeroFreeAux_rows_principalRegularizedLS, norm_mul]
    _ ≤ (CG * (2 + |s.im|) ^ AF) * 2 ^ S.Sf.card :=
      mul_le_mul hGbound hFactor (norm_nonneg _) (by positivity)
    _ = C * (2 + |s.im|) ^ AF := by dsimp [C]; ring

theorem zeroFreeAux_rows_principalLS_growth_off_one :
    ∃ AF C : ℝ, 0 ≤ AF ∧ 0 < C ∧
      ∀ s : ℂ, 3 / 1000 ≤ s.re → s.re ≤ 4 → s.re ≠ 1 →
        ‖HA.LS S 1 s‖ ≤ C * (2 + |s.im|) ^ AF / |s.re - 1| := by
  obtain ⟨AF, C, hAF, hC, hGrowth⟩ := zeroFreeAux_rows_principalRegularizedLS_growth (HA := HA) (S := S)
  refine ⟨AF, C, hAF, hC, ?_⟩
  intro s hslo hshi hsne
  have hsne' : s ≠ (1 : ℂ) := by
    intro h
    apply hsne
    simpa using congrArg Complex.re h
  have hLS : HA.LS S 1 s =
      zeroFreeAux_rows_principalRegularizedLS (HA := HA) (S := S) s / (s - 1) := by
    rw [zeroFreeAux_rows_principalRegularizedLS_eq (HA := HA) (S := S) s hsne']
    field_simp [sub_ne_zero.mpr hsne']
  have hGbound := hGrowth s hslo hshi
  have hgap : 0 < |s.re - 1| := abs_pos.mpr (sub_ne_zero.mpr hsne)
  have hgapLE : |s.re - 1| ≤ ‖s - 1‖ := by
    calc
      |s.re - 1| = |(s - 1).re| := by simp
      _ ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
  have hnum : 0 ≤ C * (2 + |s.im|) ^ AF := by positivity
  calc
    ‖HA.LS S 1 s‖ =
        ‖zeroFreeAux_rows_principalRegularizedLS (HA := HA) (S := S) s‖ / ‖s - 1‖ := by
      rw [hLS, norm_div]
    _ ≤ C * (2 + |s.im|) ^ AF / ‖s - 1‖ :=
      div_le_div_of_nonneg_right hGbound (norm_nonneg _)
    _ ≤ C * (2 + |s.im|) ^ AF / |s.re - 1| :=
      div_le_div_of_nonneg_left hnum hgap hgapLE

theorem zeroFreeAux_rows_principalLS_growth_high_height :
    ∃ AF C : ℝ, 0 ≤ AF ∧ 0 < C ∧
      ∀ s : ℂ, 3 / 1000 ≤ s.re → s.re ≤ 4 → 1 ≤ |s.im| →
        ‖HA.LS S 1 s‖ ≤ C * (2 + |s.im|) ^ AF := by
  obtain ⟨AF, C, hAF, hC, hGrowth⟩ := zeroFreeAux_rows_principalRegularizedLS_growth (HA := HA) (S := S)
  refine ⟨AF, C, hAF, hC, ?_⟩
  intro s hslo hshi him
  have hsne : s ≠ (1 : ℂ) := by
    intro h
    have himEq := congrArg Complex.im h
    simp at himEq
    have hpos : 0 < |s.im| := lt_of_lt_of_le (by norm_num) him
    rw [himEq] at hpos
    norm_num at hpos
  have hLS : HA.LS S 1 s =
      zeroFreeAux_rows_principalRegularizedLS (HA := HA) (S := S) s / (s - 1) := by
    rw [zeroFreeAux_rows_principalRegularizedLS_eq (HA := HA) (S := S) s hsne]
    field_simp [sub_ne_zero.mpr hsne]
  have hden : 1 ≤ ‖s - 1‖ := by
    calc
      1 ≤ |s.im| := him
      _ = |(s - 1).im| := by simp
      _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
  have hGbound := hGrowth s hslo hshi
  calc
    ‖HA.LS S 1 s‖ =
        ‖zeroFreeAux_rows_principalRegularizedLS (HA := HA) (S := S) s‖ / ‖s - 1‖ := by
      rw [hLS, norm_div]
    _ ≤ ‖zeroFreeAux_rows_principalRegularizedLS (HA := HA) (S := S) s‖ / 1 :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden
    _ = ‖zeroFreeAux_rows_principalRegularizedLS (HA := HA) (S := S) s‖ := by simp
    _ ≤ C * (2 + |s.im|) ^ AF := hGbound

theorem zeroFreeAux_rows_laplace_reciprocal (x : ℝ) (hx : 0 < x) (t : ℝ) :
    (∫ v : ℝ in Set.Ioi 0, Complex.exp (-((x : ℂ) + t * Complex.I) * v)) =
      ((x : ℂ) + t * Complex.I)⁻¹ := by
  have hs : (x : ℂ) + t * Complex.I ≠ 0 := by
    intro h
    have hRe := congrArg Complex.re h
    simp at hRe
    linarith
  have hneg : (-((x : ℂ) + t * Complex.I)).re < 0 := by simp; linarith
  rw [integral_exp_mul_complex_Ioi (a := -((x : ℂ) + t * Complex.I)) hneg (0 : ℝ)]
  field_simp [hs] <;> simp

set_option maxHeartbeats 3000000 in
theorem zeroFreeAux_rows_vertical_gaussian_pole_pos (x : ℝ) (hx : 0 < x) :
    vertical x (fun z : ℂ => Complex.exp (z ^ 2) / z) = (1 / 2 : ℂ) := by
  let line : ℝ → ℂ := fun t => (x : ℂ) + t * Complex.I
  let F : ℝ × ℝ → ℂ := fun p => Complex.exp (line p.1 ^ 2 - line p.1 * p.2)
  let g : ℝ × ℝ → ℝ := fun p =>
    Real.exp (-p.1 ^ 2) * Real.exp (-x * p.2)
  have hT : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) (by norm_num : 0 < (1 : ℝ)))
  have hV : Integrable (fun v : ℝ => Real.exp (-x * v))
      (volume.restrict (Set.Ioi 0)) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hg : Integrable g (volume.prod (volume.restrict (Set.Ioi 0))) := by
    simpa [g, mul_assoc, mul_left_comm, mul_comm, smul_eq_mul] using hT.mul_prod hV
  have line_re (t : ℝ) : (line t).re = x := by simp [line]
  have line_im (t : ℝ) : (line t).im = t := by simp [line]
  have hReal (p : ℝ × ℝ) :
      (line p.1 ^ 2 - line p.1 * p.2).re = x ^ 2 - p.1 ^ 2 - x * p.2 := by
    calc
      _ = (line p.1).re ^ 2 - (line p.1).im ^ 2 - (line p.1).re * p.2 := by
        simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, pow_two]
      _ = _ := by rw [line_re, line_im] <;> ring
  have hFnorm (p : ℝ × ℝ) :
      ‖F p‖ = Real.exp (x ^ 2) *
        (Real.exp (-p.1 ^ 2) * Real.exp (-x * p.2)) := by
    dsimp [F]
    rw [Complex.norm_exp, hReal]
    calc
      Real.exp (x ^ 2 - p.1 ^ 2 - x * p.2) =
          Real.exp ((x ^ 2 + -(p.1 ^ 2)) + -(x * p.2)) := by
        congr 1 <;> ring
      _ = Real.exp (x ^ 2) *
          (Real.exp (-p.1 ^ 2) * Real.exp (-x * p.2)) := by
        rw [Real.exp_add, Real.exp_add]
        ring
  have hFcont : Continuous F := by fun_prop
  have hFdom : Integrable
      (fun p : ℝ × ℝ => Real.exp (x ^ 2) * g p)
      (volume.prod (volume.restrict (Set.Ioi 0))) := by
    simpa [g, mul_assoc, mul_left_comm, mul_comm, smul_eq_mul] using
      hg.const_mul (Real.exp (x ^ 2))
  have hFint : Integrable F (volume.prod (volume.restrict (Set.Ioi 0))) := by
    apply hFdom.mono' hFcont.aestronglyMeasurable
    filter_upwards [] with p
    rw [hFnorm p]
  have hPoint (t : ℝ) :
      Complex.exp (line t ^ 2) / line t = ∫ v : ℝ in Set.Ioi 0, F (t, v) := by
    calc
      _ = Complex.exp (line t ^ 2) *
          ∫ v : ℝ in Set.Ioi 0, Complex.exp (-line t * v) := by
            rw [zeroFreeAux_rows_laplace_reciprocal x hx t]
            ring
      _ = ∫ v : ℝ in Set.Ioi 0,
          Complex.exp (line t ^ 2) * Complex.exp (-line t * v) := by
            rw [← integral_const_mul]
      _ = ∫ v : ℝ in Set.Ioi 0, F (t, v) := by
            apply integral_congr_ae
            filter_upwards [] with v
            dsimp [F]
            calc
              _ = Complex.exp (line t ^ 2 + (-line t) * v) := by
                rw [← Complex.exp_add]
              _ = Complex.exp (line t ^ 2 - line t * v) := by
                congr 1
                ring_nf
  let c (v : ℝ) : ℂ := Complex.I * ((2 * x - v : ℝ) : ℂ)
  let d (v : ℝ) : ℂ := ((x ^ 2 - x * v : ℝ) : ℂ)
  have hLeftRe (t v : ℝ) :
      (line t ^ 2 - line t * v).re = x ^ 2 - t ^ 2 - x * v := by
    calc
      _ = (line t).re ^ 2 - (line t).im ^ 2 - (line t).re * v := by
        simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, pow_two]
      _ = _ := by rw [line_re, line_im] <;> ring
  have hLeftIm (t v : ℝ) :
      (line t ^ 2 - line t * v).im = (2 * x - v) * t := by
    calc
      _ = ((line t).re * (line t).im + (line t).im * (line t).re) -
          (line t).im * v := by
        simp [Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, pow_two]
      _ = _ := by rw [line_re, line_im] <;> ring
  have hcRe (v : ℝ) : (c v).re = 0 := by simp [c, Complex.mul_re]
  have hcIm (v : ℝ) : (c v).im = 2 * x - v := by simp [c, Complex.mul_im]
  have hdRe (v : ℝ) : (d v).re = x ^ 2 - x * v := by
    dsimp [d]
  have hdIm (v : ℝ) : (d v).im = 0 := by
    dsimp [d]
  have hpowRe (t : ℝ) : ((t : ℂ) ^ 2).re = t ^ 2 := by
    rw [pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hpowIm (t : ℝ) : ((t : ℂ) ^ 2).im = 0 := by
    rw [pow_two, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hRightRe (t v : ℝ) :
      ((-1 : ℂ) * (t : ℂ) ^ 2 + c v * (t : ℂ) + d v).re =
        -t ^ 2 + (x ^ 2 - x * v) := by
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, hcRe, hcIm, hdRe, hdIm, hpowRe]
  have hRightIm (t v : ℝ) :
      ((-1 : ℂ) * (t : ℂ) ^ 2 + c v * (t : ℂ) + d v).im =
        (2 * x - v) * t := by
    simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, hcRe, hcIm, hdRe, hdIm, hpowIm]
  have hArg (t v : ℝ) :
      line t ^ 2 - line t * v =
        (-1 : ℂ) * (t : ℂ) ^ 2 + c v * (t : ℂ) + d v := by
    apply Complex.ext
    · rw [hLeftRe, hRightRe]
      ring
    · rw [hLeftIm, hRightIm]
  have hc (v : ℝ) : c v = ((2 * x - v : ℝ) : ℂ) * Complex.I := by
    dsimp [c]
    ring
  have hcSq (v : ℝ) : c v ^ 2 = (-((2 * x - v) ^ 2 : ℝ) : ℂ) := by
    rw [hc v, mul_pow, Complex.I_sq]
    simp [Complex.ofReal_pow]
  have hRoot : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
    calc
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) =
          (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by rw [hhalf]
      _ = ((Real.pi ^ (1 / 2 : ℝ) : ℝ) : ℂ) :=
        (Complex.ofReal_cpow Real.pi_pos.le (1 / 2 : ℝ)).symm
      _ = (Real.sqrt Real.pi : ℂ) := by rw [Real.sqrt_eq_rpow]
  have hInner (v : ℝ) :
      (∫ t : ℝ, F (t, v)) =
        (Real.sqrt Real.pi : ℂ) * Real.exp (-(v ^ 2) / 4) := by
    have hfun : (fun t : ℝ => F (t, v)) = fun t : ℝ =>
        Complex.exp ((-1 : ℂ) * (t : ℂ) ^ 2 + c v * (t : ℂ) + d v) := by
      funext t
      dsimp [F]
      rw [hArg]
    rw [hfun]
    have hquad := integral_cexp_quadratic (b := (-1 : ℂ)) (by norm_num) (c v) (d v)
    calc
      _ = ((Real.pi : ℂ) / -(-1 : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (d v - (c v) ^ 2 / (4 * (-1 : ℂ))) := hquad
      _ = (Real.sqrt Real.pi : ℂ) * Real.exp (-(v ^ 2) / 4) := by
        have hroot' : (Real.pi : ℂ) / -(-1 : ℂ) = (Real.pi : ℂ) := by norm_num
        have harg : d v - (c v) ^ 2 / (4 * (-1 : ℂ)) =
            ((-(v ^ 2) / 4 : ℝ) : ℂ) := by
          rw [hcSq v]
          have hden : (4 : ℂ) * (-1) = ((-4 : ℝ) : ℂ) := by norm_num
          rw [hden]
          change ((x ^ 2 - x * v : ℝ) : ℂ) -
            ((-((2 * x - v) ^ 2 : ℝ) : ℂ) / ((-4 : ℝ) : ℂ)) =
              ((-(v ^ 2) / 4 : ℝ) : ℂ)
          rw [← Complex.ofReal_neg]
          rw [← Complex.ofReal_div, ← Complex.ofReal_sub]
          apply congrArg Complex.ofReal
          field_simp <;> ring
        rw [hroot', hRoot, harg, Complex.ofReal_exp]
  have hGauss :
      (∫ v : ℝ in Set.Ioi 0, Real.exp (-(1 / 4 : ℝ) * v ^ 2)) = Real.sqrt Real.pi := by
    calc
      _ = Real.sqrt (Real.pi / (1 / 4 : ℝ)) / 2 := integral_gaussian_Ioi (1 / 4 : ℝ)
      _ = Real.sqrt (4 * Real.pi) / 2 := by
        have harg : Real.pi / (1 / 4 : ℝ) = 4 * Real.pi := by field_simp <;> ring
        rw [harg]
      _ = Real.sqrt 4 * Real.sqrt Real.pi / 2 := by
        rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
      _ = Real.sqrt Real.pi := by
        have hsqrt : Real.sqrt 4 = 2 := by norm_num
        rw [hsqrt]
        ring
  have hGauss' :
      (∫ v : ℝ in Set.Ioi 0, Real.exp (-(v ^ 2) / 4)) = Real.sqrt Real.pi := by
    calc
      _ = ∫ v : ℝ in Set.Ioi 0, Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
        apply integral_congr_ae
        filter_upwards [] with v
        congr 1
        ring
      _ = Real.sqrt Real.pi := hGauss
  have hIntegral :
      (∫ t : ℝ, Complex.exp (line t ^ 2) / line t) = (Real.pi : ℂ) := by
    calc
      _ = ∫ t : ℝ, ∫ v : ℝ in Set.Ioi 0, F (t, v) := by
        apply integral_congr_ae
        filter_upwards [] with t
        exact hPoint t
      _ = ∫ v : ℝ in Set.Ioi 0, ∫ t : ℝ, F (t, v) := integral_integral_swap hFint
      _ = ∫ v : ℝ in Set.Ioi 0,
          (Real.sqrt Real.pi : ℂ) * Real.exp (-(v ^ 2) / 4) := by
        apply integral_congr_ae
        filter_upwards [] with v
        exact hInner v
      _ = (Real.sqrt Real.pi : ℂ) *
          ∫ v : ℝ in Set.Ioi 0, Real.exp (-(v ^ 2) / 4) := by
        rw [integral_const_mul, integral_complex_ofReal]
      _ = (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) := by rw [hGauss']
      _ = (Real.pi : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        calc
          Real.sqrt Real.pi * Real.sqrt Real.pi = Real.sqrt Real.pi ^ 2 := by ring
          _ = Real.pi := Real.sq_sqrt Real.pi_pos.le
  unfold vertical
  rw [hIntegral]
  field_simp [Real.pi_ne_zero] <;> ring


end ZeroFree

end ArtinPrimitiveRoots.A2

import ArtinPrimitiveRoots.Theta.AnalysisSPart006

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

/-- The Mellin transform of the theta radial profile is a positive scale times
an exponential scale and the prescribed product of shifted gamma factors. -/
theorem _root_.ArtinPrimitiveRoots.Proofs.thsol_smooth.gaussian_smoothing_part1
    [IsTotallyComplex F] (μ : ∀ v : FinPlace F, LocHaar v)
    (v0 : InfinitePlace F) (U : Set (∀ v : S.Sf, v.1.adicCompletion F))
    (hUo : IsOpen U) (hUc : IsCompact U)
    (hU1 : (1 : ∀ v : S.Sf, v.1.adicCompletion F) ∈ U)
    (hUunit : ∀ y ∈ U, ∀ v : S.Sf, Valued.v (y v) = 1)
    (cS : InfinitePlace F → ℝ) (hcS : ∀ w, 0 < cS w) :
    ∃ C₀ A₀ : ℝ, 0 < C₀ ∧ 0 < A₀ ∧ ∀ s : ℂ, -(5 / 6 : ℝ) < s.re →
      mellin (thetaV S μ v0 U cS) s = (C₀ : ℂ) * (A₀ : ℂ) ^ s *
        (Complex.Gamma (s + 5 / 6) * Complex.Gamma (s + 7 / 6)) ^ numComplex F := by
  let mU : ℝ := (Measure.pi (fun v : S.Sf => mulHaarFin (μ v.1)) U).toReal
  let A (w : InfinitePlace F) : ℝ := 4 / (cS w) ^ 2
  let B (w : InfinitePlace F) : ℝ := 2 * Real.pi / (cS w) ^ 2
  let C₀ : ℝ := mU / Real.pi * ∏ w, B w
  let A₀ : ℝ := ∏ w, A w
  have hmU : 0 < mU :=
    (ArtinPrimitiveRoots.Proofs.thsol_smooth.finite_unit_cutoff_mass
      S μ U hUo hUc hU1 hUunit).2.1
  have hA (w : InfinitePlace F) : 0 < A w :=
    div_pos (by norm_num) (pow_pos (hcS w) 2)
  have hB (w : InfinitePlace F) : 0 < B w :=
    div_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos (hcS w) 2)
  refine ⟨C₀, A₀, mul_pos (div_pos hmU Real.pi_pos)
    (Finset.prod_pos fun w _ => hB w), Finset.prod_pos (fun w _ => hA w), ?_⟩
  intro s hs
  let g : ℂ := Complex.Gamma (s + 5 / 6) * Complex.Gamma (s + 7 / 6)
  have hlocal (w : InfinitePlace F) :
      (Real.pi : ℂ) * ((2 : ℂ) ^ (2 * s + 1) * (cS w : ℂ) ^ (-2 * s - 2) *
        Complex.Gamma (s + 5 / 6) * Complex.Gamma (s + 7 / 6)) =
        (B w : ℂ) * (A w : ℂ) ^ s * g := by
    dsimp only [A, B, g]
    calc
      _ = ((Real.pi : ℂ) * ((2 : ℂ) ^ (2 * s + 1) *
          (cS w : ℂ) ^ (-2 * s - 2))) *
          (Complex.Gamma (s + 5 / 6) * Complex.Gamma (s + 7 / 6)) := by ring
      _ = _ := by rw [analysisSAux_smoothLocalNormalize (cS w) (hcS w) s]
  have hprod : (∏ w : InfinitePlace F, (Real.pi : ℂ) *
      ((2 : ℂ) ^ (2 * s + 1) * (cS w : ℂ) ^ (-2 * s - 2) *
        Complex.Gamma (s + 5 / 6) * Complex.Gamma (s + 7 / 6))) =
      ((∏ w, B w : ℝ) : ℂ) * ((∏ w, A w : ℝ) : ℂ) ^ s * g ^ numComplex F := by
    calc
      _ = ∏ w : InfinitePlace F, (B w : ℂ) * (A w : ℂ) ^ s * g := by
        apply Finset.prod_congr rfl
        intro w _
        exact hlocal w
      _ = (∏ w : InfinitePlace F, (B w : ℂ)) *
          (∏ w : InfinitePlace F, (A w : ℂ) ^ s) * ∏ _ : InfinitePlace F, g := by
        simp only [Finset.prod_mul_distrib]
      _ = _ := by
        rw [← Complex.ofReal_prod Finset.univ B,
          ← analysisSAux_smoothProdCpow A (fun w => (hA w).le) s]
        simp only [Finset.prod_const, Finset.card_univ, numComplex]
  have hm := ArtinPrimitiveRoots.Proofs.thsol_smooth.bessel_sheet_mellin
    S μ v0 U hUo hUc hU1 hUunit cS hcS s hs
  rw [hprod] at hm
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  apply mul_left_cancel₀ hπ
  rw [hm]
  change (mU : ℂ) * (((∏ w, B w : ℝ) : ℂ) * (A₀ : ℂ) ^ s * g ^ numComplex F) =
    (Real.pi : ℂ) * ((C₀ : ℂ) * (A₀ : ℂ) ^ s * g ^ numComplex F)
  dsimp only [C₀]
  rw [Complex.ofReal_mul, Complex.ofReal_div]
  field_simp [hπ]

/-- **lem:gaussian-smoothing** (03:671–775), for `U` as in `U_spec` (open compact, local units)
and `cS > 0`: (i) `V̂(s) = C₀A₀^s[Γ(s+5/6)Γ(s+7/6)]^r` for `Re s > -5/6`; (ii) a kernel `𝒦` with
`|(T∂_T)^j 𝒦| ≤ C min(T^N, T^{-N})`, `∫𝒦(T)V(uT)dT/T = P_G(u)`, and `𝒦̂(-s) = e^{s²}/V̂(s)`. C9
of `sol-gate-theta` states generic smoothness with C-infinity regularity. -/
theorem gaussian_smoothing [IsTotallyComplex F] (μ : ∀ v : FinPlace F, LocHaar v)
    (v0 : InfinitePlace F) (U : Set (∀ v : S.Sf, v.1.adicCompletion F)) (hUo : IsOpen U)
    (hUc : IsCompact U) (hU1 : (1 : ∀ v : S.Sf, v.1.adicCompletion F) ∈ U)
    (hUunit : ∀ y ∈ U, ∀ v : S.Sf, Valued.v (y v) = 1)
    (cS : InfinitePlace F → ℝ) (hcS : ∀ w, 0 < cS w) :
    ∃ (C₀ A₀ : ℝ), 0 < C₀ ∧ 0 < A₀ ∧
      (∀ s : ℂ, -(5 / 6 : ℝ) < s.re →
        mellin (fun u : ℝ => thetaV S μ v0 U cS u) s =
          (C₀ : ℂ) * (A₀ : ℂ) ^ s *
            (Complex.Gamma (s + 5 / 6) * Complex.Gamma (s + 7 / 6)) ^ numComplex F) ∧
      ∃ K : ℝ → ℂ, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K (Set.Ioi 0) ∧
        (∀ (N : ℝ) (j : ℕ), ∃ C : ℝ, ∀ T : ℝ, 0 < T →
          ‖normDerivR j K T‖ ≤ C * min (T ^ N) (T ^ (-N))) ∧
        (∀ u : ℝ, 0 < u →
          ∫ T in Set.Ioi (0 : ℝ), K T * thetaV S μ v0 U cS (u * T) / T = (PG u : ℂ)) ∧
        (∀ s : ℂ, -(5 / 6 : ℝ) < s.re →
          mellin K (-s) = Complex.exp (s ^ 2) / mellin (fun u : ℝ => thetaV S μ v0 U cS u) s) := by
  obtain ⟨C₀, A₀, hC₀, hA₀, hM⟩ :=
    ArtinPrimitiveRoots.Proofs.thsol_smooth.gaussian_smoothing_part1
      S μ v0 U hUo hUc hU1 hUunit cS hcS
  refine ⟨C₀, A₀, hC₀, hA₀, hM,
    ArtinPrimitiveRoots.Proofs.thsol_smooth.smoothingKernel C₀ A₀ (numComplex F),
    (ArtinPrimitiveRoots.Proofs.thsol_smooth.smoothing_kernel_regular
      C₀ A₀ hC₀ hA₀ _).1, ?_, ?_, ?_⟩
  · intro N j
    obtain ⟨B, _, hb⟩ := (ArtinPrimitiveRoots.Proofs.thsol_smooth.smoothing_kernel_regular
      C₀ A₀ hC₀ hA₀ _).2 N j
    exact ⟨B, hb⟩
  · intro u hu
    exact ArtinPrimitiveRoots.Proofs.thsol_smooth.smoothing_kernel_convolution
      C₀ A₀ hC₀ hA₀ (numComplex F) (thetaV S μ v0 U cS) hM u hu
  · intro s hs
    rw [(ArtinPrimitiveRoots.Proofs.thsol_smooth.smoothing_kernel_hasMellin
      C₀ A₀ hC₀ hA₀ _ s).2,
      (ArtinPrimitiveRoots.Proofs.thsol_smooth.smoothing_quotient_control
        C₀ A₀ hC₀ hA₀ _).2.1 s, hM s hs]


end AnalysisS

end ArtinPrimitiveRoots.A1.Theta

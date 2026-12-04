import ArtinPrimitiveRoots.Theta.EisPart024

set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinPrimitiveRoots.A1.Theta
open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-EIS -/

section Eis

open MeasureTheory

variable {D : FieldData F} {CE : ℕ} {condη : Ideal (𝓞 F)} {S : SData F CE condη}
  {H : HilbertData F} {A : AddCharData F}

/-- On rational arguments the archimedean character equals the finite negative-character product. -/
theorem whit_rational_character_product (D : FieldData F) (A : AddCharData F)
    (ν ξ : F) :
    Function.HasFiniteMulSupport (fun v : FinPlace F =>
      A.ψ v (-algebraMap F (v.adicCompletion F) (ν * ξ))) ∧
    psiInf ν (infEmbA ξ) =
      ∏ᶠ v : FinPlace F, A.ψ v (-algebraMap F (v.adicCompletion F) (ν * ξ)) := by
  classical
  letI : IsTotallyComplex F := D.isTotallyComplex
  have harch : psiInf ν (infEmbA ξ) =
      Complex.exp (-(2 * Real.pi * Complex.I * (Algebra.trace ℚ F (ν * ξ) : ℂ))) := by
    simpa only [psiInf, infEmbA, RingHom.pi_apply, map_mul, psiC] using
      ArtinPrimitiveRoots.Proofs.a1_dual_p.arch_product_eq_trace (ν * ξ)
  have htrace : (Algebra.trace ℚ F (-(ν * ξ)) : ℂ) =
      -(Algebra.trace ℚ F (ν * ξ) : ℂ) := by
    simp only [map_neg, Rat.cast_neg]
  have hneg : Complex.exp
      (-(2 * Real.pi * Complex.I * (Algebra.trace ℚ F (-(ν * ξ)) : ℂ))) =
        (psiInf ν (infEmbA ξ))⁻¹ := by
    rw [htrace, harch, ← Complex.exp_neg]
    congr 1
    ring
  have hc : psiInf ν (infEmbA ξ) ≠ 0 := by
    rw [harch]
    exact Complex.exp_ne_zero _
  obtain ⟨hfinite, hglobal⟩ := A.trivial_on_F (-(ν * ξ))
  have hrelation : (∏ᶠ v : FinPlace F,
      A.ψ v (-algebraMap F (v.adicCompletion F) (ν * ξ))) *
        (psiInf ν (infEmbA ξ))⁻¹ = 1 := by
    rw [hneg] at hglobal
    simpa only [map_neg] using hglobal
  refine ⟨?_, ?_⟩
  · simpa only [Function.HasFiniteMulSupport, map_neg] using hfinite
  · have h := congrArg (fun z : ℂ => z * psiInf ν (infEmbA ξ)) hrelation
    simpa only [mul_assoc, inv_mul_cancel₀ hc, mul_one, one_mul] using h.symm

/-- Dual rational ideal periods force the frequency character to be trivial locally. -/
theorem whit_local_ideal_character (D : FieldData F) (A : AddCharData F)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (ν : Fˣ) (hν : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F),
      psiInf (ν : F) (infEmbA ξ) = 1)
    (v : FinPlace F) (y : v.adicCompletion F) (hy : y ∈ idealLocalPeriods 𝔞 v) :
    A.ψ v (-((toLoc v ν : v.adicCompletion F) * y)) = 1 := by
  classical
  let I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    (toPrincipalIdeal (𝓞 F) F ν : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
  let c : FinPlace F → ℤ := fun u => FractionalIdeal.count F u I
  let e : FinPlace F → ℤ := fun u => -c u
  have hc : (Function.support c).Finite :=
    Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors I)
  have he : (Function.support e).Finite := by
    apply hc.subset
    intro u hu
    change -c u ≠ 0 at hu
    exact neg_ne_zero.mp hu
  have hnorm (u : FinPlace F) :
      absFin u (toLoc u ν : u.adicCompletion F) = (qv u) ^ (-c u) := by
    have hval : Valued.v (toLoc u ν : u.adicCompletion F) = WithZero.exp (-c u) := by
      change Valued.v ((ν : F) : u.adicCompletion F) = _
      rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      dsimp only [c, I]
      rw [FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation, neg_neg]
      exact (WithZero.exp_log ((u.valuation F).ne_zero_iff.mpr ν.ne_zero)).symm
    rw [absFin_eq_norm, FinitePlace.norm_def, hval,
      WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero u) (by simp),
      WithZero.toAdd_unzero_eq_log (by simp)]
    simp [qv]
  let x : ∀ u : FinPlace F, u.adicCompletion F := Pi.single v y
  have hx : ∀ u : FinPlace F, x u ∈ idealLocalPeriods 𝔞 u := by
    intro u
    by_cases hu : u = v
    · subst u
      simpa only [x, Pi.single_eq_same] using hy
    · have hx0 : x u = 0 := by simp [x, hu]
      rw [hx0]
      exact (idealLocalPeriods 𝔞 u).zero_mem
  obtain ⟨ξ, hξmem, happ⟩ := ideal_period_additive_approximation 𝔞 h𝔞 x hx e he
  let ε (u : FinPlace F) : u.adicCompletion F := x u - algebraMap F (u.adicCompletion F) ξ
  have herr (u : FinPlace F) :
      absFin u (ε u) ≤ (qv u) ^ c u := by
    simpa only [ε, e, neg_neg] using happ u
  have hint (u : FinPlace F) :
      -((toLoc u ν : u.adicCompletion F) * ε u) ∈ u.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers,
      ← Valued.toNormedField.norm_le_one_iff]
    calc
      ‖-((toLoc u ν : u.adicCompletion F) * ε u)‖ =
          (qv u) ^ (-c u) * absFin u (ε u) := by
        rw [norm_neg, norm_mul, ← absFin_eq_norm u (toLoc u ν : u.adicCompletion F),
          hnorm, ← absFin_eq_norm u (ε u)]
      _ ≤ (qv u) ^ (-c u) * (qv u) ^ c u :=
        mul_le_mul_of_nonneg_left (herr u)
          (zpow_nonneg (zero_lt_one.trans (qv_gt_one u)).le _)
      _ = 1 := by
        rw [← zpow_add₀ (zero_lt_one.trans (qv_gt_one u)).ne', neg_add_cancel, zpow_zero]
  have hψerr (u : FinPlace F) :
      A.ψ u (-((toLoc u ν : u.adicCompletion F) * ε u)) = 1 :=
    A.integral u _ (hint u)
  have hco (u : FinPlace F) :
      (toLoc u ν : u.adicCompletion F) = algebraMap F (u.adicCompletion F) (ν : F) := rfl
  have hpoint (u : FinPlace F) :
      A.ψ u (-((toLoc u ν : u.adicCompletion F) * x u)) =
        A.ψ u (-algebraMap F (u.adicCompletion F) ((ν : F) * ξ)) := by
    have harg : -((toLoc u ν : u.adicCompletion F) * x u) =
        -algebraMap F (u.adicCompletion F) ((ν : F) * ξ) +
          -((toLoc u ν : u.adicCompletion F) * ε u) := by
      rw [map_mul, ← hco u]
      dsimp only [ε]
      ring
    rw [harg, (A.ψ u).map_add_eq_mul, hψerr, mul_one]
  have hprod : (∏ᶠ u : FinPlace F,
      A.ψ u (-((toLoc u ν : u.adicCompletion F) * x u))) = 1 := by
    calc
      _ = ∏ᶠ u : FinPlace F,
          A.ψ u (-algebraMap F (u.adicCompletion F) ((ν : F) * ξ)) := finprod_congr hpoint
      _ = psiInf (ν : F) (infEmbA ξ) := (whit_rational_character_product D A (ν : F) ξ).2.symm
      _ = 1 := hν ξ hξmem
  have hsingle := finprod_eq_single
    (fun u : FinPlace F => A.ψ u (-((toLoc u ν : u.adicCompletion F) * x u))) v
    (by intro u hu; simp [x, hu])
  simpa only [x, Pi.single_eq_same] using hsingle.symm.trans hprod

/-- Fourier-weighted integration separates the complex coordinates of two lifts. -/
theorem whit_arch_integral_product_lifts
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (Fs : GlobalSection P G s) (t r : P.RP) (ν : F) :
    (∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
      (P.q t * nInf P x * P.q r) * psiInf (-ν) x) =
      (∏ᶠ v, G.lam v (Fs.f v (P.compF v (t * r)))) *
        ∏ w, ∫ z : ℂ, psiC (-(w.embedding ν * z)) * Fs.fC w
          (P.compC w t * nC z * P.compC w r) ∧
    (∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
      (P.q t * nInf P x * P.q r) * psiInf (-ν) x‖) =
      ‖∏ᶠ v, G.lam v (Fs.f v (P.compF v (t * r)))‖ *
        ∏ w, ∫ z : ℂ, ‖psiC (-(w.embedding ν * z)) * Fs.fC w
          (P.compC w t * nC z * P.compC w r)‖ := by
  classical
  choose rn hqn hfn hcn using fun x : InfinitePlace F → ℂ =>
    P.nS_components ((0 : ∀ v : S.Sf, v.1.adicCompletion F), x)
  have hfn1 (x : InfinitePlace F → ℂ) (v : FinPlace F) : P.compF v (rn x) = 1 := by
    simpa using hfn x v
  let R (x : InfinitePlace F → ℂ) : P.RP := t * rn x * r
  let cf : ℂ := ∏ᶠ v, G.lam v (Fs.f v (P.compF v (t * r)))
  let fc (w : InfinitePlace F) (z : ℂ) : ℂ :=
    psiC (-(w.embedding ν * z)) * Fs.fC w
      (P.compC w t * nC z * P.compC w r)
  have hq (x : InfinitePlace F → ℂ) :
      P.q (R x) = P.q t * nInf P x * P.q r := by
    simp only [R, map_mul, hqn, nInf]
  have hcompF (x : InfinitePlace F → ℂ) (v : FinPlace F) :
      P.compF v (R x) = P.compF v (t * r) := by
    simp only [R, map_mul, hfn1, mul_one]
  have hcompC (x : InfinitePlace F → ℂ) (w : InfinitePlace F) :
      P.compC w (R x) = P.compC w t * nC (x w) * P.compC w r := by
    simp only [R, map_mul, hcn, nC]
  have hscalar (x : InfinitePlace F → ℂ) :
      scalarOf P G Fs.f Fs.fC (P.q t * nInf P x * P.q r) =
        cf * ∏ w, Fs.fC w (P.compC w t * nC (x w) * P.compC w r) := by
    rw [← hq, (scalarOf_q P G Fs (R x)).2]
    simp only [cf, hcompF, hcompC]
  have hpsi (x : InfinitePlace F → ℂ) :
      psiInf (-ν) x = ∏ w, psiC (-(w.embedding ν * x w)) := by
    simp only [psiInf, map_neg, neg_mul]
  have hformula (x : InfinitePlace F → ℂ) :
      scalarOf P G Fs.f Fs.fC (P.q t * nInf P x * P.q r) * psiInf (-ν) x =
        cf * ∏ w, fc w (x w) := by
    rw [hscalar, hpsi, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro w hw
    exact mul_comm _ _
  constructor
  · change (∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
      (P.q t * nInf P x * P.q r) * psiInf (-ν) x) = cf * ∏ w, ∫ z : ℂ, fc w z
    calc
      _ = ∫ x : InfinitePlace F → ℂ, cf * ∏ w, fc w (x w) := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact hformula x
      _ = cf * ∫ x : InfinitePlace F → ℂ, ∏ w, fc w (x w) := integral_const_mul _ _
      _ = _ := by rw [integral_fintype_prod_volume_eq_prod]
  · change (∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
      (P.q t * nInf P x * P.q r) * psiInf (-ν) x‖) = ‖cf‖ * ∏ w, ∫ z : ℂ, ‖fc w z‖
    calc
      _ = ∫ x : InfinitePlace F → ℂ, ‖cf‖ * ∏ w, ‖fc w (x w)‖ := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [hformula, norm_mul, norm_prod]
      _ = ‖cf‖ * ∫ x : InfinitePlace F → ℂ, ∏ w, ‖fc w (x w)‖ := integral_const_mul _ _
      _ = _ := by
        rw [integral_fintype_prod_volume_eq_prod (fun w (z : ℂ) => ‖fc w z‖)]


end Eis

end ArtinPrimitiveRoots.A1.Theta

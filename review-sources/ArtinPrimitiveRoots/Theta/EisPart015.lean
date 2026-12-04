import ArtinPrimitiveRoots.Theta.EisPart014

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

/-- Rational unipotent representatives can be shifted to finite coordinates under global integration. -/
theorem scalarOf_finitePeriod_arch_integral
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (Fs : GlobalSection P G s) (g : P.tc.G)
    (γ : GL (Fin 2) F) (ξ : F)
    (hint : Integrable (fun x : InfinitePlace F → ℂ => scalarOf P G Fs.f Fs.fC
      (P.tc.rat (γ * upperGL ξ) * nInf P x * g))) :
    Integrable (fun x : InfinitePlace F → ℂ => scalarOf P G Fs.f Fs.fC
      (P.tc.rat γ * nFin P ξ * nInf P x * g)) ∧
    (∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
      (P.tc.rat (γ * upperGL ξ) * nInf P x * g)) =
      (∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
        (P.tc.rat γ * nFin P ξ * nInf P x * g)) ∧
    (∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
      (P.tc.rat (γ * upperGL ξ) * nInf P x * g)‖) =
      ∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
        (P.tc.rat γ * nFin P ξ * nInf P x * g)‖ := by
  have hni (y z : InfinitePlace F → ℂ) : nInf P (y + z) = nInf P y * nInf P z := by
    dsimp only [nInf]
    have hp : ((0 : ∀ v : S.Sf, v.1.adicCompletion F), y + z) =
        ((0 : ∀ v : S.Sf, v.1.adicCompletion F), y) +
          ((0 : ∀ v : S.Sf, v.1.adicCompletion F), z) := by simp
    rw [hp, ofAdd_add, map_mul]
  have hfactor (x : InfinitePlace F → ℂ) :
      P.tc.rat γ * nFin P ξ * nInf P x * g =
        P.tc.rat (γ * upperGL ξ) * nInf P (-infEmbA ξ + x) * g := by
    dsimp only [nFin]
    calc
      _ = (P.tc.rat γ * P.tc.rat (upperGL ξ)) *
          (nInf P (-infEmbA ξ) * nInf P x) * g := by group
      _ = (P.tc.rat γ * P.tc.rat (upperGL ξ)) *
          nInf P (-infEmbA ξ + x) * g := by rw [← hni]
      _ = _ := by rw [map_mul]
  have heq (x : InfinitePlace F → ℂ) :
      scalarOf P G Fs.f Fs.fC (P.tc.rat γ * nFin P ξ * nInf P x * g) =
        scalarOf P G Fs.f Fs.fC
          (P.tc.rat (γ * upperGL ξ) * nInf P (-infEmbA ξ + x) * g) := by
    rw [hfactor]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [heq] using hint.comp_add_left (-infEmbA ξ)
  · simp_rw [heq]
    exact (integral_add_left_eq_self
      (fun x : InfinitePlace F → ℂ => scalarOf P G Fs.f Fs.fC
        (P.tc.rat (γ * upperGL ξ) * nInf P x * g)) (-infEmbA ξ)).symm
  · simp_rw [heq]
    exact (integral_add_left_eq_self
      (fun x : InfinitePlace F → ℂ => ‖scalarOf P G Fs.f Fs.fC
        (P.tc.rat (γ * upperGL ξ) * nInf P x * g)‖) (-infEmbA ξ)).symm

/-- The fractional-ideal norm is the finite product of residue-field norms to valuation counts. -/
theorem fractionalIdeal_absNorm_finprod
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0) :
    (FractionalIdeal.absNorm 𝔞 : ℝ) =
      ∏ᶠ v : FinPlace F, (qv v) ^ (FractionalIdeal.count F v 𝔞) := by
  classical
  let FI := FractionalIdeal (nonZeroDivisors (𝓞 F)) F
  let d (v : FinPlace F) : ℤ := FractionalIdeal.count F v 𝔞
  let fac (v : FinPlace F) : FI := (v.asIdeal : FI) ^ d v
  let normH : FI →*₀ ℝ :=
    (Rat.castHom ℝ).toMonoidWithZeroHom.comp FractionalIdeal.absNorm
  have hd : (Function.support d).Finite :=
    Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors 𝔞)
  have hfinite : Function.HasFiniteMulSupport fac := by
    apply hd.subset
    intro v hv
    change d v ≠ 0
    intro hz
    exact hv (by simp only [fac, hz, zpow_zero])
  have hfac : (∏ᶠ v : FinPlace F, fac v) = 𝔞 :=
    FractionalIdeal.finprod_heightOneSpectrum_factorization' F h𝔞
  calc
    _ = normH (∏ᶠ v : FinPlace F, fac v) := by rw [hfac]; rfl
    _ = ∏ᶠ v : FinPlace F, normH (fac v) := normH.toMonoidHom.map_finprod hfinite
    _ = _ := by
      apply finprod_congr
      intro v
      change normH ((v.asIdeal : FI) ^ d v) = (qv v) ^ d v
      rw [map_zpow₀]
      congr 1
      change (FractionalIdeal.absNorm
        (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℝ) = qv v
      rw [FractionalIdeal.coeIdeal_absNorm (K := F)]
      simp [qv]

/-- At a fixed restricted-product lift, integration over the complex coordinates
factors, for both the scalar section and its absolute majorant. -/
theorem scalarOf_arch_integral_product
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (Fs : GlobalSection P G s) (r : P.RP) (γ : GL (Fin 2) F) :
    (∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
      (P.tc.rat γ * nInf P x * P.q r)) =
      (∏ᶠ v, G.lam v (Fs.f v (P.compF v (P.ratRP γ * r)))) *
        ∏ w, ∫ z : ℂ, Fs.fC w
          (P.compC w (P.ratRP γ) * nC z * P.compC w r) ∧
    (∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
      (P.tc.rat γ * nInf P x * P.q r)‖) =
      ‖∏ᶠ v, G.lam v (Fs.f v (P.compF v (P.ratRP γ * r)))‖ *
        ∏ w, ∫ z : ℂ, ‖Fs.fC w
          (P.compC w (P.ratRP γ) * nC z * P.compC w r)‖ := by
  classical
  choose rn hqn hfn hcn using fun x : InfinitePlace F → ℂ =>
    P.nS_components ((0 : ∀ v : S.Sf, v.1.adicCompletion F), x)
  have hfn1 (x : InfinitePlace F → ℂ) (v : FinPlace F) : P.compF v (rn x) = 1 := by
    simpa using hfn x v
  let R (x : InfinitePlace F → ℂ) : P.RP := P.ratRP γ * rn x * r
  let cf : ℂ := ∏ᶠ v, G.lam v (Fs.f v (P.compF v (P.ratRP γ * r)))
  let fc (w : InfinitePlace F) (z : ℂ) : ℂ :=
    Fs.fC w (P.compC w (P.ratRP γ) * nC z * P.compC w r)
  have hq (x : InfinitePlace F → ℂ) :
      P.q (R x) = P.tc.rat γ * nInf P x * P.q r := by
    simp only [R, map_mul, P.q_ratRP, hqn, nInf]
  have hcompF (x : InfinitePlace F → ℂ) (v : FinPlace F) :
      P.compF v (R x) = P.compF v (P.ratRP γ * r) := by
    simp only [R, map_mul, hfn1, mul_one]
  have hcompC (x : InfinitePlace F → ℂ) (w : InfinitePlace F) :
      P.compC w (R x) = P.compC w (P.ratRP γ) * nC (x w) * P.compC w r := by
    simp only [R, map_mul, hcn, nC]
  have hformula (x : InfinitePlace F → ℂ) :
      scalarOf P G Fs.f Fs.fC (P.tc.rat γ * nInf P x * P.q r) =
        cf * ∏ w, fc w (x w) := by
    rw [← hq, (scalarOf_q P G Fs (R x)).2]
    simp only [cf, fc, hcompF, hcompC]
  constructor
  · change (∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
      (P.tc.rat γ * nInf P x * P.q r)) = cf * ∏ w, ∫ z : ℂ, fc w z
    calc
      _ = ∫ x : InfinitePlace F → ℂ, cf * ∏ w, fc w (x w) := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact hformula x
      _ = cf * ∫ x : InfinitePlace F → ℂ, ∏ w, fc w (x w) := integral_const_mul _ _
      _ = _ := by rw [integral_fintype_prod_volume_eq_prod]
  · change (∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
      (P.tc.rat γ * nInf P x * P.q r)‖) = ‖cf‖ * ∏ w, ∫ z : ℂ, ‖fc w z‖
    calc
      _ = ∫ x : InfinitePlace F → ℂ, ‖cf‖ * ∏ w, ‖fc w (x w)‖ := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [hformula, norm_mul, norm_prod]
      _ = ‖cf‖ * ∫ x : InfinitePlace F → ℂ, ∏ w, ‖fc w (x w)‖ := integral_const_mul _ _
      _ = _ := by
        rw [integral_fintype_prod_volume_eq_prod (fun w (z : ℂ) => ‖fc w z‖)]

/-- A rational finite unipotent has the expected finite components and
trivial complex components in a restricted-product lift. -/
theorem nFin_components
    (P : CoverPackage D S H A) (ξ : F) :
    ∃ r : P.RP, P.q r = nFin P ξ ∧
      (∀ v : FinPlace F, P.compF v r =
        (P.loc v).n (Multiplicative.ofAdd (algebraMap F (v.adicCompletion F) ξ))) ∧
      ∀ w : InfinitePlace F, P.compC w r = 1 := by
  classical
  obtain ⟨t, hqt, hft, hct⟩ := P.nS_components
    ((0 : ∀ v : S.Sf, v.1.adicCompletion F), -infEmbA ξ)
  have hft1 (v : FinPlace F) : P.compF v t = 1 := by
    simpa using hft v
  have hupper {K : Type} [Field K] (ι : F →+* K) :
      Matrix.GeneralLinearGroup.map ι (upperGL ξ) = upperM K (ι ξ) := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.map, upperGL, upperM]
  have hcancel (z : ℂ) : upperM ℂ z * upperM ℂ (-z) = 1 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upperM, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨P.ratRP (upperGL ξ) * t, ?_, ?_, ?_⟩
  · simp only [map_mul, P.q_ratRP, hqt, nFin, nInf]
  · intro v
    rw [map_mul, hft1, mul_one, P.compF_ratRP, hupper, ← (P.loc v).sec_n]
  · intro w
    rw [map_mul, P.compC_ratRP, hupper, hct]
    change (QuotientGroup.mk (upperM ℂ (w.embedding ξ)) : PGL2 ℂ) *
      QuotientGroup.mk (upperM ℂ (-w.embedding ξ)) = 1
    rw [← QuotientGroup.mk_mul, hcancel, QuotientGroup.mk_one]


end Eis

end ArtinPrimitiveRoots.A1.Theta

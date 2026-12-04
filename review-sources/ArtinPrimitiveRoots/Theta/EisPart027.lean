import ArtinPrimitiveRoots.Theta.EisPart026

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

/-- An absolutely summable weighted ideal quotient is the normalized local Jacquet product. -/
theorem whit_bruhat_local_quotient_hasProd
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 0 < s.re)
    (Fs : GlobalSection P G s) (r : P.RP)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (hfix : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC
        (h * ((P.q r)⁻¹ * nFin P ξ * P.q r)) = scalarOf P G Fs.f Fs.fC h)
    (hΦ : ∃ g : P.tc.G, scalarOf P G Fs.f Fs.fC g ≠ 0)
    (ν : Fˣ) (hν : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F),
      psiInf (ν : F) (infEmbA ξ) = 1) (δ : Fˣ)
    (habs : Summable (fun η : F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup =>
      ‖∏ᶠ v, A.ψ v (-((toLoc v ν : v.adicCompletion F) *
          algebraMap F (v.adicCompletion F) (Quotient.out η))) *
        G.lam v (Fs.f v ((P.loc v).a (toLoc v δ) * (P.loc v).w *
          (P.loc v).n (Multiplicative.ofAdd
            (algebraMap F (v.adicCompletion F) (Quotient.out η))) * P.compF v r))‖)) :
    HasProd
      (fun v : FinPlace F =>
        ((((qv v) ^ (-FractionalIdeal.count F v 𝔞) : ℝ) : ℂ)⁻¹) *
          (((absFin v (toLoc v δ) : ℂ) ^ ((1 : ℂ) / 2 + s)) *
            ((absFin v (toLoc v ν) : ℂ) ^ (s - (1 : ℂ) / 2)) *
              G.lam v ((G.T v).σa (toLoc v δ) ((G.T v).σa (toLoc v ν)
                (jacquet (P.loc v) A (μ v)
                  (rtr ((P.loc v).a (toLoc v ν) * P.compF v r) (Fs.f v)))))))
      (∑' η : F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup,
        ∏ᶠ v, A.ψ v (-((toLoc v ν : v.adicCompletion F) *
            algebraMap F (v.adicCompletion F) (Quotient.out η))) *
          G.lam v (Fs.f v ((P.loc v).a (toLoc v δ) * (P.loc v).w *
            (P.loc v).n (Multiplicative.ofAdd
              (algebraMap F (v.adicCompletion F) (Quotient.out η))) * P.compF v r))) := by
  classical
  let Hfn : ∀ v : FinPlace F, v.adicCompletion F → ℂ := fun v y =>
    A.ψ v (-((toLoc v ν : v.adicCompletion F) * y)) *
      G.lam v (Fs.f v ((P.loc v).a (toLoc v δ) * (P.loc v).w *
        (P.loc v).n (Multiplicative.ofAdd y) * P.compF v r))
  let Q := fun v : FinPlace F => (v.adicCompletion F) ⧸ idealLocalPeriods 𝔞 v
  let Lfn : ∀ v : FinPlace F, Q v → ℂ := fun v η => Hfn v (Quotient.out η)
  let _ : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let _ : Countable (F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup) :=
    (show Function.Surjective (fun ξ : F =>
      (QuotientAddGroup.mk ξ : F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup)) from
      fun η => ⟨Quotient.out η, QuotientAddGroup.out_eq' η⟩).countable
  obtain ⟨E, _⟩ := ideal_additive_quotient_equiv 𝔞 h𝔞
  let _ : Countable (Π₀ v : FinPlace F, Q v) :=
    E.symm.injective.countable
  let _ : ∀ v : FinPlace F, Countable (Q v) := fun v =>
    (DFinsupp.single_injective (β := Q) (i := v)).countable
  obtain ⟨⟨T, hzero⟩, hseries, habstransfer⟩ :=
    whit_bruhat_ideal_quotient_reindex P G Fs r 𝔞 h𝔞 hfix hΦ ν hν δ
  have hdirect : Summable (fun a : Π₀ v : FinPlace F, Q v => ‖∏ᶠ v, Lfn v (a v)‖) :=
    habstransfer.mp habs
  have hp := dfinsupp_finprod_hasProd Lfn T hzero hdirect
  have hlocal (v : FinPlace F) :
      (∑' η : Q v, Lfn v η) =
        ((((qv v) ^ (-FractionalIdeal.count F v 𝔞) : ℝ) : ℂ)⁻¹) *
          (((absFin v (toLoc v δ) : ℂ) ^ ((1 : ℂ) / 2 + s)) *
            ((absFin v (toLoc v ν) : ℂ) ^ (s - (1 : ℂ) / 2)) *
              G.lam v ((G.T v).σa (toLoc v δ) ((G.T v).σa (toLoc v ν)
                (jacquet (P.loc v) A (μ v)
                  (rtr ((P.loc v).a (toLoc v ν) * P.compF v r) (Fs.f v)))))) := by
    let mass : ℂ := (((qv v) ^ (-FractionalIdeal.count F v 𝔞) : ℝ) : ℂ)
    let I : ℂ :=
      ((absFin v (toLoc v δ) : ℂ) ^ ((1 : ℂ) / 2 + s)) *
        ((absFin v (toLoc v ν) : ℂ) ^ (s - (1 : ℂ) / 2)) *
          G.lam v ((G.T v).σa (toLoc v δ) ((G.T v).σa (toLoc v ν)
            (jacquet (P.loc v) A (μ v)
              (rtr ((P.loc v).a (toLoc v ν) * P.compF v r) (Fs.f v)))))
    have hmass : mass ≠ 0 := by
      dsimp only [mass]
      exact_mod_cast (zpow_pos (zero_lt_one.trans (qv_gt_one v))
        (-FractionalIdeal.count F v 𝔞)).ne'
    have hc := (whit_local_bruhat_coset_hasSum P G μ hs Fs r
      𝔞 h𝔞 hfix hΦ ν hν v (toLoc v δ)).1
    change HasSum (fun η : Q v => mass * Lfn v η) I at hc
    have hd := hc.mul_left mass⁻¹
    have hsL : HasSum (Lfn v) (mass⁻¹ * I) := by
      simpa only [← mul_assoc, inv_mul_cancel₀ hmass, one_mul] using hd
    exact hsL.tsum_eq
  simp only [hlocal] at hp
  rw [← hseries] at hp
  exact hp

/-- Extract the ideal norm and cancel the rational Hilbert phase in the Jacquet product. -/
theorem whit_bruhat_product_normalization
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ}
    (Fs : GlobalSection P G s) (r : P.RP)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (ν δ : Fˣ) {z : ℂ}
    (hz : HasProd (fun v : FinPlace F =>
      ((((qv v) ^ (-FractionalIdeal.count F v 𝔞) : ℝ) : ℂ)⁻¹) *
        (((absFin v (toLoc v δ) : ℂ) ^ ((1 : ℂ) / 2 + s)) *
          ((absFin v (toLoc v ν) : ℂ) ^ (s - (1 : ℂ) / 2)) *
            G.lam v ((G.T v).σa (toLoc v δ) ((G.T v).σa (toLoc v ν)
              (jacquet (P.loc v) A (μ v)
                (rtr ((P.loc v).a (toLoc v ν) * P.compF v r) (Fs.f v))))))) z) :
    z = ((FractionalIdeal.absNorm 𝔞 : ℝ) : ℂ) *
      (∏ᶠ v : FinPlace F, (absFin v (toLoc v δ) : ℂ) ^ ((1 : ℂ) / 2 + s)) *
      (∏ᶠ v : FinPlace F, (absFin v (toLoc v ν) : ℂ) ^ (s - (1 : ℂ) / 2)) *
      (∏ᶠ v : FinPlace F, G.lam v ((G.T v).σa (toLoc v (δ * ν))
        (jacquet (P.loc v) A (μ v)
          (rtr ((P.loc v).a (toLoc v ν) * P.compF v r) (Fs.f v))))) := by
  classical
  let β : FinPlace F → ℂ := fun v => G.lam v
    ((G.T v).σa (toLoc v (δ * ν))
      (jacquet (P.loc v) A (μ v)
        (rtr ((P.loc v).a (toLoc v ν) * P.compF v r) (Fs.f v))))
  let φ : FinPlace F → ℂ := fun v =>
    ((muThree D (H.hilb v (toLoc v δ) (toLoc v ν)) : ℂˣ) : ℂ)
  let m : FinPlace F → ℂ := fun v =>
    (((qv v) ^ (FractionalIdeal.count F v 𝔞) : ℝ) : ℂ)
  let p : FinPlace F → ℂ := fun v =>
    (absFin v (toLoc v δ) : ℂ) ^ ((1 : ℂ) / 2 + s)
  let q : FinPlace F → ℂ := fun v =>
    (absFin v (toLoc v ν) : ℂ) ^ (s - (1 : ℂ) / 2)
  let a : FinPlace F → ℂ := fun v => m v * (p v * q v * (φ v * β v))
  change z = ((FractionalIdeal.absNorm 𝔞 : ℝ) : ℂ) *
    (∏ᶠ v, p v) * (∏ᶠ v, q v) * (∏ᶠ v, β v)
  let R : P.RP := P.ratRP (diagGL ν) * r
  have hcompF (v : FinPlace F) : P.compF v R =
      (P.loc v).a (toLoc v ν) * P.compF v r := by
    dsimp only [R]
    rw [map_mul, P.compF_ratRP, eisAux_scalar_glMap_diagGL, (P.loc v).sec_a]
    rfl
  have hβ : Function.HasFiniteMulSupport β := by
    have hh := whit_finite_mulSupport P G μ Fs R (δ * ν)
    simpa only [Function.HasFiniteMulSupport, β, hcompF] using hh
  have hlocal (v : FinPlace F) :
      G.lam v ((G.T v).σa (toLoc v δ) ((G.T v).σa (toLoc v ν)
        (jacquet (P.loc v) A (μ v)
          (rtr ((P.loc v).a (toLoc v ν) * P.compF v r) (Fs.f v))))) =
        φ v * β v := by
    let J := jacquet (P.loc v) A (μ v)
      (rtr ((P.loc v).a (toLoc v ν) * P.compF v r) (Fs.f v))
    have h := congrArg (fun f : (G.T v).V →ₗ[ℂ] (G.T v).V => G.lam v (f J))
      ((G.T v).σa_mul (toLoc v δ) (toLoc v ν))
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
      smul_eq_mul, map_mul, φ, β, J] using h
  let ev : rootsOfUnity 6 F →* ℂ :=
    { toFun := fun ζ => ((muThree D ζ : ℂˣ) : ℂ)
      map_one' := by simp [muThree]
      map_mul' := by intros; simp [muThree, map_mul, mul_pow] }
  obtain ⟨hHilb, hHilbprod⟩ := H.product_formula δ ν
  have hφ : Function.HasFiniteMulSupport φ := by
    apply hHilb.subset
    intro v hv
    change H.hilb v (toLoc v δ) (toLoc v ν) ≠ 1
    intro hone
    exact hv (by change ev (H.hilb v (toLoc v δ) (toLoc v ν)) = 1; rw [hone, ev.map_one])
  have hφprod : (∏ᶠ v, φ v) = 1 := by
    calc
      _ = ev (∏ᶠ v, H.hilb v (toLoc v δ) (toLoc v ν)) :=
        (ev.map_finprod hHilb).symm
      _ = 1 := by rw [hHilbprod, ev.map_one]
  have hm (v : FinPlace F) :
      ((((qv v) ^ (-FractionalIdeal.count F v 𝔞) : ℝ) : ℂ)⁻¹) = m v := by
    simp only [m, zpow_neg, Complex.ofReal_inv, inv_inv]
  have hcounts : (Function.support (fun v : FinPlace F =>
      FractionalIdeal.count F v 𝔞)).Finite :=
    Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors 𝔞)
  have hmfinite : Function.HasFiniteMulSupport m := by
    apply hcounts.subset
    intro v hv
    change FractionalIdeal.count F v 𝔞 ≠ 0
    intro hc
    exact hv (by simp only [m, hc, zpow_zero, Complex.ofReal_one])
  have hreal (d : Fˣ) : Function.HasFiniteMulSupport
      (fun v : FinPlace F => absFin v (toLoc v d)) := by
    have hn : Function.HasFiniteMulSupport
        (fun v : FinPlace F => ‖FinitePlace.embedding v (d : F)‖) := by
      simpa using finitePlace_mk_hasFiniteMulSupport (Units.ne_zero d)
    have heq (v : FinPlace F) :
        absFin v (toLoc v d) = ‖FinitePlace.embedding v (d : F)‖ := by
      simpa [toLoc] using absFin_algebraMap v (d : F)
    simpa only [heq] using hn
  have hpow (d : Fˣ) (t : ℂ) : Function.HasFiniteMulSupport
      (fun v : FinPlace F => (absFin v (toLoc v d) : ℂ) ^ t) := by
    apply (hreal d).subset
    intro v hv
    change absFin v (toLoc v d) ≠ 1
    intro hone
    exact hv (by
      change (absFin v (toLoc v d) : ℂ) ^ t = 1
      rw [hone, Complex.ofReal_one, Complex.one_cpow])
  have hp : Function.HasFiniteMulSupport p := hpow δ _
  have hq : Function.HasFiniteMulSupport q := hpow ν _
  have hafinite : Function.HasFiniteMulSupport a :=
    hmfinite.mul ((hp.mul hq).mul (hφ.mul hβ))
  have hz' : HasProd (fun v => a v * (1 : ℂ)) z := by
    convert hz using 1
    funext v
    rw [hm, hlocal]
    dsimp only [a, p, q]
    rw [mul_one]
  have hmprod : (∏ᶠ v, m v) = ((FractionalIdeal.absNorm 𝔞 : ℝ) : ℂ) := by
    have hfinite : Function.HasFiniteMulSupport (fun v : FinPlace F =>
        ((qv v) ^ (FractionalIdeal.count F v 𝔞) : ℝ)) := by
      apply hcounts.subset
      intro v hv
      change FractionalIdeal.count F v 𝔞 ≠ 0
      intro hc
      exact hv (by simp only [hc, zpow_zero])
    calc
      (∏ᶠ v, m v) = Complex.ofRealHom.toMonoidHom
          (∏ᶠ v : FinPlace F, (qv v) ^ (FractionalIdeal.count F v 𝔞)) :=
        (Complex.ofRealHom.toMonoidHom.map_finprod hfinite).symm
      _ = ((FractionalIdeal.absNorm 𝔞 : ℝ) : ℂ) := by
        rw [← fractionalIdeal_absNorm_finprod 𝔞 h𝔞]
        rfl
  have haprod : (∏ᶠ v, a v) =
      ((FractionalIdeal.absNorm 𝔞 : ℝ) : ℂ) *
        ((∏ᶠ v, p v) * (∏ᶠ v, q v) * (∏ᶠ v, β v)) := by
    dsimp only [a]
    rw [finprod_mul_distrib (f := m) (g := fun v => p v * q v * (φ v * β v))
        hmfinite ((hp.mul hq).mul (hφ.mul hβ)),
      finprod_mul_distrib (f := fun v => p v * q v) (g := fun v => φ v * β v)
        (hp.mul hq) (hφ.mul hβ),
      finprod_mul_distrib hp hq, finprod_mul_distrib hφ hβ,
      hmprod, hφprod, one_mul]
  calc
    z = (∏ᶠ v, a v) * ∏' _ : FinPlace F, (1 : ℂ) :=
      hasProd_finite_factor_tprod a (fun _ => 1) hafinite hz'
    _ = _ := by rw [tprod_one, mul_one, haprod]; ac_rfl


end Eis

end ArtinPrimitiveRoots.A1.Theta

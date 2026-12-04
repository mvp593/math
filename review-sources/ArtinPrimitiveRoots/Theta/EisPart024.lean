import ArtinPrimitiveRoots.Theta.EisPart023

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

/-- Ideal-period tiling preserves a Fourier character trivial on the period lattice. -/
theorem whit_bigCell_unfold_periods
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (hs : 1 / 2 < s.re) (Fs : GlobalSection P G s) (g : P.tc.G)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
    (hfix : ∀ α ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC (h * (g⁻¹ * nFin P α * g)) = scalarOf P G Fs.f Fs.fC h)
    (K : Set (InfinitePlace F → ℂ)) (hK : IsCompact K)
    (B : Set (InfinitePlace F → ℂ)) (hB : MeasurableSet B) (hBK : B ⊆ K)
    (hBd : IsAddFundamentalDomain
      ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) B volume)
    (ν : Fˣ) (hν : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F),
      psiInf (ν : F) (infEmbA ξ) = 1)
    (δ : Fˣ ⧸ G.Δ) :
    (∀ η : F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup,
      Integrable (fun x : InfinitePlace F → ℂ => scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out δ) * weylGL * upperGL (Quotient.out η)) *
          nInf P x * g) * psiInf (-(ν : F)) x)) ∧
    Summable (fun η : F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup =>
      ∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out δ) * weylGL * upperGL (Quotient.out η)) *
          nInf P x * g)‖) ∧
    (∑' ξ : F, ∫ x in B, scalarOf P G Fs.f Fs.fC
      (P.tc.rat (diagGL (Quotient.out δ) * weylGL * upperGL ξ) * nInf P x * g) *
        psiInf (-(ν : F)) x) =
      ∑' η : F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup,
        ∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
          (P.tc.rat (diagGL (Quotient.out δ) * weylGL * upperGL (Quotient.out η)) *
            nInf P x * g) * psiInf (-(ν : F)) x := by
  classical
  let : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let J := (𝔞 : Submodule (𝓞 F) F).toAddSubgroup
  let Q := F ⧸ J
  let base (ξ : F) (x : InfinitePlace F → ℂ) : ℂ := scalarOf P G Fs.f Fs.fC
    (P.tc.rat (diagGL (Quotient.out δ) * weylGL * upperGL ξ) * nInf P x * g)
  let f (ξ : F) (x : InfinitePlace F → ℂ) : ℂ :=
    base ξ x * psiInf (-(ν : F)) x
  obtain ⟨hχcont, hχnorm, hχadd, _, _⟩ :=
    whit_psiInf_character (-(ν : F)) (neg_ne_zero.mpr ν.ne_zero)
  have hnorm (ξ : F) (x : InfinitePlace F → ℂ) : ‖f ξ x‖ = ‖base ξ x‖ := by
    simp only [f, norm_mul, hχnorm, mul_one]
  have hνneg (ξ : F) (hξ : ξ ∈ (𝔞 : Submodule (𝓞 F) F)) :
      psiInf (-(ν : F)) (infEmbA ξ) = 1 := by
    simpa only [psiInf, infEmbA, RingHom.pi_apply, map_neg, neg_mul, mul_neg] using
      hν (-ξ) ((𝔞 : Submodule (𝓞 F) F).neg_mem hξ)
  obtain ⟨e, _, hbig⟩ := rational_bruhat_coset_equiv P G
  obtain ⟨_, habs, _⟩ := eisenstein_integral_tsum_on_compact P G hs Fs g K hK B hB hBK
  have hrep (ξ : F) (x : InfinitePlace F → ℂ) :
      scalarOf P G Fs.f Fs.fC
        (P.tc.rat (Quotient.out (e (Sum.inr (δ, ξ)))) * nInf P x * g) = base ξ x := by
    let γ := diagGL (Quotient.out δ) * weylGL * upperGL ξ
    have hb : γ * (Quotient.out (e (Sum.inr (δ, ξ))))⁻¹ ∈ Bstar G :=
      QuotientGroup.rightRel_apply.mp
        (Quotient.exact ((Quotient.out_eq (e (Sum.inr (δ, ξ)))).trans (hbig δ ξ)))
    dsimp only [base]
    simpa only [γ, map_mul, map_inv, mul_assoc, inv_mul_cancel_left] using
      ((scalarOf_invariance P G Fs).1 (γ * (Quotient.out (e (Sum.inr (δ, ξ))))⁻¹) hb
        (P.tc.rat (Quotient.out (e (Sum.inr (δ, ξ)))) * (nInf P x * g))).symm
  have hrepNorm (ξ : F) :
      (∫ x in B, ‖scalarOf P G Fs.f Fs.fC
        (P.tc.rat (Quotient.out (e (Sum.inr (δ, ξ)))) * nInf P x * g)‖) =
        ∫ x in B, ‖f ξ x‖ := by
    simp_rw [hnorm]
    apply integral_congr_ae
    filter_upwards [] with x
    exact congrArg norm (hrep ξ x)
  have hinj : Function.Injective (fun ξ : F => e (Sum.inr (δ, ξ))) :=
    e.injective.comp (Sum.inr_injective.comp (Prod.mk_right_injective δ))
  have hnormSeries : Summable (fun ξ : F => ∫ x in B, ‖f ξ x‖) :=
    (habs.comp_injective hinj).congr hrepNorm
  have hcomplexSeries : Summable (fun ξ : F => ∫ x in B, f ξ x) :=
    hnormSeries.of_norm_bounded fun ξ => norm_integral_le_integral_norm _
  have hcont (ξ : F) : Continuous (f ξ) :=
    (scalarOf_unipotent_continuous P G Fs g
      (diagGL (Quotient.out δ) * weylGL * upperGL ξ)).mul hχcont
  have hupper (u v : F) : upperGL (u + v) = upperGL u * upperGL v := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upperGL, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  have hbasePeriod (ξ : F) (α : J) (x : InfinitePlace F → ℂ) :
      base (ξ + (α : F)) x = base ξ (infEmbA (α : F) + x) := by
    dsimp only [base]
    have hm : diagGL (Quotient.out δ) * weylGL * upperGL (ξ + (α : F)) =
        (diagGL (Quotient.out δ) * weylGL * upperGL ξ) * upperGL (α : F) := by
      simp only [hupper, mul_assoc]
    rw [hm]
    exact scalarOf_rational_period_translate P G Fs g
      (diagGL (Quotient.out δ) * weylGL * upperGL ξ) (α : F) x
      (hfix (α : F) α.property)
  have hperiod (ξ : F) (α : J) (x : InfinitePlace F → ℂ) :
      f (ξ + (α : F)) x = f ξ (infEmbA (α : F) + x) := by
    dsimp only [f]
    rw [hbasePeriod, hχadd, hνneg (α : F) α.property, one_mul]
  let r (p : Q × J) : F := Quotient.out p.1 + (p.2 : F)
  have hrclass (p : Q × J) : (QuotientAddGroup.mk (r p) : Q) = p.1 := by
    calc
      _ = QuotientAddGroup.mk (Quotient.out p.1) := by
        apply QuotientAddGroup.eq_iff_sub_mem.mpr
        have hd : r p - Quotient.out p.1 = (p.2 : F) := by dsimp only [r]; abel
        simpa only [hd] using p.2.property
      _ = p.1 := QuotientAddGroup.out_eq' p.1
  have hrbij : Function.Bijective r := by
    constructor
    · intro p q hpq
      have hq : p.1 = q.1 := by
        calc
          p.1 = (QuotientAddGroup.mk (r p) : Q) := (hrclass p).symm
          _ = QuotientAddGroup.mk (r q) := congrArg (fun z : F => (QuotientAddGroup.mk z : Q)) hpq
          _ = q.1 := hrclass q
      have ha : p.2 = q.2 := by
        apply Subtype.ext
        dsimp only [r] at hpq
        rw [hq] at hpq
        exact add_left_cancel hpq
      exact Prod.ext hq ha
    · intro ξ
      let η : Q := QuotientAddGroup.mk ξ
      have ha : ξ - Quotient.out η ∈ J :=
        QuotientAddGroup.eq_iff_sub_mem.mp ((QuotientAddGroup.out_eq' η).symm)
      refine ⟨(η, ⟨ξ - Quotient.out η, ha⟩), ?_⟩
      change Quotient.out η + (ξ - Quotient.out η) = ξ
      abel
  let ep : F ≃ Q × J := (Equiv.ofBijective r hrbij).symm
  have hep (p : Q × J) : ep.symm p = Quotient.out p.1 + (p.2 : F) := rfl
  have hpairNorm : Summable (fun p : Q × J =>
      ∫ x in B, ‖f (Quotient.out p.1 + (p.2 : F)) x‖) := by
    simpa only [Function.comp_def, hep] using hnormSeries.comp_injective ep.symm.injective
  have hshiftNorm (p : Q × J) :
      (∫ x in B, ‖f (Quotient.out p.1 + (p.2 : F)) x‖) =
        ∫ x in B, ‖f (Quotient.out p.1) (infEmbA (p.2 : F) + x)‖ := by
    apply integral_congr_ae
    filter_upwards [] with x
    exact congrArg norm (hperiod (Quotient.out p.1) p.2 x)
  have htranslatedNorm : Summable (fun p : Q × J =>
      ∫ x in B, ‖f (Quotient.out p.1) (infEmbA (p.2 : F) + x)‖) :=
    hpairNorm.congr hshiftNorm
  have ht (η : Q) : Integrable (f (Quotient.out η)) ∧
      (∫ x : InfinitePlace F → ℂ, f (Quotient.out η) x) =
        ∑' α : J, ∫ x in B, f (Quotient.out η) (infEmbA (α : F) + x) :=
    ideal_domain_integral_tiling 𝔞 K hK B hB hBK hBd
      (f (Quotient.out η)) (hcont (Quotient.out η)) (htranslatedNorm.prod_factor η)
  have hpairComplex : Summable (fun p : Q × J => ∫ x in B, f (ep.symm p) x) :=
    hcomplexSeries.comp_injective ep.symm.injective
  refine ⟨?_, ?_, ?_⟩
  · intro η
    exact (ht η).1
  · exact (eisenstein_bigCell_unfold_periods P G hs Fs g 𝔞 hfix
      K hK B hB hBK hBd δ).2.1
  · change (∑' ξ : F, ∫ x in B, f ξ x) =
      ∑' η : Q, ∫ x : InfinitePlace F → ℂ, f (Quotient.out η) x
    calc
      _ = ∑' p : Q × J, ∫ x in B, f (ep.symm p) x := (ep.symm.tsum_eq _).symm
      _ = ∑' η : Q, ∑' α : J, ∫ x in B, f (ep.symm (η, α)) x := hpairComplex.tsum_prod
      _ = _ := by
        apply tsum_congr
        intro η
        calc
          _ = ∑' α : J, ∫ x in B, f (Quotient.out η) (infEmbA (α : F) + x) := by
            apply tsum_congr
            intro α
            rw [hep]
            apply integral_congr_ae
            filter_upwards [] with x
            exact hperiod (Quotient.out η) α x
          _ = _ := (ht η).2.symm

/-- Shifting a rational unipotent to finite coordinates records its Fourier character. -/
theorem whit_finitePeriod_arch_integral
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (Fs : GlobalSection P G s) (g : P.tc.G)
    (γ : GL (Fin 2) F) (ξ : F) (ν : Fˣ)
    (hint : Integrable (fun x : InfinitePlace F → ℂ => scalarOf P G Fs.f Fs.fC
      (P.tc.rat (γ * upperGL ξ) * nInf P x * g) * psiInf (-(ν : F)) x)) :
    Integrable (fun x : InfinitePlace F → ℂ => scalarOf P G Fs.f Fs.fC
      (P.tc.rat γ * nFin P ξ * nInf P x * g) * psiInf (-(ν : F)) x) ∧
    (∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
      (P.tc.rat (γ * upperGL ξ) * nInf P x * g) * psiInf (-(ν : F)) x) =
      psiInf (ν : F) (infEmbA ξ) *
        (∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
          (P.tc.rat γ * nFin P ξ * nInf P x * g) * psiInf (-(ν : F)) x) := by
  classical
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
  obtain ⟨_, hχnorm, hχadd, _, _⟩ :=
    whit_psiInf_character (-(ν : F)) (neg_ne_zero.mpr ν.ne_zero)
  have hsign : psiInf (-(ν : F)) (-infEmbA ξ) = psiInf (ν : F) (infEmbA ξ) := by
    simp only [psiInf, map_neg, Pi.neg_apply, neg_mul, mul_neg, neg_neg]
  let c : ℂ := psiInf (ν : F) (infEmbA ξ)
  have hcnorm : ‖c‖ = 1 := by
    dsimp only [c]
    rw [← hsign]
    exact hχnorm (-infEmbA ξ)
  have hc : c ≠ 0 := by
    intro h
    simpa only [h, norm_zero, zero_ne_one] using hcnorm
  let rationalKernel (x : InfinitePlace F → ℂ) : ℂ :=
    scalarOf P G Fs.f Fs.fC
      (P.tc.rat (γ * upperGL ξ) * nInf P x * g) * psiInf (-(ν : F)) x
  let finiteKernel (x : InfinitePlace F → ℂ) : ℂ :=
    scalarOf P G Fs.f Fs.fC
      (P.tc.rat γ * nFin P ξ * nInf P x * g) * psiInf (-(ν : F)) x
  have hshift (x : InfinitePlace F → ℂ) :
      rationalKernel (-infEmbA ξ + x) = c * finiteKernel x := by
    dsimp only [rationalKernel, finiteKernel, c]
    rw [hfactor, hχadd, hsign]
    ring
  have hrightfun : finiteKernel =
      fun x : InfinitePlace F → ℂ => c⁻¹ * rationalKernel (-infEmbA ξ + x) := by
    funext x
    rw [hshift, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hleft : Integrable rationalKernel := hint
  have hright : Integrable finiteKernel := by
    rw [hrightfun]
    exact (hleft.comp_add_left (-infEmbA ξ)).const_mul c⁻¹
  change Integrable finiteKernel ∧
    (∫ x : InfinitePlace F → ℂ, rationalKernel x) =
      c * ∫ x : InfinitePlace F → ℂ, finiteKernel x
  refine ⟨hright, ?_⟩
  calc
    _ = ∫ x : InfinitePlace F → ℂ, rationalKernel (-infEmbA ξ + x) :=
      (integral_add_left_eq_self rationalKernel (-infEmbA ξ)).symm
    _ = ∫ x : InfinitePlace F → ℂ, c * finiteKernel x := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hshift
    _ = _ := integral_const_mul c finiteKernel


end Eis

end ArtinPrimitiveRoots.A1.Theta

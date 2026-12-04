import ArtinPrimitiveRoots.Theta.EisPart029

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

/-- Period tiling and local Fourier integrals evaluate the weighted big-cell sum. -/
theorem whit_bigCell_jacquet (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 1 / 2 < s.re)
    (Fs : GlobalSection P G s) (g : P.tc.G)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (hfix : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC (h * (g⁻¹ * nFin P ξ * g)) = scalarOf P G Fs.f Fs.fC h)
    (B : Set (InfinitePlace F → ℂ)) (hB : MeasurableSet B) (hBc : IsCompact (closure B))
    (hBd : IsAddFundamentalDomain
      ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) B volume)
    (ν : Fˣ) (hν : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), psiInf (ν : F) (infEmbA ξ) = 1)
    (x : P.RP) (hx : P.q x = P.tc.rat (diagGL ν) * g) :
    ((volume B).toReal)⁻¹ * ∑' p : (Fˣ ⧸ G.Δ) × F, ∫ u in B,
      scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out p.1) * weylGL * upperGL p.2) * nInf P u * g) *
          psiInf (-(ν : F)) u =
      (κF F)⁻¹ * ∑' δ, whitLiftTerm P G μ Fs x δ := by
  classical
  by_cases hΦ : ∃ h : P.tc.G, scalarOf P G Fs.f Fs.fC h ≠ 0
  · letI : G.Δ.Normal := Subgroup.normal_of_isMulCommutative G.Δ
    letI : CommGroup (Fˣ ⧸ G.Δ) := QuotientGroup.Quotient.commGroup G.Δ
    obtain ⟨r, hr⟩ := P.q_surj g
    let Q := Fˣ ⧸ G.Δ
    let Rν : P.RP := P.ratRP (diagGL ν) * r
    let kernel (p : Q × F) (u : InfinitePlace F → ℂ) : ℂ :=
      scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out p.1) * weylGL * upperGL p.2) * nInf P u * g) *
          psiInf (-(ν : F)) u
    let I (p : Q × F) : ℂ := ∫ u in B, kernel p u
    let c : ℂ := (((volume B).toReal)⁻¹ : ℝ)
    have hχnorm : ∀ u : InfinitePlace F → ℂ, ‖psiInf (-(ν : F)) u‖ = 1 :=
      (whit_psiInf_character (-(ν : F)) (neg_ne_zero.mpr ν.ne_zero)).2.1
    obtain ⟨_, habs0, _⟩ := eisenstein_integral_tsum_on_compact P G hs Fs g
      (closure B) hBc B hB subset_closure
    obtain ⟨e, _, hbig⟩ := rational_bruhat_coset_equiv P G
    have hrep (p : Q × F) (u : InfinitePlace F → ℂ) :
        scalarOf P G Fs.f Fs.fC
          (P.tc.rat (Quotient.out (e (Sum.inr p))) * nInf P u * g) =
        scalarOf P G Fs.f Fs.fC
          (P.tc.rat (diagGL (Quotient.out p.1) * weylGL * upperGL p.2) * nInf P u * g) := by
      let γ := diagGL (Quotient.out p.1) * weylGL * upperGL p.2
      have hb : γ * (Quotient.out (e (Sum.inr p)))⁻¹ ∈ Bstar G :=
        QuotientGroup.rightRel_apply.mp
          (Quotient.exact ((Quotient.out_eq (e (Sum.inr p))).trans (hbig p.1 p.2)))
      simpa only [γ, map_mul, map_inv, mul_assoc, inv_mul_cancel_left] using
        ((scalarOf_invariance P G Fs).1 (γ * (Quotient.out (e (Sum.inr p)))⁻¹) hb
          (P.tc.rat (Quotient.out (e (Sum.inr p))) * (nInf P u * g))).symm
    have habs : Summable (fun p : Q × F => ∫ u in B, ‖kernel p u‖) := by
      refine (habs0.comp_injective (e.injective.comp Sum.inr_injective)).congr ?_
      intro p
      apply integral_congr_ae
      filter_upwards [] with u
      simp only [kernel, norm_mul, hχnorm, mul_one]
      exact congrArg norm (hrep p u)
    have hpairI : Summable I := habs.of_norm_bounded fun p =>
      norm_integral_le_integral_norm _
    have houter : Summable (fun δ : Q => ∑' ξ : F, I (δ, ξ)) := hpairI.prod
    have hfixR : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
        scalarOf P G Fs.f Fs.fC (h * ((P.q r)⁻¹ * nFin P ξ * P.q r)) =
          scalarOf P G Fs.f Fs.fC h := by
      simpa only [hr] using hfix
    have hquot (δ : Q) : c * (∑' ξ : F, I (δ, ξ)) =
        (κF F)⁻¹ * whitLiftTerm P G μ Fs Rν (δ * QuotientGroup.mk ν) := by
      simpa only [c, I, kernel, Rν, hr] using
        whit_bigCell_quotient P G μ hs Fs r 𝔞 h𝔞 hfixR hΦ B hB hBc hBd ν hν δ
    let m : Q ≃ Q :=
      { toFun := fun δ => δ * QuotientGroup.mk ν
        invFun := fun δ => δ * (QuotientGroup.mk ν)⁻¹
        left_inv := by intro δ; group
        right_inv := by intro δ; group }
    have hqR : P.q Rν = P.q x := by
      simp only [Rν, map_mul, P.q_ratRP, hr, hx]
    change c * (∑' p : Q × F, I p) = (κF F)⁻¹ * ∑' δ, whitLiftTerm P G μ Fs x δ
    rw [hpairI.tsum_prod]
    calc
      _ = ∑' δ : Q, c * (∑' ξ : F, I (δ, ξ)) := (houter.tsum_mul_left c).symm
      _ = ∑' δ : Q, (κF F)⁻¹ * whitLiftTerm P G μ Fs Rν (δ * QuotientGroup.mk ν) :=
        tsum_congr hquot
      _ = (κF F)⁻¹ * ∑' δ : Q, whitLiftTerm P G μ Fs Rν (δ * QuotientGroup.mk ν) :=
        tsum_mul_left
      _ = (κF F)⁻¹ * ∑' δ : Q, whitLiftTerm P G μ Fs Rν δ := by
        apply congrArg (fun z : ℂ => (κF F)⁻¹ * z)
        exact m.tsum_eq (whitLiftTerm P G μ Fs Rν)
      _ = whittakerE P G μ Fs (P.q Rν) := (whit_atLift P G μ hs Fs Rν).symm
      _ = whittakerE P G μ Fs (P.q x) := by rw [hqR]
      _ = _ := whit_atLift P G μ hs Fs x
  · have hzero : ∀ h : P.tc.G, scalarOf P G Fs.f Fs.fC h = 0 := by
      push_neg at hΦ
      exact hΦ
    have hW (δ : Fˣ ⧸ G.Δ) : whitLiftTerm P G μ Fs x δ = 0 :=
      whitLiftTerm_eq_zero_of_scalarOf_eq_zero P G μ hs Fs hzero x δ
    simp only [hzero, zero_mul, integral_zero, tsum_zero, mul_zero, hW]

/-- The small cell vanishes and the big cell tiles the archimedean integral. -/
theorem whit_unfold_integral (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 1 / 2 < s.re)
    (Fs : GlobalSection P G s) (g : P.tc.G)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (hfix : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC (h * (g⁻¹ * nFin P ξ * g)) = scalarOf P G Fs.f Fs.fC h)
    (Pd : Set (InfinitePlace F → ℂ))
    (hPd : IsAddFundamentalDomain
      ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) Pd volume)
    (ν : Fˣ) (hν : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), psiInf (ν : F) (infEmbA ξ) = 1)
    (x : P.RP) (hx : P.q x = P.tc.rat (diagGL ν) * g) :
    torusCoeff P (eisenstein P G Fs) g Pd (ν : F) =
      (κF F)⁻¹ * ∑' δ, whitLiftTerm P G μ Fs x δ := by
  obtain ⟨B, hB, hBc, hBd, hsplit⟩ :=
    whit_weighted_bruhat P G hs Fs g 𝔞 h𝔞 hfix Pd hPd ν hν
  exact hsplit.trans (whit_bigCell_jacquet P G μ hs Fs g 𝔞 h𝔞 hfix B hB hBc hBd ν hν x hx)

/-- **eis:whittaker** (unfolding): the `ν`-th torus coefficient is `W_E(a(ν) g)`, for `ν` in the dual
lattice. -/
theorem eisenstein_whittaker (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 1 / 2 < s.re) (Fs : GlobalSection P G s)
    (g : P.tc.G) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (hfix : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC (h * (g⁻¹ * nFin P ξ * g)) = scalarOf P G Fs.f Fs.fC h)
    (Pd : Set (InfinitePlace F → ℂ))
    (hPd : IsAddFundamentalDomain ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom)
      Pd volume)
    (ν : Fˣ) (hν : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), psiInf (ν : F) (infEmbA ξ) = 1) :
    torusCoeff P (eisenstein P G Fs) g Pd (ν : F) =
      whittakerE P G μ Fs (P.tc.rat (diagGL ν) * g) := by
  obtain ⟨x, hx⟩ := P.q_surj (P.tc.rat (diagGL ν) * g)
  rw [← hx, whit_atLift P G μ hs Fs x]
  exact whit_unfold_integral P G μ hs Fs g 𝔞 h𝔞 hfix Pd hPd ν hν x hx

/-- Local scalar translation factors pass through the convergent Whittaker series. -/
theorem whit_translate_scalar (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 1 / 2 < s.re)
    (Fs : GlobalSection P G s) (y x : P.RP)
    (cf : FinPlace F → ℂ) (hcf : (Function.mulSupport cf).Finite)
    (cC : InfinitePlace F → ℂ)
    (hF : ∀ v, jacquet (P.loc v) A (μ v)
      (rtr (P.compF v y) (rtr (P.compF v x) (Fs.f v))) =
      cf v • jacquet (P.loc v) A (μ v) (rtr (P.compF v x) (Fs.f v)))
    (hC : ∀ w, jacquetC (rtr (P.compC w y) (rtr (P.compC w x) (Fs.fC w))) =
      cC w * jacquetC (rtr (P.compC w x) (Fs.fC w))) :
    whittakerE P G μ Fs (P.q (y * x)) =
      ((∏ᶠ v, cf v) * ∏ w, cC w) * whittakerE P G μ Fs (P.q x) := by
  classical
  have htrF (v : FinPlace F) :
      rtr (P.compF v (y * x)) (Fs.f v) =
        rtr (P.compF v y) (rtr (P.compF v x) (Fs.f v)) := by
    funext h
    simp only [rtr, map_mul, mul_assoc]
  have htrC (w : InfinitePlace F) :
      rtr (P.compC w (y * x)) (Fs.fC w) =
        rtr (P.compC w y) (rtr (P.compC w x) (Fs.fC w)) := by
    funext h
    simp only [rtr, map_mul, mul_assoc]
  have hlocal (δ : Fˣ ⧸ G.Δ) (v : FinPlace F) :
      G.lam v ((G.T v).σa (toLoc v (Quotient.out δ))
        (jacquet (P.loc v) A (μ v) (rtr (P.compF v (y * x)) (Fs.f v)))) =
      cf v * G.lam v ((G.T v).σa (toLoc v (Quotient.out δ))
        (jacquet (P.loc v) A (μ v) (rtr (P.compF v x) (Fs.f v)))) := by
    rw [htrF v, hF v]
    simp only [map_smul, smul_eq_mul]
  have hcomplex (w : InfinitePlace F) :
      jacquetC (rtr (P.compC w (y * x)) (Fs.fC w)) =
        cC w * jacquetC (rtr (P.compC w x) (Fs.fC w)) := by
    rw [htrC w, hC w]
  have hterm (δ : Fˣ ⧸ G.Δ) :
      whitLiftTerm P G μ Fs (y * x) δ =
        ((∏ᶠ v, cf v) * ∏ w, cC w) * whitLiftTerm P G μ Fs x δ := by
    unfold whitLiftTerm
    simp_rw [hlocal δ, hcomplex]
    rw [finprod_mul_distrib hcf
      (whit_finite_mulSupport P G μ Fs x (Quotient.out δ)), Finset.prod_mul_distrib]
    ac_rfl
  have hsum := (whitLiftTerm_summable P G μ hs Fs x).of_norm
  rw [whit_atLift P G μ hs Fs (y * x), whit_atLift P G μ hs Fs x]
  simp_rw [hterm]
  rw [hsum.tsum_mul_left ((∏ᶠ v, cf v) * ∏ w, cC w)]
  ac_rfl


end Eis

end ArtinPrimitiveRoots.A1.Theta

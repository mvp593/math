import ArtinPrimitiveRoots.Theta.EisPart013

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

/-- A fixed finite rational period becomes an archimedean translation in a scalar summand. -/
theorem scalarOf_rational_period_translate
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (Fs : GlobalSection P G s) (g : P.tc.G)
    (γ : GL (Fin 2) F) (α : F) (x : InfinitePlace F → ℂ)
    (hfix : ∀ h, scalarOf P G Fs.f Fs.fC
      (h * (g⁻¹ * nFin P α * g)) = scalarOf P G Fs.f Fs.fC h) :
    scalarOf P G Fs.f Fs.fC
      (P.tc.rat (γ * upperGL α) * nInf P x * g) =
      scalarOf P G Fs.f Fs.fC
        (P.tc.rat γ * nInf P (infEmbA α + x) * g) := by
  classical
  have hupper (a b : ℂ) : upperM ℂ a * upperM ℂ b = upperM ℂ b * upperM ℂ a := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upperM, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  have hcomm (y : InfinitePlace F → ℂ) :
      P.tc.rat (upperGL α) * nInf P y = nInf P y * P.tc.rat (upperGL α) := by
    obtain ⟨r, hq, hf, hc⟩ := P.nS_components
      ((0 : ∀ v : S.Sf, v.1.adicCompletion F), y)
    have hf1 (v : FinPlace F) : P.compF v r = 1 := by simpa using hf v
    have hRP : P.ratRP (upperGL α) * r = r * P.ratRP (upperGL α) := by
      apply P.comp_ext
      · intro v
        simp only [map_mul, hf1, mul_one, one_mul]
      · intro w
        have hu : Matrix.GeneralLinearGroup.map w.embedding (upperGL α) =
            upperM ℂ (w.embedding α) := by
          apply Units.ext
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.GeneralLinearGroup.map, upperGL, upperM]
        rw [map_mul, map_mul, P.compC_ratRP, hc, hu]
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
        exact congrArg (fun a : GL (Fin 2) ℂ => (QuotientGroup.mk a : PGL2 ℂ))
          (hupper (w.embedding α) (y w))
    simpa only [map_mul, P.q_ratRP, hq, nInf] using congrArg P.q hRP
  have hni (y z : InfinitePlace F → ℂ) : nInf P (y + z) = nInf P y * nInf P z := by
    dsimp only [nInf]
    have hp : ((0 : ∀ v : S.Sf, v.1.adicCompletion F), y + z) =
        ((0 : ∀ v : S.Sf, v.1.adicCompletion F), y) +
          ((0 : ∀ v : S.Sf, v.1.adicCompletion F), z) := by simp
    rw [hp, ofAdd_add, map_mul]
  have hy : (infEmbA α + x) + (-infEmbA α) = x := by abel
  have hfactor : (P.tc.rat γ * nInf P (infEmbA α + x) * g) *
      (g⁻¹ * nFin P α * g) = P.tc.rat (γ * upperGL α) * nInf P x * g := by
    dsimp only [nFin]
    calc
      _ = P.tc.rat γ * (nInf P (infEmbA α + x) * P.tc.rat (upperGL α)) *
          nInf P (-infEmbA α) * g := by group
      _ = P.tc.rat γ * (P.tc.rat (upperGL α) * nInf P (infEmbA α + x)) *
          nInf P (-infEmbA α) * g := by rw [← hcomm]
      _ = (P.tc.rat γ * P.tc.rat (upperGL α)) *
          (nInf P (infEmbA α + x) * nInf P (-infEmbA α)) * g := by group
      _ = (P.tc.rat γ * P.tc.rat (upperGL α)) * nInf P x * g := by rw [← hni, hy]
      _ = _ := by rw [map_mul]
  simpa only [hfactor] using hfix (P.tc.rat γ * nInf P (infEmbA α + x) * g)

/-- Summable translated-domain norm integrals justify global integration over an ideal lattice. -/
theorem ideal_domain_integral_tiling
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
    (K : Set (InfinitePlace F → ℂ)) (hK : IsCompact K)
    (B : Set (InfinitePlace F → ℂ)) (_hB : MeasurableSet B) (hBK : B ⊆ K)
    (hBd : IsAddFundamentalDomain
      ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) B volume)
    (f : (InfinitePlace F → ℂ) → ℂ) (hf : Continuous f)
    (hsum : Summable (fun ξ : (𝔞 : Submodule (𝓞 F) F).toAddSubgroup =>
      ∫ x in B, ‖f (infEmbA (ξ : F) + x)‖)) :
    Integrable f ∧
      (∫ x : InfinitePlace F → ℂ, f x) =
        ∑' ξ : (𝔞 : Submodule (𝓞 F) F).toAddSubgroup,
          ∫ x in B, f (infEmbA (ξ : F) + x) := by
  classical
  let : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let H := (𝔞 : Submodule (𝓞 F) F).toAddSubgroup
  let L := H.map (infEmbA (F := F)).toAddMonoidHom
  let e : H ≃+ L := H.equivMapOfInjective (infEmbA (F := F)).toAddMonoidHom
    (infEmbA (F := F)).injective
  let : Countable L := e.symm.injective.countable
  have heval (ξ : H) : (e ξ : InfinitePlace F → ℂ) = infEmbA (ξ : F) := rfl
  have hint (ξ : H) : IntegrableOn
      (fun x : InfinitePlace F → ℂ => f (infEmbA (ξ : F) + x)) B := by
    exact (ContinuousOn.integrableOn_compact hK
      (hf.comp (continuous_const.add continuous_id)).continuousOn).mono_set hBK
  have hlin : (∫⁻ x : InfinitePlace F → ℂ, ENNReal.ofReal ‖f x‖) =
      ∑' ξ : H, ∫⁻ x in B, ENNReal.ofReal ‖f (infEmbA (ξ : F) + x)‖ := by
    calc
      _ = ∑' t : L, ∫⁻ x in B, ENNReal.ofReal ‖f ((t : InfinitePlace F → ℂ) + x)‖ :=
        hBd.lintegral_eq_tsum'' (fun x => ENNReal.ofReal ‖f x‖)
      _ = ∑' ξ : H, ∫⁻ x in B, ENNReal.ofReal ‖f ((e ξ : InfinitePlace F → ℂ) + x)‖ :=
        (e.toEquiv.tsum_eq _).symm
      _ = _ := by simp only [heval]
  have hnormint (ξ : H) :
      (∫⁻ x in B, ENNReal.ofReal ‖f (infEmbA (ξ : F) + x)‖) =
        ENNReal.ofReal (∫ x in B, ‖f (infEmbA (ξ : F) + x)‖) :=
    (ofReal_integral_eq_lintegral_ofReal (hint ξ).norm
      (Filter.Eventually.of_forall fun x => norm_nonneg _)).symm
  have hnonneg (ξ : H) : 0 ≤ ∫ x in B, ‖f (infEmbA (ξ : F) + x)‖ :=
    integral_nonneg fun x => norm_nonneg _
  have hfinite : (∫⁻ x : InfinitePlace F → ℂ, ENNReal.ofReal ‖f x‖) < ⊤ := by
    rw [hlin]
    simp_rw [hnormint]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum]
    exact ENNReal.ofReal_lt_top
  have hintglobal : Integrable f :=
    ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_norm f).2 hfinite⟩
  refine ⟨hintglobal, ?_⟩
  calc
    _ = ∑' t : L, ∫ x in B, f ((t : InfinitePlace F → ℂ) + x) :=
      hBd.integral_eq_tsum'' f hintglobal
    _ = ∑' ξ : H, ∫ x in B, f ((e ξ : InfinitePlace F → ℂ) + x) :=
      (e.toEquiv.tsum_eq _).symm
    _ = _ := by simp only [heval, H]

/-- Rational big-cell periods unfold to globally integrable archimedean summands. -/
theorem eisenstein_bigCell_unfold_periods
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (hs : 1 / 2 < s.re) (Fs : GlobalSection P G s) (g : P.tc.G)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
    (hfix : ∀ α ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC (h * (g⁻¹ * nFin P α * g)) = scalarOf P G Fs.f Fs.fC h)
    (K : Set (InfinitePlace F → ℂ)) (hK : IsCompact K)
    (B : Set (InfinitePlace F → ℂ)) (hB : MeasurableSet B) (hBK : B ⊆ K)
    (hBd : IsAddFundamentalDomain
      ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) B volume)
    (δ : Fˣ ⧸ G.Δ) :
    (∀ η : F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup,
      Integrable (fun x : InfinitePlace F → ℂ => scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out δ) * weylGL * upperGL (Quotient.out η)) *
          nInf P x * g))) ∧
    Summable (fun η : F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup =>
      ∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out δ) * weylGL * upperGL (Quotient.out η)) *
          nInf P x * g)‖) ∧
    (∑' ξ : F, ∫ x in B, scalarOf P G Fs.f Fs.fC
      (P.tc.rat (diagGL (Quotient.out δ) * weylGL * upperGL ξ) * nInf P x * g)) =
      ∑' η : F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup,
        ∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
          (P.tc.rat (diagGL (Quotient.out δ) * weylGL * upperGL (Quotient.out η)) *
            nInf P x * g) := by
  classical
  let : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let J := (𝔞 : Submodule (𝓞 F) F).toAddSubgroup
  let Q := F ⧸ J
  let f (ξ : F) (x : InfinitePlace F → ℂ) : ℂ := scalarOf P G Fs.f Fs.fC
    (P.tc.rat (diagGL (Quotient.out δ) * weylGL * upperGL ξ) * nInf P x * g)
  obtain ⟨e, _, hbig⟩ := rational_bruhat_coset_equiv P G
  obtain ⟨_, habs, _⟩ := eisenstein_integral_tsum_on_compact P G hs Fs g K hK B hB hBK
  have hrep (ξ : F) (x : InfinitePlace F → ℂ) :
      scalarOf P G Fs.f Fs.fC
        (P.tc.rat (Quotient.out (e (Sum.inr (δ, ξ)))) * nInf P x * g) = f ξ x := by
    let γ := diagGL (Quotient.out δ) * weylGL * upperGL ξ
    have hb : γ * (Quotient.out (e (Sum.inr (δ, ξ))))⁻¹ ∈ Bstar G :=
      QuotientGroup.rightRel_apply.mp
        (Quotient.exact ((Quotient.out_eq (e (Sum.inr (δ, ξ)))).trans (hbig δ ξ)))
    dsimp only [f]
    simpa only [γ, map_mul, map_inv, mul_assoc, inv_mul_cancel_left] using
      ((scalarOf_invariance P G Fs).1 (γ * (Quotient.out (e (Sum.inr (δ, ξ))))⁻¹) hb
        (P.tc.rat (Quotient.out (e (Sum.inr (δ, ξ)))) * (nInf P x * g))).symm
  have hrepNorm (ξ : F) :
      (∫ x in B, ‖scalarOf P G Fs.f Fs.fC
        (P.tc.rat (Quotient.out (e (Sum.inr (δ, ξ)))) * nInf P x * g)‖) =
        ∫ x in B, ‖f ξ x‖ := by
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
    scalarOf_unipotent_continuous P G Fs g
      (diagGL (Quotient.out δ) * weylGL * upperGL ξ)
  have hupper (u v : F) : upperGL (u + v) = upperGL u * upperGL v := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upperGL, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  have hperiod (ξ : F) (α : J) (x : InfinitePlace F → ℂ) :
      f (ξ + (α : F)) x = f ξ (infEmbA (α : F) + x) := by
    dsimp only [f]
    have hm : diagGL (Quotient.out δ) * weylGL * upperGL (ξ + (α : F)) =
        (diagGL (Quotient.out δ) * weylGL * upperGL ξ) * upperGL (α : F) := by
      simp only [hupper, mul_assoc]
    rw [hm]
    exact scalarOf_rational_period_translate P G Fs g
      (diagGL (Quotient.out δ) * weylGL * upperGL ξ) (α : F) x
      (hfix (α : F) α.property)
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
  let L := J.map (infEmbA (F := F)).toAddMonoidHom
  let ea : J ≃+ L := J.equivMapOfInjective (infEmbA (F := F)).toAddMonoidHom
    (infEmbA (F := F)).injective
  let : Countable L := ea.symm.injective.countable
  have heval (α : J) : (ea α : InfinitePlace F → ℂ) = infEmbA (α : F) := rfl
  have hnormTiling (η : Q) :
      (∫ x : InfinitePlace F → ℂ, ‖f (Quotient.out η) x‖) =
        ∑' α : J, ∫ x in B, ‖f (Quotient.out η) (infEmbA (α : F) + x)‖ := by
    calc
      _ = ∑' t : L, ∫ x in B, ‖f (Quotient.out η) ((t : InfinitePlace F → ℂ) + x)‖ :=
        hBd.integral_eq_tsum'' (fun x => ‖f (Quotient.out η) x‖) (ht η).1.norm
      _ = ∑' α : J, ∫ x in B, ‖f (Quotient.out η) ((ea α : InfinitePlace F → ℂ) + x)‖ :=
        (ea.toEquiv.tsum_eq _).symm
      _ = _ := by simp only [heval]
  have hglobalNorm : Summable (fun η : Q =>
      ∫ x : InfinitePlace F → ℂ, ‖f (Quotient.out η) x‖) :=
    htranslatedNorm.prod.congr (fun η => (hnormTiling η).symm)
  have hpairComplex : Summable (fun p : Q × J => ∫ x in B, f (ep.symm p) x) :=
    hcomplexSeries.comp_injective ep.symm.injective
  refine ⟨?_, ?_, ?_⟩
  · intro η
    exact (ht η).1
  · simpa only [f, Q, J] using hglobalNorm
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


end Eis

end ArtinPrimitiveRoots.A1.Theta

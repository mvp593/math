import ArtinPrimitiveRoots.Theta.EisPart022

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

/-- Absolute convergence of the unfolded series at any lift. -/
theorem whitLiftTerm_summable (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 1 / 2 < s.re)
    (Fs : GlobalSection P G s) (x : P.RP) :
    Summable (fun δ : Fˣ ⧸ G.Δ => ‖whitLiftTerm P G μ Fs x δ‖) := by
  let E := Fs.T0 ∪ (P.comp_restricted x).toFinset
  have hE : Fs.T0 ⊆ E := Finset.subset_union_left
  have hcomp (v : FinPlace F) (hv : v ∉ E) :
      P.compF v x ∈ (P.tame v (fun h => hv (hE (Fs.sub h)))).Kmax := by
    by_contra hk
    apply hv
    apply Finset.mem_union_right
    exact (P.comp_restricted x).mem_toFinset.mpr
      ⟨(fun h => hv (hE (Fs.sub h))), hk⟩
  have hsum := whit_jacquet_family_summable P G μ hs Fs x E hE hcomp
    (fun v => jacquet (P.loc v) A (μ v) (rtr (P.compF v x) (Fs.f v)))
    (fun _ _ => rfl)
  simpa only [whitLiftTerm, norm_mul] using
    hsum.mul_right ‖∏ w, jacquetC (rtr (P.compC w x) (Fs.fC w))‖

/-- Central phases of a lift cancel in the local Jacquet product. -/
theorem whit_atLift (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 1 / 2 < s.re)
    (Fs : GlobalSection P G s) (x : P.RP) :
    whittakerE P G μ Fs (P.q x) = (κF F)⁻¹ * ∑' δ, whitLiftTerm P G μ Fs x δ := by
  classical
  let y := Function.surjInv P.q_surj (P.q x)
  have hq : P.q y = P.q x := Function.surjInv_eq P.q_surj (P.q x)
  obtain ⟨ζ, hζ, hprod, hF, hC⟩ := (P.q_eq y x).1 hq
  let ev : rootsOfUnity 3 ℂ →* ℂ :=
    { toFun := fun z => ((z : ℂˣ) : ℂ)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hev : (Function.mulSupport fun v => ev (ζ v)).Finite := by
    refine hζ.subset ?_
    intro v hv
    contrapose! hv
    simp only [Function.mem_mulSupport, not_not] at hv ⊢
    rw [hv, ev.map_one]
  have hevprod : (∏ᶠ v, ev (ζ v)) = 1 := by
    rw [← ev.map_finprod hζ, hprod, ev.map_one]
  have hlocal (δ : Fˣ) (v : FinPlace F) :
      G.lam v ((G.T v).σa (toLoc v δ)
        (jacquet (P.loc v) A (μ v) (rtr (P.compF v y) (Fs.f v)))) =
      ev (ζ v) * G.lam v ((G.T v).σa (toLoc v δ)
        (jacquet (P.loc v) A (μ v) (rtr (P.compF v x) (Fs.f v)))) := by
    have htr : rtr ((P.loc v).z (ζ v) * P.compF v x) (Fs.f v) =
        rtr ((P.loc v).z (ζ v)) (rtr (P.compF v x) (Fs.f v)) := by
      funext h
      simp only [rtr, mul_assoc]
    rw [hF v, htr, (jacquet_equiv (P.loc v) (G.T v) A (μ v) s
      (rtr (P.compF v x) (Fs.f v)) ((Fs.f_sec v).rtr (P.compF v x))).2 (ζ v)]
    simp only [map_smul, smul_eq_mul]
    rfl
  unfold whittakerE
  apply congrArg (fun z : ℂ => (κF F)⁻¹ * z)
  apply tsum_congr
  intro δ
  change whitLiftTerm P G μ Fs y δ = whitLiftTerm P G μ Fs x δ
  unfold whitLiftTerm
  have hfinite :
      (∏ᶠ v, G.lam v ((G.T v).σa (toLoc v (Quotient.out δ))
        (jacquet (P.loc v) A (μ v) (rtr (P.compF v y) (Fs.f v))))) =
      ∏ᶠ v, G.lam v ((G.T v).σa (toLoc v (Quotient.out δ))
        (jacquet (P.loc v) A (μ v) (rtr (P.compF v x) (Fs.f v)))) := by
    simp_rw [hlocal]
    rw [finprod_mul_distrib hev (whit_finite_mulSupport P G μ Fs x (Quotient.out δ)),
      hevprod, one_mul]
  rw [hfinite]
  congr 1
  apply Finset.prod_congr rfl
  intro w _
  rw [hC w]

open scoped Pointwise in
/-- A nonzero archimedean frequency is a continuous unitary character with zero torus mean. -/
theorem whit_psiInf_character (ν : F) (hν0 : ν ≠ 0) :
    Continuous (psiInf ν) ∧
      (∀ x : InfinitePlace F → ℂ, ‖psiInf ν x‖ = 1) ∧
      (∀ x y : InfinitePlace F → ℂ,
        psiInf ν (x + y) = psiInf ν x * psiInf ν y) ∧
      (∃ t : InfinitePlace F → ℂ, psiInf ν t ≠ 1) ∧
      ∀ (L : AddSubgroup (InfinitePlace F → ℂ)), Countable L →
        ∀ (B : Set (InfinitePlace F → ℂ)), IsAddFundamentalDomain L B volume →
          (∀ t ∈ L, psiInf ν t = 1) → (∫ x in B, psiInf ν x) = 0 := by
  classical
  have hcont : Continuous (psiInf ν) := by
    change Continuous (fun x : InfinitePlace F → ℂ => psiInf ν x)
    simp only [psiInf, psiC]
    fun_prop
  have hnorm (x : InfinitePlace F → ℂ) : ‖psiInf ν x‖ = 1 := by
    simp [psiInf, psiC, Complex.norm_exp]
  have hpsiC (z w : ℂ) : psiC (z + w) = psiC z * psiC w := by
    unfold psiC
    have harg :
        -(4 * Real.pi * Complex.I * ((z + w).re : ℂ)) =
          -(4 * Real.pi * Complex.I * (z.re : ℂ)) +
            -(4 * Real.pi * Complex.I * (w.re : ℂ)) := by
      rw [Complex.add_re, Complex.ofReal_add]
      ring
    rw [harg, Complex.exp_add]
  have hadd (x y : InfinitePlace F → ℂ) :
      psiInf ν (x + y) = psiInf ν x * psiInf ν y := by
    simp only [psiInf, Pi.add_apply, mul_add]
    simp_rw [hpsiC]
    rw [Finset.prod_mul_distrib]
  let w : InfinitePlace F := Classical.arbitrary _
  let t : InfinitePlace F → ℂ :=
    Function.update (fun _ => 0) w ((4 : ℂ)⁻¹ / w.embedding ν)
  have hw : w.embedding ν ≠ 0 := (map_ne_zero w.embedding).mpr hν0
  have hquarter : w.embedding ν * ((4 : ℂ)⁻¹ / w.embedding ν) = (4 : ℂ)⁻¹ := by
    field_simp
  have hphase : psiC ((4 : ℂ)⁻¹) = -1 := by
    unfold psiC
    have hre : (((4 : ℂ)⁻¹).re : ℂ) = (4 : ℂ)⁻¹ := by norm_num
    rw [hre]
    have harg : -(4 * Real.pi * Complex.I * (4 : ℂ)⁻¹) =
        -((Real.pi : ℂ) * Complex.I) := by ring
    rw [harg, Complex.exp_neg_pi_mul_I]
  have htval : psiInf ν t = -1 := by
    unfold psiInf
    rw [Finset.prod_eq_single w]
    · simpa only [t, Function.update_self, hquarter] using hphase
    · intro v _ hvw
      simp [t, hvw, psiC]
    · simp
  have ht : psiInf ν t ≠ 1 := by
    rw [htval]
    norm_num
  refine ⟨hcont, hnorm, hadd, ⟨t, ht⟩, ?_⟩
  intro L hcount B hBd hperiod
  let : Countable L := hcount
  have hsame : (∫ x in B, psiInf ν x) = ∫ x in t +ᵥ B, psiInf ν x := by
    apply hBd.setIntegral_eq (hBd.vadd_of_comm t)
    intro ℓ x
    change psiInf ν ((ℓ : InfinitePlace F → ℂ) + x) = psiInf ν x
    rw [hadd, hperiod ℓ ℓ.property, one_mul]
  have htranslate : (∫ x in t +ᵥ B, psiInf ν x) =
      ∫ x in B, psiInf ν (t + x) := by
    exact (measurePreserving_add_left volume t).setIntegral_image_emb
      (Homeomorph.addLeft t).measurableEmbedding (psiInf ν) B
  have hi : (∫ x in B, psiInf ν x) = psiInf ν t * ∫ x in B, psiInf ν x := by
    calc
      _ = ∫ x in t +ᵥ B, psiInf ν x := hsame
      _ = ∫ x in B, psiInf ν (t + x) := htranslate
      _ = psiInf ν t * ∫ x in B, psiInf ν x := by
        simp_rw [hadd]
        exact integral_const_mul _ _
  have hz : (psiInf ν t - 1) * (∫ x in B, psiInf ν x) = 0 := by
    rw [sub_mul, one_mul, ← hi, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ht)

/-- The weighted Bruhat split on a bounded ideal domain has only big-cell contributions. -/
theorem whit_weighted_bruhat (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (hs : 1 / 2 < s.re) (Fs : GlobalSection P G s) (g : P.tc.G)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (hfix : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC (h * (g⁻¹ * nFin P ξ * g)) = scalarOf P G Fs.f Fs.fC h)
    (Pd : Set (InfinitePlace F → ℂ))
    (hPd : IsAddFundamentalDomain
      ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) Pd volume)
    (ν : Fˣ) (hν : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), psiInf (ν : F) (infEmbA ξ) = 1) :
    ∃ B : Set (InfinitePlace F → ℂ), MeasurableSet B ∧ IsCompact (closure B) ∧
      IsAddFundamentalDomain
        ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) B volume ∧
      torusCoeff P (eisenstein P G Fs) g Pd (ν : F) =
        ((volume B).toReal)⁻¹ * ∑' p : (Fˣ ⧸ G.Δ) × F, ∫ u in B,
          scalarOf P G Fs.f Fs.fC
            (P.tc.rat (diagGL (Quotient.out p.1) * weylGL * upperGL p.2) * nInf P u * g) *
              psiInf (-(ν : F)) u := by
  classical
  let : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let : Countable (Matrix (Fin 2) (Fin 2) F) := by
    change Countable (Fin 2 → Fin 2 → F)
    infer_instance
  let : Countable (GL (Fin 2) F) :=
    (Units.val_injective : Function.Injective
      (fun a : GL (Fin 2) F => (a : Matrix (Fin 2) (Fin 2) F))).countable
  let L := (𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom
  have hLcount : Countable L := by
    have hsub : (L : Set (InfinitePlace F → ℂ)) ⊆ Set.range (infEmbA (F := F)) := by
      rintro u ⟨ξ, _, rfl⟩
      exact ⟨ξ, rfl⟩
    exact ((Set.countable_range (infEmbA (F := F))).mono hsub).to_subtype
  obtain ⟨hcont, hnorm, hadd, _, hzero⟩ :=
    whit_psiInf_character (-(ν : F)) (neg_ne_zero.mpr ν.ne_zero)
  have hνneg (ξ : F) (hξ : ξ ∈ (𝔞 : Submodule (𝓞 F) F)) :
      psiInf (-(ν : F)) (infEmbA ξ) = 1 := by
    simpa only [psiInf, infEmbA, RingHom.pi_apply, map_neg, neg_mul, mul_neg] using
      hν (-ξ) ((𝔞 : Submodule (𝓞 F) F).neg_mem hξ)
  have hperiod (u : InfinitePlace F → ℂ) (hu : u ∈ L) :
      psiInf (-(ν : F)) u = 1 := by
    rcases hu with ⟨ξ, hξ, rfl⟩
    exact hνneg ξ hξ
  obtain ⟨B, hB, hBc, hBd, hvol, _, hcompare⟩ :=
    ideal_periodic_domain_comparison D 𝔞 h𝔞 Pd hPd
  have hperiodic : ∀ u ∈ L, ∀ x : InfinitePlace F → ℂ,
      eisenstein P G Fs (nInf P (u + x) * g) * psiInf (-(ν : F)) (u + x) =
        eisenstein P G Fs (nInf P x * g) * psiInf (-(ν : F)) x := by
    intro u hu x
    rw [hadd, hperiod u hu, one_mul]
    rcases hu with ⟨ξ, hξ, rfl⟩
    change eisenstein P G Fs (nInf P (infEmbA ξ + x) * g) * psiInf (-(ν : F)) x =
      eisenstein P G Fs (nInf P x * g) * psiInf (-(ν : F)) x
    rw [eisenstein_ideal_periodic P G hs Fs g 𝔞 hfix ξ hξ x]
  have hdom := hcompare
    (fun x => eisenstein P G Fs (nInf P x * g) * psiInf (-(ν : F)) x) hperiodic
  have hcharZero : (∫ x in B, psiInf (-(ν : F)) x) = 0 :=
    hzero L hLcount B hBd hperiod
  obtain ⟨hint₀, habs₀, _⟩ :=
    eisenstein_integral_tsum_on_compact P G hs Fs g (closure B) hBc B hB subset_closure
  let Q := Quotient (QuotientGroup.rightRel (Bstar G))
  let f (β : Q) (x : InfinitePlace F → ℂ) : ℂ :=
    scalarOf P G Fs.f Fs.fC (P.tc.rat (Quotient.out β) * nInf P x * g) *
      psiInf (-(ν : F)) x
  have hint (β : Q) : IntegrableOn (f β) B := by
    apply Integrable.mono (hint₀ β)
      ((hint₀ β).aestronglyMeasurable.mul hcont.aestronglyMeasurable)
    filter_upwards [] with x
    simp only [Pi.mul_apply, f, norm_mul, hnorm, mul_one, le_refl]
  have habs : Summable (fun β : Q => ∫ x in B, ‖f β x‖) := by
    simpa only [f, norm_mul, hnorm, mul_one] using habs₀
  have hseries (x : InfinitePlace F → ℂ) :
      eisenstein P G Fs (nInf P x * g) * psiInf (-(ν : F)) x = ∑' β : Q, f β x := by
    simp only [eisenstein, f, Q, mul_assoc, tsum_mul_right]
  let I (β : Q) : ℂ := ∫ x in B, f β x
  have heq : (∫ x in B, eisenstein P G Fs (nInf P x * g) * psiInf (-(ν : F)) x) =
      ∑' β : Q, I β := by
    calc
      _ = ∫ x in B, ∑' β : Q, f β x := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact hseries x
      _ = ∑' β : Q, I β := (integral_tsum_of_summable_integral_norm hint habs).symm
  have hsum : Summable I := habs.of_norm_bounded fun β =>
    norm_integral_le_integral_norm _
  obtain ⟨e, hsmall, hbig⟩ := rational_bruhat_coset_equiv P G
  let R : ((Fˣ ⧸ G.Δ) ⊕ ((Fˣ ⧸ G.Δ) × F)) → GL (Fin 2) F :=
    Sum.elim (fun δ => diagGL (Quotient.out δ))
      (fun p => diagGL (Quotient.out p.1) * weylGL * upperGL p.2)
  have he (u) : e u = Quotient.mk (QuotientGroup.rightRel (Bstar G)) (R u) := by
    cases u with
    | inl δ => exact hsmall δ
    | inr p => exact hbig p.1 p.2
  have hrep (u) : I (e u) = ∫ x in B,
      scalarOf P G Fs.f Fs.fC (P.tc.rat (R u) * nInf P x * g) *
        psiInf (-(ν : F)) x := by
    have hb : R u * (Quotient.out (e u))⁻¹ ∈ Bstar G :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact ((Quotient.out_eq (e u)).trans (he u)))
    dsimp only [I, f]
    apply integral_congr_ae
    filter_upwards [] with x
    apply congrArg (fun z : ℂ => z * psiInf (-(ν : F)) x)
    simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left] using
      ((scalarOf_invariance P G Fs).1 (R u * (Quotient.out (e u))⁻¹) hb
        (P.tc.rat (Quotient.out (e u)) * (nInf P x * g))).symm
  have hsmallI (δ : Fˣ ⧸ G.Δ) : I (e (Sum.inl δ)) = 0 := by
    rw [hrep (Sum.inl δ)]
    simp only [R, Sum.elim_inl]
    simp_rw [scalarOf_diag_unipotent P G Fs]
    rw [integral_const_mul, hcharZero, mul_zero]
  have hbigI (p : (Fˣ ⧸ G.Δ) × F) : I (e (Sum.inr p)) = ∫ x in B,
      scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out p.1) * weylGL * upperGL p.2) * nInf P x * g) *
          psiInf (-(ν : F)) x := by
    simpa only [R, Sum.elim_inr] using hrep (Sum.inr p)
  have hsum' : Summable (fun u => I (e u)) := hsum.comp_injective e.injective
  refine ⟨B, hB, hBc, hBd, ?_⟩
  simp only [torusCoeff, hvol, hdom]
  apply congrArg (fun z : ℂ => ((volume B).toReal)⁻¹ * z)
  calc
    _ = ∑' β : Q, I β := heq
    _ = ∑' u, I (e u) := (e.tsum_eq I).symm
    _ = (∑' δ, I (e (Sum.inl δ))) + ∑' p, I (e (Sum.inr p)) :=
      (hsum'.comp_injective Sum.inl_injective).tsum_sum
        (hsum'.comp_injective Sum.inr_injective)
    _ = _ := by simp only [hsmallI, hbigI, tsum_zero, zero_add]


end Eis

end ArtinPrimitiveRoots.A1.Theta

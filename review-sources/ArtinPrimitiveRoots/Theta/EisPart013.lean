import ArtinPrimitiveRoots.Theta.EisPart012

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

/-- Compact majorants justify absolute termwise integration of the Eisenstein series. -/
theorem eisenstein_integral_tsum_on_compact
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (hs : 1 / 2 < s.re) (Fs : GlobalSection P G s) (g : P.tc.G)
    (K : Set (InfinitePlace F → ℂ)) (hK : IsCompact K)
    (B : Set (InfinitePlace F → ℂ)) (hB : MeasurableSet B) (hBK : B ⊆ K) :
    (∀ β : Quotient (QuotientGroup.rightRel (Bstar G)),
      IntegrableOn (fun x => scalarOf P G Fs.f Fs.fC
        (P.tc.rat (Quotient.out β) * nInf P x * g)) B) ∧
    Summable (fun β : Quotient (QuotientGroup.rightRel (Bstar G)) =>
      ∫ x in B, ‖scalarOf P G Fs.f Fs.fC
        (P.tc.rat (Quotient.out β) * nInf P x * g)‖) ∧
    (∫ x in B, eisenstein P G Fs (nInf P x * g)) =
      ∑' β : Quotient (QuotientGroup.rightRel (Bstar G)),
        ∫ x in B, scalarOf P G Fs.f Fs.fC
          (P.tc.rat (Quotient.out β) * nInf P x * g) := by
  classical
  let : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let : Countable (Matrix (Fin 2) (Fin 2) F) := by
    change Countable (Fin 2 → Fin 2 → F)
    infer_instance
  let : Countable (GL (Fin 2) F) :=
    (Units.val_injective : Function.Injective
      (fun a : GL (Fin 2) F => (a : Matrix (Fin 2) (Fin 2) F))).countable
  let Q := Quotient (QuotientGroup.rightRel (Bstar G))
  let f (β : Q) (x : InfinitePlace F → ℂ) : ℂ :=
    scalarOf P G Fs.f Fs.fC (P.tc.rat (Quotient.out β) * nInf P x * g)
  have hint (β : Q) : IntegrableOn (f β) B := by
    exact (ContinuousOn.integrableOn_compact hK
      (scalarOf_unipotent_continuous P G Fs g (Quotient.out β)).continuousOn).mono_set hBK
  have hBlt : volume B < ⊤ := lt_of_le_of_lt (measure_mono hBK)
    (lt_top_iff_ne_top.mpr hK.measure_ne_top)
  let : IsFiniteMeasure (volume.restrict B) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hBlt⟩
  obtain ⟨M, hM, _, hbound⟩ := eisenstein_majorant_on_compact P G hs Fs g K hK
  have hnonneg (β : Q) : 0 ≤ ∫ x in B, ‖f β x‖ :=
    integral_nonneg fun x => norm_nonneg _
  have hboundint (β : Q) : (∫ x in B, ‖f β x‖) ≤ volume.real B * M β := by
    calc
      _ ≤ ∫ x in B, M β := integral_mono_ae (hint β).norm (integrable_const _) (by
        filter_upwards [ae_restrict_mem hB] with x hx
        exact hbound x (hBK hx) β)
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  have hsum : Summable (fun β : Q => ∫ x in B, ‖f β x‖) :=
    Summable.of_nonneg_of_le hnonneg hboundint (hM.mul_left (volume.real B))
  refine ⟨hint, hsum, ?_⟩
  simpa only [eisenstein, f, mul_assoc] using
    (integral_tsum_of_summable_integral_norm hint hsum).symm

/-- Integrating the Bruhat cells splits the absolutely convergent Eisenstein series. -/
theorem eisenstein_bruhat_integral_on_compact
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (hs : 1 / 2 < s.re) (Fs : GlobalSection P G s) (g : P.tc.G)
    (K : Set (InfinitePlace F → ℂ)) (hK : IsCompact K)
    (B : Set (InfinitePlace F → ℂ)) (hB : MeasurableSet B) (hBK : B ⊆ K) :
    (∫ x in B, eisenstein P G Fs (nInf P x * g)) =
      (∑' δ : Fˣ ⧸ G.Δ, ∫ x in B, scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out δ)) * nInf P x * g)) +
      ∑' p : (Fˣ ⧸ G.Δ) × F, ∫ x in B, scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out p.1) * weylGL * upperGL p.2) *
          nInf P x * g) := by
  classical
  obtain ⟨_, habs, heq⟩ := eisenstein_integral_tsum_on_compact P G hs Fs g K hK B hB hBK
  let Q := Quotient (QuotientGroup.rightRel (Bstar G))
  let I (β : Q) : ℂ := ∫ x in B, scalarOf P G Fs.f Fs.fC
    (P.tc.rat (Quotient.out β) * nInf P x * g)
  have hsum : Summable I := habs.of_norm_bounded fun β => norm_integral_le_integral_norm _
  obtain ⟨e, hsmall, hbig⟩ := rational_bruhat_coset_equiv P G
  let R : ((Fˣ ⧸ G.Δ) ⊕ ((Fˣ ⧸ G.Δ) × F)) → GL (Fin 2) F :=
    Sum.elim (fun δ => diagGL (Quotient.out δ))
      (fun p => diagGL (Quotient.out p.1) * weylGL * upperGL p.2)
  have he (u) : e u = Quotient.mk (QuotientGroup.rightRel (Bstar G)) (R u) := by
    cases u with
    | inl δ => exact hsmall δ
    | inr p => exact hbig p.1 p.2
  have hrep (u) : I (e u) = ∫ x in B, scalarOf P G Fs.f Fs.fC
      (P.tc.rat (R u) * nInf P x * g) := by
    have hb : R u * (Quotient.out (e u))⁻¹ ∈ Bstar G :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact ((Quotient.out_eq (e u)).trans (he u)))
    apply integral_congr_ae
    filter_upwards [] with x
    simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left] using
      ((scalarOf_invariance P G Fs).1 (R u * (Quotient.out (e u))⁻¹) hb
        (P.tc.rat (Quotient.out (e u)) * (nInf P x * g))).symm
  have hsum' : Summable (fun u => I (e u)) := hsum.comp_injective e.injective
  calc
    _ = ∑' β : Q, I β := heq
    _ = ∑' u, I (e u) := (e.tsum_eq I).symm
    _ = (∑' δ, I (e (Sum.inl δ))) + ∑' p, I (e (Sum.inr p)) :=
      (hsum'.comp_injective Sum.inl_injective).tsum_sum
        (hsum'.comp_injective Sum.inr_injective)
    _ = _ := by
      congr 1
      · apply tsum_congr
        intro δ
        exact hrep (Sum.inl δ)
      · apply tsum_congr
        intro p
        exact hrep (Sum.inr p)

/-- A small-cell summand is unchanged by the archimedean unipotent variable. -/
theorem scalarOf_diag_unipotent
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (Fs : GlobalSection P G s) (δ : Fˣ)
    (g : P.tc.G) (x : InfinitePlace F → ℂ) :
    scalarOf P G Fs.f Fs.fC
      (P.tc.rat (diagGL δ) * nInf P x * g) =
      scalarOf P G Fs.f Fs.fC (P.tc.rat (diagGL δ) * g) := by
  classical
  let y : InfinitePlace F → ℂ := infEmbA (δ : F) * x
  obtain ⟨r, hq, hf, hc⟩ := P.nS_components
    ((0 : ∀ v : S.Sf, v.1.adicCompletion F), x)
  obtain ⟨t, hqt, hft, hct⟩ := P.nS_components
    ((0 : ∀ v : S.Sf, v.1.adicCompletion F), y)
  have hf1 (v : FinPlace F) : P.compF v r = 1 := by simpa using hf v
  have hft1 (v : FinPlace F) : P.compF v t = 1 := by simpa using hft v
  have hmat (w : InfinitePlace F) :
      Matrix.GeneralLinearGroup.map w.embedding (diagGL δ) * upperM ℂ (x w) =
        upperM ℂ (y w) * Matrix.GeneralLinearGroup.map w.embedding (diagGL δ) := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.map, diagGL, upperM, y, infEmbA,
        Matrix.mul_apply, Fin.sum_univ_two]
  have hRP : P.ratRP (diagGL δ) * r = t * P.ratRP (diagGL δ) := by
    apply P.comp_ext
    · intro v
      simp only [map_mul, hf1, hft1, mul_one, one_mul]
    · intro w
      rw [map_mul, map_mul, P.compC_ratRP, hc, hct]
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      exact congrArg (fun a : GL (Fin 2) ℂ => (QuotientGroup.mk a : PGL2 ℂ)) (hmat w)
  have hcomm : P.tc.rat (diagGL δ) * nInf P x = nInf P y * P.tc.rat (diagGL δ) := by
    simpa only [map_mul, P.q_ratRP, hq, hqt, nInf] using congrArg P.q hRP
  rw [hcomm, mul_assoc]
  exact (scalarOf_invariance P G Fs).2.1
    (Multiplicative.ofAdd ((0 : ∀ v : S.Sf, v.1.adicCompletion F), y)) _

/-- The zero torus coefficient can be computed on a bounded measurable ideal domain. -/
theorem eisenstein_zeroCoeff_bounded_domain
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (hs : 1 / 2 < s.re) (Fs : GlobalSection P G s)
    (g : P.tc.G) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (hfix : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC (h * (g⁻¹ * nFin P ξ * g)) = scalarOf P G Fs.f Fs.fC h)
    (Pd : Set (InfinitePlace F → ℂ))
    (hPd : IsAddFundamentalDomain
      ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) Pd volume) :
    ∃ Pb : Set (InfinitePlace F → ℂ), MeasurableSet Pb ∧ IsCompact (closure Pb) ∧
      IsAddFundamentalDomain
        ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) Pb volume ∧
      volume Pd = volume Pb ∧ 0 < (volume Pb).toReal ∧
      torusCoeff P (eisenstein P G Fs) g Pd 0 =
        torusCoeff P (eisenstein P G Fs) g Pb 0 := by
  classical
  obtain ⟨Pb, hmb, hcb, hdb, hvol, hpos, hint⟩ :=
    ideal_periodic_domain_comparison D 𝔞 h𝔞 Pd hPd
  have hperiodic : ∀ t ∈
      ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom),
      ∀ x : InfinitePlace F → ℂ,
      eisenstein P G Fs (nInf P (t + x) * g) = eisenstein P G Fs (nInf P x * g) := by
    intro t ht x
    rcases ht with ⟨ξ, hξ, rfl⟩
    exact eisenstein_ideal_periodic P G hs Fs g 𝔞 hfix ξ hξ x
  have hi := hint (fun x => eisenstein P G Fs (nInf P x * g)) hperiodic
  have hpsi0 (x : InfinitePlace F → ℂ) : psiInf (0 : F) x = 1 := by
    simp [psiInf, psiC]
  refine ⟨Pb, hmb, hcb, hdb, hvol, hpos, ?_⟩
  simp only [torusCoeff, neg_zero, hpsi0, mul_one, hvol, hi]

/-- The normalized zero coefficient has summable small- and big-cell contributions. -/
theorem eisenstein_zeroCoeff_bruhat_on_compact
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (hs : 1 / 2 < s.re) (Fs : GlobalSection P G s) (g : P.tc.G)
    (K : Set (InfinitePlace F → ℂ)) (hK : IsCompact K)
    (B : Set (InfinitePlace F → ℂ)) (hB : MeasurableSet B) (hBK : B ⊆ K)
    (hvol : 0 < (volume B).toReal) :
    Summable (fun δ : Fˣ ⧸ G.Δ => scalarOf P G Fs.f Fs.fC
      (P.tc.rat (diagGL (Quotient.out δ)) * g)) ∧
    Summable (fun p : (Fˣ ⧸ G.Δ) × F => ∫ x in B, scalarOf P G Fs.f Fs.fC
      (P.tc.rat (diagGL (Quotient.out p.1) * weylGL * upperGL p.2) *
        nInf P x * g)) ∧
    torusCoeff P (eisenstein P G Fs) g B 0 =
      (∑' δ : Fˣ ⧸ G.Δ, scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out δ)) * g)) +
      ((volume B).toReal : ℂ)⁻¹ *
        ∑' p : (Fˣ ⧸ G.Δ) × F, ∫ x in B, scalarOf P G Fs.f Fs.fC
          (P.tc.rat (diagGL (Quotient.out p.1) * weylGL * upperGL p.2) *
            nInf P x * g) := by
  classical
  let Q := Quotient (QuotientGroup.rightRel (Bstar G))
  obtain ⟨e, hsmall, hbig⟩ := rational_bruhat_coset_equiv P G
  let R : ((Fˣ ⧸ G.Δ) ⊕ ((Fˣ ⧸ G.Δ) × F)) → GL (Fin 2) F :=
    Sum.elim (fun δ => diagGL (Quotient.out δ))
      (fun p => diagGL (Quotient.out p.1) * weylGL * upperGL p.2)
  have he (u) : e u = Quotient.mk (QuotientGroup.rightRel (Bstar G)) (R u) := by
    cases u with
    | inl δ => exact hsmall δ
    | inr p => exact hbig p.1 p.2
  have hrep (u) (h : P.tc.G) :
      scalarOf P G Fs.f Fs.fC (P.tc.rat (Quotient.out (e u)) * h) =
        scalarOf P G Fs.f Fs.fC (P.tc.rat (R u) * h) := by
    have hb : R u * (Quotient.out (e u))⁻¹ ∈ Bstar G :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact ((Quotient.out_eq (e u)).trans (he u)))
    simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left] using
      ((scalarOf_invariance P G Fs).1 (R u * (Quotient.out (e u))⁻¹) hb
        (P.tc.rat (Quotient.out (e u)) * h)).symm
  have hsum : Summable (fun β : Q => scalarOf P G Fs.f Fs.fC
      (P.tc.rat (Quotient.out β) * g)) :=
    (eisenstein_summable P G hs Fs g).of_norm_bounded fun _ => le_rfl
  have hsmallSum : Summable (fun δ : Fˣ ⧸ G.Δ => scalarOf P G Fs.f Fs.fC
      (P.tc.rat (diagGL (Quotient.out δ)) * g)) :=
    (hsum.comp_injective (e.injective.comp Sum.inl_injective)).congr
      (fun δ => hrep (Sum.inl δ) g)
  obtain ⟨_, habs, _⟩ := eisenstein_integral_tsum_on_compact P G hs Fs g K hK B hB hBK
  let I (β : Q) : ℂ := ∫ x in B, scalarOf P G Fs.f Fs.fC
    (P.tc.rat (Quotient.out β) * nInf P x * g)
  have hsumI : Summable I := habs.of_norm_bounded fun _ => norm_integral_le_integral_norm _
  have hrepI (p : (Fˣ ⧸ G.Δ) × F) : I (e (Sum.inr p)) =
      ∫ x in B, scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out p.1) * weylGL * upperGL p.2) * nInf P x * g) := by
    apply integral_congr_ae
    filter_upwards [] with x
    simpa only [R, Sum.elim_inr, mul_assoc] using hrep (Sum.inr p) (nInf P x * g)
  have hbigSum : Summable (fun p : (Fˣ ⧸ G.Δ) × F => ∫ x in B, scalarOf P G Fs.f Fs.fC
      (P.tc.rat (diagGL (Quotient.out p.1) * weylGL * upperGL p.2) * nInf P x * g)) :=
    (hsumI.comp_injective (e.injective.comp Sum.inr_injective)).congr hrepI
  have hsmallIntegral (δ : Fˣ ⧸ G.Δ) :
      (∫ x in B, scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out δ)) * nInf P x * g)) =
      ((volume B).toReal : ℂ) * scalarOf P G Fs.f Fs.fC
        (P.tc.rat (diagGL (Quotient.out δ)) * g) := by
    simp_rw [scalarOf_diag_unipotent P G Fs]
    rw [setIntegral_const, Complex.real_smul]
    rfl
  have hvolC : ((volume B).toReal : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hvol
  have hpsi0 (x : InfinitePlace F → ℂ) : psiInf (0 : F) x = 1 := by
    simp [psiInf, psiC]
  refine ⟨hsmallSum, hbigSum, ?_⟩
  simp only [torusCoeff, Complex.ofReal_inv, neg_zero, hpsi0, mul_one]
  rw [eisenstein_bruhat_integral_on_compact P G hs Fs g K hK B hB hBK]
  simp_rw [hsmallIntegral]
  rw [tsum_mul_left, mul_add, ← mul_assoc, inv_mul_cancel₀ hvolC, one_mul]


end Eis

end ArtinPrimitiveRoots.A1.Theta

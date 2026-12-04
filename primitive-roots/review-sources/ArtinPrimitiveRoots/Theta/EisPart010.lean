import ArtinPrimitiveRoots.Theta.EisPart009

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

/-- Compare any ideal-lattice domain with a bounded measurable domain, including periodic integrals. -/
theorem ideal_periodic_domain_comparison (D : FieldData F)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (Pd : Set (InfinitePlace F → ℂ))
    (hPd : IsAddFundamentalDomain
      ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) Pd volume) :
    ∃ Pb : Set (InfinitePlace F → ℂ), MeasurableSet Pb ∧ IsCompact (closure Pb) ∧
      IsAddFundamentalDomain
        ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) Pb volume ∧
      volume Pd = volume Pb ∧ 0 < (volume Pb).toReal ∧
      ∀ f : (InfinitePlace F → ℂ) → ℂ,
        (∀ t ∈ ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom),
          ∀ x, f (t + x) = f x) → (∫ x in Pd, f x) = ∫ x in Pb, f x := by
  classical
  let : IsTotallyComplex F := D.isTotallyComplex
  let I : (FractionalIdeal (nonZeroDivisors (𝓞 F)) F)ˣ := Units.mk0 𝔞 h𝔞
  let b₀ := mixedEmbedding.fractionalIdealLatticeBasis F I
  let e := ArtinPrimitiveRoots.A1.Spec.complexPlaceLinearEquiv (F := F)
  let b := b₀.map e
  let j : mixedEmbedding.mixedSpace F →ₗ[ℤ] (InfinitePlace F → ℂ) :=
    e.toLinearMap.restrictScalars ℤ
  have hj (y : F) : j (mixedEmbedding F y) = infEmbA y := by
    ext w
    simp [j, e, ArtinPrimitiveRoots.A1.Spec.complexPlaceLinearEquiv, infEmbA,
      mixedEmbedding]
  have hlat : (Submodule.span ℤ (Set.range b)).toAddSubgroup =
      (𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom := by
    have hrange : Set.range b = j '' Set.range b₀ := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨b₀ i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
    have hspanMap : Submodule.span ℤ (Set.range b) =
        (Submodule.span ℤ (Set.range b₀)).map j := by
      rw [hrange, ← Submodule.map_span]
    have hspan₀ : Submodule.span ℤ (Set.range b₀) = mixedEmbedding.idealLattice F I :=
      mixedEmbedding.span_idealLatticeBasis F I
    have hspan (x : InfinitePlace F → ℂ) :
        x ∈ Submodule.span ℤ (Set.range b) ↔
          ∃ y : F, y ∈ (I : Submodule (𝓞 F) F) ∧ infEmbA y = x := by
      rw [hspanMap, Submodule.mem_map]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [hspan₀] at hz
        obtain ⟨y, hy, rfl⟩ := (mixedEmbedding.mem_idealLattice F I).mp hz
        exact ⟨y, hy, hj y⟩
      · rintro ⟨y, hy, rfl⟩
        apply Submodule.mem_map.mpr
        refine ⟨mixedEmbedding F y, ?_, hj y⟩
        rw [hspan₀]
        exact (mixedEmbedding.mem_idealLattice F I).mpr ⟨y, hy, rfl⟩
    apply AddSubgroup.ext
    intro x
    change x ∈ Submodule.span ℤ (Set.range b) ↔
      x ∈ (I : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom
    rw [hspan]
    rfl
  let Pb := ZSpan.fundamentalDomain b
  have hcompact : IsCompact (closure Pb) :=
    (ZSpan.fundamentalDomain_isBounded b).isCompact_closure
  have hfinite : volume Pb ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono subset_closure) hcompact.measure_lt_top).ne
  have hpositive : 0 < (volume Pb).toReal :=
    ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero b) hfinite
  let : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  have hPb : IsAddFundamentalDomain
      (Submodule.span ℤ (Set.range b)).toAddSubgroup Pb volume :=
    ZSpan.isAddFundamentalDomain' b volume
  have hPd' : IsAddFundamentalDomain
      (Submodule.span ℤ (Set.range b)).toAddSubgroup Pd volume := by
    rw [hlat]
    exact hPd
  refine ⟨Pb, ZSpan.fundamentalDomain_measurableSet b, hcompact, ?_,
    hPd'.measure_eq hPb, hpositive, ?_⟩
  · rwa [hlat] at hPb
  · intro f hf
    apply hPd'.setIntegral_eq hPb
    intro t x
    change f ((t : InfinitePlace F → ℂ) + x) = f x
    exact hf t (by rw [← hlat]; exact t.property) x

/-- The complex-place covolume of a nonzero fractional ideal in the global Haar normalization. -/
theorem ideal_domain_covolume (D : FieldData F)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (Pd : Set (InfinitePlace F → ℂ))
    (hPd : IsAddFundamentalDomain
      ((𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom) Pd volume) :
    (volume Pd).toReal = κF F * (FractionalIdeal.absNorm 𝔞 : ℝ) := by
  classical
  let : IsTotallyComplex F := D.isTotallyComplex
  let : IsEmpty {w : InfinitePlace F // w.IsReal} :=
    ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.mpr
      (IsTotallyComplex.isComplex w.1)) w.2⟩
  let : IsProbabilityMeasure
      (volume : Measure ({w : InfinitePlace F // w.IsReal} → ℝ)) :=
    ⟨by simp [volume_pi]⟩
  let ec : {w : InfinitePlace F // w.IsComplex} ≃ InfinitePlace F :=
    { toFun := Subtype.val
      invFun := fun w => ⟨w, IsTotallyComplex.isComplex w⟩
      left_inv := fun w => by rfl
      right_inv := fun w => by rfl }
  let e := ArtinPrimitiveRoots.A1.Spec.complexPlaceLinearEquiv (F := F)
  let E := e.toContinuousLinearEquiv
  have he : MeasurePreserving E volume volume := by
    exact (volume_measurePreserving_piCongrLeft (fun _ : InfinitePlace F => ℂ) ec).comp
      measurePreserving_snd
  have hes : MeasurePreserving E.symm volume volume :=
    MeasurePreserving.symm E.toHomeomorph.toMeasurableEquiv he
  let I : (FractionalIdeal (nonZeroDivisors (𝓞 F)) F)ˣ := Units.mk0 𝔞 h𝔞
  let L := mixedEmbedding.idealLattice F I
  let Lc := ZLattice.comap ℝ L E.symm.toLinearMap
  have hemb (y : F) : E (mixedEmbedding F y) = infEmbA y := by
    ext w
    rfl
  have hlat : Lc.toAddSubgroup =
      (𝔞 : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom := by
    apply AddSubgroup.ext
    intro x
    change E.symm x ∈ mixedEmbedding.idealLattice F I ↔
      x ∈ (I : Submodule (𝓞 F) F).toAddSubgroup.map infEmbA.toAddMonoidHom
    rw [mixedEmbedding.mem_idealLattice]
    constructor
    · rintro ⟨y, hy, heq⟩
      refine ⟨y, hy, ?_⟩
      have h := congrArg E heq
      change infEmbA y = x
      simpa only [hemb, E.apply_symm_apply] using h
    · rintro ⟨y, hy, heq⟩
      refine ⟨y, hy, ?_⟩
      apply E.injective
      change infEmbA y = x at heq
      simpa only [hemb, E.apply_symm_apply] using heq
  have hfd : IsAddFundamentalDomain Lc Pd volume := by
    change IsAddFundamentalDomain Lc.toAddSubgroup Pd volume
    rw [hlat]
    exact hPd
  have hn : NumberField.InfinitePlace.nrComplexPlaces F = numComplex F := Fintype.card_congr ec
  calc
    (volume Pd).toReal = ZLattice.covolume Lc volume := by
      simpa only [measureReal_def] using
        (ZLattice.covolume_eq_measure_fundamentalDomain Lc volume hfd).symm
    _ = ZLattice.covolume L volume := ZLattice.covolume_comap L volume volume hes
    _ = (FractionalIdeal.absNorm 𝔞 : ℝ) * (2⁻¹ : ℝ) ^ NumberField.InfinitePlace.nrComplexPlaces F *
        Real.sqrt |(NumberField.discr F : ℝ)| := by
      exact mixedEmbedding.covolume_idealLattice F I
    _ = κF F * (FractionalIdeal.absNorm 𝔞 : ℝ) := by
      simp only [κF, hn, zpow_neg, zpow_natCast, inv_pow]
      ring

/-- Finite translation fixation and rational automorphy imply ideal periodicity at infinity. -/
theorem eisenstein_ideal_periodic
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (hs : 1 / 2 < s.re) (Fs : GlobalSection P G s)
    (g : P.tc.G) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
    (hfix : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC (h * (g⁻¹ * nFin P ξ * g)) = scalarOf P G Fs.f Fs.fC h) :
    ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ x : InfinitePlace F → ℂ,
      eisenstein P G Fs (nInf P (infEmbA ξ + x) * g) =
        eisenstein P G Fs (nInf P x * g) := by
  classical
  have hupper (a b : ℂ) : upperM ℂ a * upperM ℂ b = upperM ℂ b * upperM ℂ a := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upperM, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  have hcomm (ξ : F) (x : InfinitePlace F → ℂ) :
      P.tc.rat (upperGL ξ) * nInf P x = nInf P x * P.tc.rat (upperGL ξ) := by
    obtain ⟨r, hq, hf, hc⟩ := P.nS_components
      ((0 : ∀ v : S.Sf, v.1.adicCompletion F), x)
    have hf1 (v : FinPlace F) : P.compF v r = 1 := by
      simpa using hf v
    have hRP : P.ratRP (upperGL ξ) * r = r * P.ratRP (upperGL ξ) := by
      apply P.comp_ext
      · intro v
        simp only [map_mul, hf1, mul_one, one_mul]
      · intro w
        have hu : Matrix.GeneralLinearGroup.map w.embedding (upperGL ξ) =
            upperM ℂ (w.embedding ξ) := by
          apply Units.ext
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.GeneralLinearGroup.map, upperGL, upperM]
        rw [map_mul, map_mul, P.compC_ratRP, hc, hu]
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
        exact congrArg (fun a : GL (Fin 2) ℂ => (QuotientGroup.mk a : PGL2 ℂ))
          (hupper (w.embedding ξ) (x w))
    have h := congrArg P.q hRP
    simpa only [map_mul, P.q_ratRP, hq, nInf] using h
  have hni (x y : InfinitePlace F → ℂ) : nInf P (x + y) = nInf P x * nInf P y := by
    dsimp only [nInf]
    have hp : ((0 : ∀ v : S.Sf, v.1.adicCompletion F), x + y) =
        ((0 : ∀ v : S.Sf, v.1.adicCompletion F), x) +
          ((0 : ∀ v : S.Sf, v.1.adicCompletion F), y) := by simp
    rw [hp, ofAdd_add, map_mul]
  have hrat (ξ : F) : P.tc.rat (upperGL ξ) * P.tc.rat (upperGL (-ξ)) = 1 := by
    have hu : upperGL ξ * upperGL (-ξ) = 1 := by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [upperGL, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← map_mul, hu, map_one]
  intro ξ hξ x
  have hk : ∀ h, scalarOf P G Fs.f Fs.fC
      (h * (g⁻¹ * nFin P (-ξ) * g)) = scalarOf P G Fs.f Fs.fC h :=
    hfix (-ξ) ((𝔞 : Submodule (𝓞 F) F).neg_mem hξ)
  have hfactor : P.tc.rat (upperGL ξ) *
      (nInf P x * g * (g⁻¹ * nFin P (-ξ) * g)) =
        nInf P (infEmbA ξ + x) * g := by
    simp only [nFin, map_neg, neg_neg]
    calc
      P.tc.rat (upperGL ξ) * (nInf P x * g *
          (g⁻¹ * (P.tc.rat (upperGL (-ξ)) * nInf P (infEmbA ξ)) * g)) =
          P.tc.rat (upperGL ξ) * nInf P x * P.tc.rat (upperGL (-ξ)) *
            nInf P (infEmbA ξ) * g := by group
      _ = nInf P x * (P.tc.rat (upperGL ξ) * P.tc.rat (upperGL (-ξ))) *
          nInf P (infEmbA ξ) * g := by
        rw [hcomm]
        group
      _ = nInf P x * nInf P (infEmbA ξ) * g := by rw [hrat, mul_one]
      _ = nInf P (infEmbA ξ + x) * g := by rw [← hni, add_comm]
  calc
    eisenstein P G Fs (nInf P (infEmbA ξ + x) * g) =
        eisenstein P G Fs (P.tc.rat (upperGL ξ) *
          (nInf P x * g * (g⁻¹ * nFin P (-ξ) * g))) := by rw [hfactor]
    _ = eisenstein P G Fs (nInf P x * g * (g⁻¹ * nFin P (-ξ) * g)) :=
      (eisenstein_automorphic P G hs Fs).1 _ _
    _ = eisenstein P G Fs (nInf P x * g) :=
      (eisenstein_automorphic P G hs Fs).2.2 _ hk _


end Eis

end ArtinPrimitiveRoots.A1.Theta

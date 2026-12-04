import ArtinPrimitiveRoots.Theta.AssembleExteriorPart002

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1
open Module

variable {F : Type} [Field F] [NumberField F]


/-! ## P-ASSEMBLE -/

section Assemble

open MeasureTheory Filter Topology

variable {D : FieldData F} {CE : ℕ} {condη : Ideal (𝓞 F)} {S : SData F CE condη}
  {H : HilbertData F} {A : AddCharData F}

attribute [local instance] thetaExterior_residue_maximal thetaExterior_residue_field

lemma assembleAux_thetaExterior_localChiToLoc (D : FieldData F) (v : FinPlace F)
    (x : Fˣ) (hx : HeightOneSpectrum.valuation F v (x : F) = 1) :
    localChi D v (toLoc v x) = chi D v (x : F) := by
  have hval : Valued.v ((toLoc v x : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
    change Valued.v (algebraMap F (v.adicCompletion F) (x : F)) = 1
    simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation', hx]
  have hvalInv : Valued.v (((toLoc v x)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
    simp [hval]
  have hu : IsLocUnit v (toLoc v x) := by
    constructor
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers, hval]
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers, hvalInv]
  obtain ⟨a, ha, hta⟩ := assembleAux_thetaExterior_localUnitApproximant v (toLoc v x) hu
  have hvalSub : HeightOneSpectrum.valuation F v ((x : F) - (a : F)) < 1 := by
    have hta' : Valued.v
        (algebraMap F (v.adicCompletion F) ((x : F) - (a : F))) < 1 := by
      change Valued.v ((toLoc v x : v.adicCompletion F) -
        algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) < 1 at hta
      have hcast : (toLoc v x : v.adicCompletion F) =
          algebraMap F (v.adicCompletion F) (x : F) := rfl
      rw [hcast, ← map_sub] at hta
      exact hta
    simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation'] using hta'
  have hres : residue v (a : F) = residue v (x : F) := by
    have hvalSwap : HeightOneSpectrum.valuation F v ((a : F) - (x : F)) < 1 := by
      rw [show (a : F) - (x : F) = -((x : F) - (a : F)) by ring, Valuation.map_neg]
      exact hvalSub
    exact (assembleAux_thetaExterior_residueCongr v (a : F) (x : F) (v.valuation_le_one a)
      (le_of_eq hx) hvalSwap)
  have hchi := assembleAux_thetaExterior_chiCongr D v (a : F) (x : F) hres
  calc
    localChi D v (toLoc v x) = chi D v (a : F) :=
      assembleAux_thetaExterior_localChiOfApprox D v (toLoc v x) a ha hta
    _ = chi D v (x : F) := hchi

theorem assembleAux_thetaExterior_trace_eq_pair_sum_re [IsTotallyComplex F] (z : F) :
    (Algebra.trace ℚ F z : ℂ) =
      ∑ w : InfinitePlace F, (w.embedding z + ComplexEmbedding.conjugate w.embedding z) := by
  classical
  have htrace := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := z)
  have hring : (∑ φ : F →+* ℂ, φ z) = ∑ σ : F →ₐ[ℚ] ℂ, σ z := by
    exact Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) _ _ (fun _ => rfl)
  have hall : (Algebra.trace ℚ F z : ℂ) = ∑ φ : F →+* ℂ, φ z := by
    rw [hring.symm] at htrace
    exact htrace
  rw [hall]
  rw [← Finset.sum_fiberwise (s := Finset.univ)
    (g := fun φ : F →+* ℂ => InfinitePlace.mk φ) (f := fun φ => φ z)]
  apply Finset.sum_congr rfl
  intro w hw
  have hmk (φ : F →+* ℂ) : InfinitePlace.mk φ = w ↔
      φ = w.embedding ∨ φ = ComplexEmbedding.conjugate w.embedding := by
    constructor
    · intro h
      rw [← InfinitePlace.mk_embedding w] at h
      have h' := InfinitePlace.mk_eq_iff.mp h
      rcases h' with h' | h'
      · exact Or.inl (by simpa using h')
      · right
        have hc := congrArg ComplexEmbedding.conjugate h'
        simpa using hc
    · intro h
      rw [← InfinitePlace.mk_embedding w]
      apply InfinitePlace.mk_eq_iff.mpr
      rcases h with h | h
      · exact Or.inl (by simpa using h)
      · right
        have hc := congrArg ComplexEmbedding.conjugate h
        simpa using hc
  have hneq : w.embedding ≠ ComplexEmbedding.conjugate w.embedding := by
    intro h
    apply IsTotallyComplex.complexEmbedding_not_isReal w.embedding
    rw [ComplexEmbedding.isReal_iff]
    exact h.symm
  have hset : Finset.univ.filter (fun φ : F →+* ℂ => InfinitePlace.mk φ = w) =
      ({w.embedding, ComplexEmbedding.conjugate w.embedding} : Finset (F →+* ℂ)) := by
    ext φ
    simp [hmk]
  change (∑ φ ∈ Finset.univ.filter
    (fun φ : F →+* ℂ => InfinitePlace.mk φ = w), φ z) = _
  rw [hset, Finset.sum_pair hneq]

theorem assembleAux_thetaExterior_trace_eq_two_real_sum [IsTotallyComplex F] (z : F) :
    (Algebra.trace ℚ F z : ℂ) =
      (2 : ℂ) * ∑ w : InfinitePlace F, ((w.embedding z).re : ℂ) := by
  rw [assembleAux_thetaExterior_trace_eq_pair_sum_re]
  simp only [ComplexEmbedding.conjugate_coe_eq, Complex.add_conj]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [Finset.mul_sum]

theorem assembleAux_thetaExterior_archExp_eq_trace [IsTotallyComplex F] (z : F) :
    (∏ w : InfinitePlace F,
        Complex.exp (-(4 * Real.pi * Complex.I * ((w.embedding z).re : ℂ)))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (Algebra.trace ℚ F z : ℂ))) := by
  rw [← Complex.exp_sum]
  apply congrArg Complex.exp
  calc
    ∑ w : InfinitePlace F, -(4 * Real.pi * Complex.I * ((w.embedding z).re : ℂ)) =
        -(4 * Real.pi * Complex.I *
          ∑ w : InfinitePlace F, ((w.embedding z).re : ℂ)) := by
            rw [Finset.sum_neg_distrib, Finset.mul_sum]
    _ = -(2 * Real.pi * Complex.I * (Algebra.trace ℚ F z : ℂ)) := by
      rw [assembleAux_thetaExterior_trace_eq_two_real_sum]
      ring

lemma assembleAux_thetaExterior_e_singleOutside (D : FieldData F) (S : SData F CE condη)
    (A : AddCharData F) (v : FinPlace F) (hv : v ∉ S.Sf) (z : F)
    (hout : ∀ w : FinPlace F, w ∉ S.Sf → w ≠ v →
      HeightOneSpectrum.valuation F w z ≤ 1) :
    S.e A (S.diag z) * A.ψ v (algebraMap F (v.adicCompletion F) z) = 1 := by
  classical
  letI : IsTotallyComplex F := D.isTotallyComplex
  let f : FinPlace F → ℂ := fun w => A.ψ w (algebraMap F (w.adicCompletion F) z)
  have hfinite : (Function.mulSupport f).Finite := (A.trivial_on_F z).1
  have hsplit : (∏ᶠ w : FinPlace F, f w) =
      (∏ w ∈ S.Sf, f w) *
        ∏ᶠ w ∈ ((S.Sf : Set (FinPlace F))ᶜ), f w := by
    have h_union := finprod_mem_union' (hst := disjoint_compl_right)
      (hs := S.Sf.finite_toSet.inter_of_left _)
      (ht := Set.Finite.subset hfinite Set.inter_subset_right) (f := f)
    rw [Set.union_compl_self, finprod_mem_univ] at h_union
    rw [finprod_mem_coe_finset] at h_union
    exact h_union
  have houtside : ∀ w : FinPlace F, w ∉ S.Sf → w ≠ v → f w = 1 := by
    intro w hwS hw
    have hmem : algebraMap F (w.adicCompletion F) z ∈
        w.adicCompletionIntegers F := by
      change (z : w.adicCompletion F) ∈ w.adicCompletionIntegers F
      rw [HeightOneSpectrum.mem_adicCompletionIntegers,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      exact hout w hwS hw
    exact A.integral w _ hmem
  have htail : (∏ᶠ w ∈ ((S.Sf : Set (FinPlace F))ᶜ), f w) = f v := by
    have hsupp : ((S.Sf : Set (FinPlace F))ᶜ ∩ Function.mulSupport f) ⊆
        ({v} : Finset (FinPlace F)) := by
      intro w hw
      rcases hw with ⟨hwS, hwf⟩
      by_contra hne
      have hneV : w ≠ v := by
        intro hEq
        apply hne
        simp [hEq]
      exact (Function.mem_mulSupport.mp hwf) (houtside w hwS hneV)
    have hsingle : ↑({v} : Finset (FinPlace F)) ⊆
        (S.Sf : Set (FinPlace F))ᶜ := by
      intro w hw
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw
      simpa [hw] using hv
    rw [finprod_mem_eq_prod_of_subset f hsupp hsingle]
    simp
  have hglobal := (A.trivial_on_F z).2
  rw [hsplit, htail, ← assembleAux_thetaExterior_archExp_eq_trace (F := F) z] at hglobal
  change (∏ w ∈ S.Sf, A.ψ w (algebraMap F (w.adicCompletion F) z)) *
      A.ψ v (algebraMap F (v.adicCompletion F) z) *
      ∏ w : InfinitePlace F, psiC (w.embedding z) = 1 at hglobal
  have hSprod :
      (∏ w ∈ S.Sf, A.ψ w (algebraMap F (w.adicCompletion F) z)) =
        ∏ w : S.Sf, A.ψ w.1 (algebraMap F (w.1.adicCompletion F) z) := by
    exact (Finset.prod_coe_sort S.Sf
      (fun w => A.ψ w (algebraMap F (w.adicCompletion F) z))).symm
  have hglobal' :
      (∏ w : S.Sf, A.ψ w.1 (algebraMap F (w.1.adicCompletion F) z)) *
        ((∏ w : InfinitePlace F, psiC (w.embedding z)) *
          A.ψ v (algebraMap F (v.adicCompletion F) z)) = 1 := by
    calc
      _ = (∏ w ∈ S.Sf, A.ψ w (algebraMap F (w.adicCompletion F) z)) *
            A.ψ v (algebraMap F (v.adicCompletion F) z) *
            ∏ w : InfinitePlace F, psiC (w.embedding z) := by rw [← hSprod]; ac_rfl
      _ = 1 := hglobal
  simpa [SData.e, SData.diag, mul_assoc] using hglobal'

lemma assembleAux_thetaExterior_e_integralOutside (D : FieldData F) (S : SData F CE condη)
    (A : AddCharData F) (z : F)
    (hout : ∀ v : FinPlace F, v ∉ S.Sf →
      HeightOneSpectrum.valuation F v z ≤ 1) :
    S.e A (S.diag z) = 1 := by
  classical
  letI : IsTotallyComplex F := D.isTotallyComplex
  let f : FinPlace F → ℂ := fun v => A.ψ v (algebraMap F (v.adicCompletion F) z)
  have hfinite : (Function.mulSupport f).Finite := (A.trivial_on_F z).1
  have hsplit : (∏ᶠ w : FinPlace F, f w) =
      (∏ w ∈ S.Sf, f w) * ∏ᶠ w ∈ ((S.Sf : Set (FinPlace F))ᶜ), f w := by
    have h_union := finprod_mem_union' (hst := disjoint_compl_right)
      (hs := S.Sf.finite_toSet.inter_of_left _)
      (ht := Set.Finite.subset hfinite Set.inter_subset_right) (f := f)
    rw [Set.union_compl_self, finprod_mem_univ] at h_union
    rw [finprod_mem_coe_finset] at h_union
    exact h_union
  have htail : (∏ᶠ w ∈ ((S.Sf : Set (FinPlace F))ᶜ), f w) = 1 := by
    apply finprod_mem_eq_one_of_forall_eq_one
    intro w hw
    have hmem : algebraMap F (w.adicCompletion F) z ∈
        w.adicCompletionIntegers F := by
      change (z : w.adicCompletion F) ∈ w.adicCompletionIntegers F
      rw [HeightOneSpectrum.mem_adicCompletionIntegers,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      exact hout w hw
    exact A.integral w _ hmem
  have hglobal := (A.trivial_on_F z).2
  rw [hsplit, htail, ← assembleAux_thetaExterior_archExp_eq_trace (F := F) z] at hglobal
  simp only [mul_one] at hglobal
  have hSprod : (∏ w ∈ S.Sf, A.ψ w (algebraMap F (w.adicCompletion F) z)) =
      ∏ w : S.Sf, A.ψ w.1 (algebraMap F (w.1.adicCompletion F) z) :=
    (Finset.prod_coe_sort S.Sf
      (fun w => A.ψ w (algebraMap F (w.adicCompletion F) z))).symm
  have hglobal' :
      (∏ w : S.Sf, A.ψ w.1 (algebraMap F (w.1.adicCompletion F) z)) *
        ∏ w : InfinitePlace F,
          Complex.exp (-(4 * Real.pi * Complex.I * ((w.embedding z).re : ℂ))) = 1 := by
    calc
      _ = (∏ w ∈ S.Sf, f w) *
            ∏ w : InfinitePlace F,
              Complex.exp (-(4 * Real.pi * Complex.I * ((w.embedding z).re : ℂ))) := by
                simp only [f]
                rw [← hSprod]
      _ = 1 := by simpa only [f, psiC] using hglobal
  simpa [SData.e, SData.diag, psiC, mul_assoc] using hglobal'


end Assemble

end ArtinPrimitiveRoots.A1.Theta

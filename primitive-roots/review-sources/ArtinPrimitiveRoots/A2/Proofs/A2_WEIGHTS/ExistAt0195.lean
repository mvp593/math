import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0031

open NumberField IsDedekindDomain MeasureTheory
open Filter
open ArtinPrimitiveRoots A1 A2
open LineDeriv
open scoped FourierTransform RealInnerProductSpace
open scoped Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ArtinPrimitiveRoots.Proofs.a2_weights_p

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}
variable {D : FieldData F} {S : SData F CE condη}
variable {μ : ∀ v : FinPlace F, Theta.LocHaar v}
variable {A : AddCharData F}

private noncomputable local instance instMeasurableFS (S : SData F CE condη) :
    MeasurableSpace S.FS := borel S.FS

private local instance instBorelFS (S : SData F CE condη) : BorelSpace S.FS := ⟨rfl⟩

theorem integral_addHaarScalarFactor_complex
    {E : Type*} [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [MeasurableSpace E] [BorelSpace E] [LocallyCompactSpace E]
    (μ' μ : Measure E) [μ'.IsAddHaarMeasure] [μ.IsAddHaarMeasure]
    (f : E → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∫ x, f x ∂μ' =
      ((Measure.addHaarScalarFactor μ' μ).toReal : ℂ) * ∫ x, f x ∂μ := by
  let c : ℝ := (Measure.addHaarScalarFactor μ' μ : ℝ)
  have hfRe : Continuous (fun x => (f x).re) := Complex.continuous_re.comp hf
  have hfIm : Continuous (fun x => (f x).im) := Complex.continuous_im.comp hf
  have hfcRe : HasCompactSupport (fun x => (f x).re) := by
    apply hfc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal
    · intro x hx
      have hfx : f x ≠ 0 := by
        intro hzero
        exact (Function.mem_support.mp hx) (by simp [hzero])
      exact subset_closure (Function.mem_support.mpr hfx)
    · exact isClosed_tsupport _
  have hfcIm : HasCompactSupport (fun x => (f x).im) := by
    apply hfc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal
    · intro x hx
      have hfx : f x ≠ 0 := by
        intro hzero
        exact (Function.mem_support.mp hx) (by simp [hzero])
      exact subset_closure (Function.mem_support.mpr hfx)
    · exact isClosed_tsupport _
  have hRe0 := Measure.integral_isAddLeftInvariant_eq_smul_of_hasCompactSupport
    μ' μ hfRe hfcRe
  rw [MeasureTheory.integral_smul_nnreal_measure] at hRe0
  have hRe :
      (∫ x, (f x).re ∂μ') = c * ∫ x, (f x).re ∂μ := by
    simpa [c, smul_eq_mul, NNReal.smul_def] using hRe0
  have hIm0 := Measure.integral_isAddLeftInvariant_eq_smul_of_hasCompactSupport
    μ' μ hfIm hfcIm
  rw [MeasureTheory.integral_smul_nnreal_measure] at hIm0
  have hIm :
      (∫ x, (f x).im ∂μ') = c * ∫ x, (f x).im ∂μ := by
    simpa [c, smul_eq_mul, NNReal.smul_def] using hIm0
  have hInt' : Integrable f μ' := hf.integrable_of_hasCompactSupport hfc
  have hInt : Integrable f μ := hf.integrable_of_hasCompactSupport hfc
  have hReComm' := Complex.reCLM.integral_comp_comm hInt'
  have hReComm := Complex.reCLM.integral_comp_comm hInt
  have hImComm' := Complex.imCLM.integral_comp_comm hInt'
  have hImComm := Complex.imCLM.integral_comp_comm hInt
  have hReT : (∫ x, f x ∂μ').re = c * (∫ x, f x ∂μ).re := by
    calc
      (∫ x, f x ∂μ').re = ∫ x, (f x).re ∂μ' := by
        simpa only [Complex.reCLM_apply] using hReComm'.symm
      _ = c * ∫ x, (f x).re ∂μ := hRe
      _ = c * (∫ x, f x ∂μ).re := by
        simpa only [Complex.reCLM_apply] using congrArg (fun r : ℝ => c * r) hReComm
  have hImT : (∫ x, f x ∂μ').im = c * (∫ x, f x ∂μ).im := by
    calc
      (∫ x, f x ∂μ').im = ∫ x, (f x).im ∂μ' := by
        simpa only [Complex.imCLM_apply] using hImComm'.symm
      _ = c * ∫ x, (f x).im ∂μ := hIm
      _ = c * (∫ x, f x ∂μ).im := by
        simpa only [Complex.imCLM_apply] using congrArg (fun r : ℝ => c * r) hImComm
  apply Complex.ext
  · simpa [c, Complex.mul_re] using hReT
  · simpa [c, Complex.mul_im] using hImT

theorem finitePsi_isLocallyConstant (v : FinPlace F) (A : AddCharData F) :
    IsLocallyConstant (A.ψ v) := by
  let K := v.adicCompletion F
  let O : Set K := v.adicCompletionIntegers F
  have hOopen : IsOpen O := by
    change IsOpen (v.adicCompletionIntegers F : Set K)
    exact Valued.isOpen_valuationSubring K
  apply (IsLocallyConstant.iff_exists_open (A.ψ v)).2
  intro x
  let U : Set K := {y | y - x ∈ O}
  have hUopen : IsOpen U := by
    apply hOopen.preimage
    fun_prop
  refine ⟨U, hUopen, ?_, ?_⟩
  · change x - x ∈ O
    simp [O, HeightOneSpectrum.mem_adicCompletionIntegers]
  · intro y hy
    have hψ := A.integral v (y - x) hy
    calc
      A.ψ v y = A.ψ v (x + (y - x)) := by congr 1 <;> abel
      _ = A.ψ v x * A.ψ v (y - x) := AddChar.map_add_eq_mul (A.ψ v) x (y - x)
      _ = A.ψ v x := by rw [hψ]; simp

theorem finiteCharacterIntegrable
    (v : FinPlace F) (A : AddCharData F) (μ : Theta.LocHaar v)
    (f : v.adicCompletion F → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (y : v.adicCompletion F) :
    Integrable (fun x => f x * A.ψ v (-(x * y))) μ.μ := by
  let g : v.adicCompletion F → ℂ := fun x => f x * A.ψ v (-(x * y))
  have hχ : Continuous (fun x : v.adicCompletion F => A.ψ v (-(x * y))) := by
    exact (finitePsi_isLocallyConstant v A).continuous.comp (by fun_prop)
  have hg : Continuous g := hf.mul hχ
  have hsupport : Function.support g ⊆ tsupport f := by
    intro x hx
    by_contra hnot
    have hfzero : f x = 0 := by
      by_contra hne
      exact hnot (subset_closure (Function.mem_support.mpr hne))
    exact (Function.mem_support.mp hx) (by simp [g, hfzero])
  have htsupport : tsupport g ⊆ tsupport f :=
    closure_minimal hsupport (isClosed_tsupport f)
  have hcompact : IsCompact (tsupport g) := hfc.of_isClosed_subset
    (isClosed_tsupport g) htsupport
  exact hg.integrable_of_hasCompactSupport hcompact

theorem tensorFunction_continuous
    (arch : SData.ArchSchwartz F) (finite : ∀ v : S.Sf, S.FiniteTest v) :
    Continuous (S.tensorFunction arch finite) := by
  change Continuous (fun x : S.FS => arch x.2 * ∏ v : S.Sf, (finite v).1 (x.1 v))
  apply Continuous.mul
  · exact arch.continuous.comp continuous_snd
  · apply continuous_finsetProd Finset.univ
    intro v hv
    exact (finite v).2.1.comp ((continuous_apply v).comp continuous_fst)

theorem globalAddChar_continuous (S : SData F CE condη) (A : AddCharData F) :
    Continuous (S.e A) := by
  unfold SData.e
  apply Continuous.mul
  · apply continuous_finsetProd Finset.univ
    intro v hv
    exact (finitePsi_isLocallyConstant v.1 A).continuous.comp
      ((continuous_apply v).comp continuous_fst)
  · apply continuous_finsetProd Finset.univ
    intro w hw
    have hψ : Continuous (A1.psiC) := by unfold A1.psiC; fun_prop
    exact hψ.comp ((continuous_apply w).comp continuous_snd)

theorem globalKernel_continuous (S : SData F CE condη) (A : AddCharData F)
    (y : S.FS) : Continuous (fun x : S.FS => S.e A (-(x * y))) := by
  apply (globalAddChar_continuous S A).comp
  exact continuous_neg.comp (continuous_id.mul continuous_const)

theorem psiC_norm_one (z : ℂ) : ‖A1.psiC z‖ = 1 := by
  unfold A1.psiC
  rw [Complex.norm_exp]
  have hre : (-(4 * Real.pi * Complex.I * (z.re : ℂ))).re = 0 := by simp
  rw [hre, Real.exp_zero]


end ArtinPrimitiveRoots.Proofs.a2_weights_p

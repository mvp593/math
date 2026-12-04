import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0031
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0338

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

noncomputable def referenceFourierScale
    (sd : S.SelfDualMeasure A) : ℂ := by
  letI : Measure.IsAddHaarMeasure (sd.measure) := sd.isHaar
  letI : Measure.IsAddHaarMeasure (referenceAddHaar S μ) := referenceAddHaar_isHaar S μ
  exact ((Measure.addHaarScalarFactor sd.measure (referenceAddHaar S μ)).toReal : ℂ)

theorem tensorFourier_actual
    (sd : S.SelfDualMeasure A) (arch : SData.ArchSchwartz F)
    (finite : ∀ v : S.Sf, S.FiniteTest v)
    (hcompact : HasCompactSupport (S.tensorFunction arch finite)) (y : S.FS) :
    S.fourier A sd.measure (S.tensorFunction arch finite) y =
      referenceFourierScale (μ := μ) sd *
        ((∏ v : S.Sf, ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
          v.1 A (μ v.1) (finite v).1 (y.1 v)) *
          ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiFourier
            (arch : (InfinitePlace F → ℂ) → ℂ) y.2) := by
  let g : S.FS → ℂ := fun x => S.tensorFunction arch finite x * S.e A (-(x * y))
  letI : Measure.IsAddHaarMeasure (sd.measure) := sd.isHaar
  letI : Measure.IsAddHaarMeasure (referenceAddHaar S μ) := referenceAddHaar_isHaar S μ
  have hgcont : Continuous g := by
    exact (tensorFunction_continuous arch finite).mul (globalKernel_continuous S A y)
  have hgsupport : Function.support g ⊆ tsupport (S.tensorFunction arch finite) := by
    intro x hx
    by_contra hnot
    have hzero : S.tensorFunction arch finite x = 0 := by
      by_contra hne
      exact hnot (subset_closure (Function.mem_support.mpr hne))
    exact (Function.mem_support.mp hx) (by simp [g, hzero])
  have hgt : tsupport g ⊆ tsupport (S.tensorFunction arch finite) :=
    closure_minimal hgsupport (isClosed_tsupport _)
  have hgcompact : HasCompactSupport g := hcompact.of_isClosed_subset
    (isClosed_tsupport g) hgt
  have hscale := integral_addHaarScalarFactor_complex sd.measure
    (referenceAddHaar S μ) g hgcont hgcompact
  have hreference := tensorFourier_reference (S := S) (μ := μ) (A := A)
    arch finite y
  unfold SData.fourier
  change (∫ x, g x ∂sd.measure) = _
  calc
    _ = referenceFourierScale (μ := μ) sd *
        ∫ x, g x ∂referenceAddHaar S μ := hscale
    _ = _ := congrArg (fun z : ℂ => referenceFourierScale (μ := μ) sd * z) hreference

def pArchProduct (arch : InfinitePlace F → SchwartzMap ℂ ℂ)
    (z : InfinitePlace F → ℂ) : ℂ :=
  ∏ w : InfinitePlace F, arch w (z w)

theorem pArchSlice_schwartz (W0 : S.FS → ℂ)
    (hW0 : W0 ∈ S.BruhatSchwartz)
    (x : ∀ v : S.Sf, v.1.adicCompletion F) :
    ∃ g : SchwartzMap (InfinitePlace F → ℂ) ℂ, ∀ z, g z = W0 (x, z) := by
  classical
  change W0 ∈ Submodule.span ℂ (Set.range fun p :
    SData.ArchSchwartz F × (∀ v : S.Sf, S.FiniteTest v) => S.tensorFunction p.1 p.2)
    at hW0
  refine Submodule.span_induction
    (p := fun f _ => ∃ g : SchwartzMap (InfinitePlace F → ℂ) ℂ,
      ∀ z, g z = f (x, z)) ?_ ?_ ?_ ?_ hW0
  · rintro f ⟨p, rfl⟩
    rcases p with ⟨a, fin⟩
    refine ⟨(∏ v : S.Sf, (fin v).1 (x v)) • a, ?_⟩
    intro z
    simp [SData.tensorFunction, mul_comm, mul_left_comm, mul_assoc]
  · refine ⟨0, ?_⟩
    intro z
    simp
  · intro f g hf hg hfp hgp
    rcases hfp with ⟨f', hf'⟩
    rcases hgp with ⟨g', hg'⟩
    refine ⟨f' + g', ?_⟩
    intro z
    simp [hf', hg']
  · intro c f hf hfp
    rcases hfp with ⟨f', hf'⟩
    refine ⟨c • f', ?_⟩
    intro z
    simp [hf']

theorem pArchProduct_schwartz_of_bruhat
    (arch : InfinitePlace F → SchwartzMap ℂ ℂ)
    (finite : ∀ v : S.Sf, S.FiniteTest v) (W0 : S.FS → ℂ)
    (hW0 : W0 ∈ S.BruhatSchwartz)
    (hTensor : ∀ y, W0 y =
      (∏ v : S.Sf, (finite v).1 (y.1 v)) * pArchProduct arch y.2)
    (hW0ne : ∃ y, W0 y ≠ 0) :
    ∃ g : SchwartzMap (InfinitePlace F → ℂ) ℂ, ∀ z, g z = pArchProduct arch z := by
  classical
  obtain ⟨y, hy⟩ := hW0ne
  let c : ℂ := ∏ v : S.Sf, (finite v).1 (y.1 v)
  have hc : c ≠ 0 := by
    have hprod : c * pArchProduct arch y.2 ≠ 0 := by
      simpa [c, hTensor] using hy
    exact left_ne_zero_of_mul hprod
  obtain ⟨g, hg⟩ := pArchSlice_schwartz (S := S) W0 hW0 y.1
  refine ⟨c⁻¹ • g, ?_⟩
  intro z
  have hslice : W0 (y.1, z) = c * pArchProduct arch z := by
    simpa [c] using hTensor (y.1, z)
  change c⁻¹ * g z = pArchProduct arch z
  rw [hg z, hslice]
  field_simp [hc]

theorem pArchProduct_hasCompactSupport
    (arch : InfinitePlace F → SchwartzMap ℂ ℂ)
    (finite : ∀ v : S.Sf, S.FiniteTest v) (W0 : S.FS → ℂ)
    (hTensor : ∀ y, W0 y =
      (∏ v : S.Sf, (finite v).1 (y.1 v)) * pArchProduct arch y.2)
    (hcompact : HasCompactSupport W0) (hW0ne : ∃ y, W0 y ≠ 0) :
    HasCompactSupport (pArchProduct arch) := by
  classical
  obtain ⟨y, hy⟩ := hW0ne
  let c : ℂ := ∏ v : S.Sf, (finite v).1 (y.1 v)
  have hc : c ≠ 0 := by
    have hprod : c * pArchProduct arch y.2 ≠ 0 := by
      simpa [c, hTensor] using hy
    exact left_ne_zero_of_mul hprod
  let K : Set S.FS := tsupport W0
  let P : Set (InfinitePlace F → ℂ) := (fun z : S.FS => z.2) '' K
  have hP : IsCompact P := hcompact.image (by fun_prop)
  have hsupport : Function.support (pArchProduct arch) ⊆ P := by
    intro z hz
    have harch : pArchProduct arch z ≠ 0 := Function.mem_support.mp hz
    have hW : W0 (y.1, z) ≠ 0 := by
      rw [hTensor]
      simpa [c] using mul_ne_zero hc harch
    have hmem : (y.1, z) ∈ K := subset_closure (Function.mem_support.mpr hW)
    exact ⟨(y.1, z), hmem, rfl⟩
  have hts : tsupport (pArchProduct arch) ⊆ P :=
    closure_minimal hsupport hP.isClosed
  exact hP.of_isClosed_subset (isClosed_tsupport _) hts

theorem pArchProduct_schwartz_of_compactTensor
    (arch : InfinitePlace F → SchwartzMap ℂ ℂ)
    (finite : ∀ v : S.Sf, S.FiniteTest v) (W0 : S.FS → ℂ)
    (hTensor : ∀ y, W0 y =
      (∏ v : S.Sf, (finite v).1 (y.1 v)) * pArchProduct arch y.2)
    (hcompact : HasCompactSupport W0) (hW0ne : ∃ y, W0 y ≠ 0) :
    ∃ g : SchwartzMap (InfinitePlace F → ℂ) ℂ, ∀ z, g z = pArchProduct arch z := by
  have hgcomp : HasCompactSupport (pArchProduct arch) :=
    pArchProduct_hasCompactSupport arch finite W0 hTensor hcompact hW0ne
  have hgsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pArchProduct arch) := by
    unfold pArchProduct
    fun_prop
  refine ⟨hgcomp.toSchwartzMap hgsmooth, ?_⟩
  intro z
  rfl

noncomputable def pArchVolumeMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℂ) :=
  Measure.pi fun _ : ι => (volume : Measure ℂ)


end ArtinPrimitiveRoots.Proofs.a2_weights_p

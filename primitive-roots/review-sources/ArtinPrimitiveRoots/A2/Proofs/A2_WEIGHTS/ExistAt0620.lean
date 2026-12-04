import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0031
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0470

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

theorem pArchVolumeMeasure_isHaar (ι : Type*) [Fintype ι] :
    Measure.IsAddHaarMeasure (pArchVolumeMeasure ι) := by
  letI : ∀ w : ι, Measure.IsAddHaarMeasure (volume : Measure ℂ) :=
    fun _ => inferInstance
  letI : ∀ w : ι, SigmaFinite (volume : Measure ℂ) := fun _ => inferInstance
  change Measure.IsAddHaarMeasure
    (Measure.pi fun _ : ι => (volume : Measure ℂ))
  infer_instance

noncomputable def pArchFourierScale (ι : Type*) [Fintype ι] : ℂ := by
  letI : LocallyCompactSpace (ι → ℂ) := inferInstance
  letI : Measure.IsAddHaarMeasure
      (ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiSelfDualHaar ι) :=
    ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiSelfDualHaar_isAddHaar
  letI : Measure.IsAddHaarMeasure (pArchVolumeMeasure ι) := pArchVolumeMeasure_isHaar ι
  exact ((Measure.addHaarScalarFactor
    (ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiSelfDualHaar ι)
    (pArchVolumeMeasure ι)).toReal : ℂ)

theorem pComplexPiFourier_product
    (arch : InfinitePlace F → SchwartzMap ℂ ℂ)
    (g : SchwartzMap (InfinitePlace F → ℂ) ℂ)
    (hg : ∀ z, g z = pArchProduct arch z)
    (hcompact : HasCompactSupport g) (x : InfinitePlace F → ℂ) :
    ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiFourier g x =
      pArchFourierScale (InfinitePlace F) * ∏ w : InfinitePlace F,
        ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz (arch w) (x w) := by
  classical
  let ν : Measure (InfinitePlace F → ℂ) := pArchVolumeMeasure (InfinitePlace F)
  let f : (InfinitePlace F → ℂ) → ℂ := fun z =>
    (∏ w : InfinitePlace F, A1.psiC (-(x w * z w))) * g z
  let fcoord : ∀ w : InfinitePlace F, ℂ → ℂ := fun w z =>
    A1.psiC (-(x w * z)) * arch w z
  let μcoord : ∀ w : InfinitePlace F, Measure ℂ := fun _ => volume
  letI : ∀ w : InfinitePlace F, SigmaFinite (μcoord w) := fun _ => inferInstance
  letI : SigmaFinite ν := by
    dsimp [ν, pArchVolumeMeasure]
    infer_instance
  letI : SFinite ν := inferInstance
  have hcoordInt (w : InfinitePlace F) : Integrable (fcoord w) (μcoord w) := by
    have hcharCont : Continuous (fun z : ℂ => A1.psiC (-(x w * z))) := by
      have hψ : Continuous A1.psiC := by unfold A1.psiC; fun_prop
      exact hψ.comp (by fun_prop)
    have hcharNorm (z : ℂ) : ‖A1.psiC (-(x w * z))‖ = 1 := psiC_norm_one _
    have hbase : Integrable (arch w) (μcoord w) := (arch w).integrable
    have hmul := hbase.mul_bdd hcharCont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => le_of_eq (hcharNorm z))
    dsimp [fcoord, μcoord]
    simpa [mul_comm] using hmul
  have hprodInt : Integrable
      (fun z : InfinitePlace F → ℂ => ∏ w : InfinitePlace F, fcoord w (z w)) ν := by
    dsimp [ν, pArchVolumeMeasure]
    exact Integrable.fintype_prod_dep hcoordInt
  have hintegrand (z : InfinitePlace F → ℂ) :
      f z = ∏ w : InfinitePlace F, fcoord w (z w) := by
    dsimp [f, fcoord]
    rw [hg z, pArchProduct, ← Finset.prod_mul_distrib]
  have hfactor := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := μcoord) (fun w z => fcoord w z)
  have hreference :
      ∫ z, f z ∂ν =
        ∏ w : InfinitePlace F,
          ∫ z : ℂ, fcoord w z ∂(μcoord w) := by
    calc
      _ = ∫ z, ∏ w : InfinitePlace F, fcoord w (z w) ∂ν := by
        apply integral_congr_ae
        filter_upwards with z
        exact hintegrand z
      _ = _ := by simpa [ν, μcoord, pArchVolumeMeasure] using hfactor
  have hloc (w : InfinitePlace F) :
      ∫ z : ℂ, fcoord w z ∂(μcoord w) =
        ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz (arch w) (x w) := by
    dsimp [fcoord, μcoord]
    rw [ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz_eq_integral]
    apply integral_congr_ae
    filter_upwards with z
    ring
  letI : Measure.IsAddHaarMeasure
      (ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiSelfDualHaar (InfinitePlace F)) :=
    ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiSelfDualHaar_isAddHaar
  letI : Measure.IsAddHaarMeasure ν := pArchVolumeMeasure_isHaar (InfinitePlace F)
  have hscale := integral_addHaarScalarFactor_complex
    (ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiSelfDualHaar (InfinitePlace F)) ν f
    (by
      have hcharCont : Continuous
          (fun z : InfinitePlace F → ℂ =>
            ∏ w : InfinitePlace F, A1.psiC (-(x w * z w))) := by
        apply continuous_finsetProd Finset.univ
        intro w hw
        have hψ : Continuous A1.psiC := by unfold A1.psiC; fun_prop
        exact hψ.comp (by fun_prop)
      exact hcharCont.mul g.continuous)
    (by
      have hsupport : Function.support f ⊆ tsupport g := by
        intro z hz
        by_contra hnot
        have hzero : g z = 0 := by
          by_contra hne
          exact hnot (subset_closure (Function.mem_support.mpr hne))
        exact (Function.mem_support.mp hz) (by simp [f, hzero])
      have hts : tsupport f ⊆ tsupport g :=
        closure_minimal hsupport (isClosed_tsupport _)
      exact hcompact.of_isClosed_subset (isClosed_tsupport _) hts)
  have hfourier : ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiFourier g x =
      ∫ z, f z ∂(ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiSelfDualHaar
        (InfinitePlace F)) := by
    unfold ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiFourier f
    rfl
  calc
    ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiFourier g x =
        ∫ z, f z ∂(ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiSelfDualHaar
          (InfinitePlace F)) := hfourier
    _ = pArchFourierScale (InfinitePlace F) * ∫ z, f z ∂ν := by
      simpa [pArchFourierScale] using hscale
    _ = pArchFourierScale (InfinitePlace F) *
        ∏ w : InfinitePlace F,
          ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz (arch w) (x w) := by
      rw [hreference]
      simp_rw [hloc]


end ArtinPrimitiveRoots.Proofs.a2_weights_p

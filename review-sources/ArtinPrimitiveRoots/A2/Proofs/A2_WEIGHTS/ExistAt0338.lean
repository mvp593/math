import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0031
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0043
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0195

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

theorem tensorFourier_reference
    (arch : SData.ArchSchwartz F) (finite : ∀ v : S.Sf, S.FiniteTest v) (y : S.FS) :
    S.fourier A (referenceAddHaar S μ) (S.tensorFunction arch finite) y =
      (∏ v : S.Sf, ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
        v.1 A (μ v.1) (finite v).1 (y.1 v)) *
        ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiFourier
          (arch : (InfinitePlace F → ℂ) → ℂ) y.2 := by
  classical
  let μFin : Measure (∀ v : S.Sf, v.1.adicCompletion F) :=
    Measure.pi fun v : S.Sf => (μ v.1).μ
  let μArch : Measure (InfinitePlace F → ℂ) :=
    ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiSelfDualHaar (InfinitePlace F)
  let finTerm : (∀ v : S.Sf, v.1.adicCompletion F) → ℂ := fun z =>
    ∏ v : S.Sf, (finite v).1 (z v) * A.ψ v.1 (-(y.1 v * z v))
  let archTerm : (InfinitePlace F → ℂ) → ℂ := fun z =>
    arch z * ∏ w : InfinitePlace F, A1.psiC (-(y.2 w * z w))
  letI : ∀ v : S.Sf, SigmaFinite ((μ v.1).μ) := fun v => by
    letI : ProperSpace (v.1.adicCompletion F) := bridgeFin_properSpace v.1
    letI : SigmaCompactSpace (v.1.adicCompletion F) := inferInstance
    infer_instance
  letI : Measure.IsAddHaarMeasure μArch :=
    ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiSelfDualHaar_isAddHaar
  letI : SigmaCompactSpace (InfinitePlace F → ℂ) := inferInstance
  letI : SFinite μArch := inferInstance
  letI : SFinite μFin := inferInstance
  have hglobal :
      ∫ x, S.tensorFunction arch finite x * S.e A (-(x * y)) ∂referenceAddHaar S μ =
        ∫ z, finTerm z.1 * archTerm z.2 ∂(μFin.prod μArch) := by
    letI : MeasurableSpace (ULift.{0} S.FS) := fsULiftProductMeas S
    letI : BorelSpace (ULift.{0} S.FS) := by
      letI : MeasurableSpace S.FS := fsProductMeas S
      letI : BorelSpace S.FS := ⟨fsProductMeas_eq_borel S⟩
      exact ULift.instBorelSpace
    unfold referenceAddHaar referenceAddHaarUp
    rw [MeasureTheory.integral_map_equiv (fsDownBorelMeasEquiv S)]
    rw [MeasureTheory.integral_map_equiv (fsUpProdMeasEquiv S)]
    apply integral_congr_ae
    filter_upwards with z
    change arch z.2 * (∏ v : S.Sf, (finite v).1 (z.1 v)) *
        ((∏ v : S.Sf, A.ψ v.1 (-(z.1 v * y.1 v))) *
          ∏ w : InfinitePlace F, A1.psiC (-(z.2 w * y.2 w))) = _
    let hFinChar :
        (∏ v : S.Sf, A.ψ v.1 (-(z.1 v * y.1 v))) =
          ∏ v : S.Sf, A.ψ v.1 (-(y.1 v * z.1 v)) := by
      apply Finset.prod_congr rfl
      intro v hv
      congr 1
      congr 1
      rw [mul_comm]
    let hArchChar :
        (∏ w : InfinitePlace F, A1.psiC (-(z.2 w * y.2 w))) =
          ∏ w : InfinitePlace F, A1.psiC (-(y.2 w * z.2 w)) := by
      apply Finset.prod_congr rfl
      intro w hw
      congr 1
      congr 1
      rw [mul_comm]
    have hProd :
        (∏ v ∈ S.Sf.attach, (finite v).1 (z.1 v)) *
          (∏ v ∈ S.Sf.attach, A.ψ v.1 (-(y.1 v * z.1 v))) =
        ∏ v ∈ S.Sf.attach, (finite v).1 (z.1 v) * A.ψ v.1 (-(y.1 v * z.1 v)) := by
      rw [← Finset.prod_mul_distrib]
    rw [hFinChar, hArchChar]
    dsimp [finTerm, archTerm]
    calc
      _ = (arch z.2 * ∏ w : InfinitePlace F, A1.psiC (-(y.2 w * z.2 w))) *
          ((∏ v ∈ S.Sf.attach, (finite v).1 (z.1 v)) *
            ∏ v ∈ S.Sf.attach, A.ψ v.1 (-(y.1 v * z.1 v))) := by ring
      _ = (arch z.2 * ∏ w : InfinitePlace F, A1.psiC (-(y.2 w * z.2 w))) *
          ∏ v ∈ S.Sf.attach, (finite v).1 (z.1 v) * A.ψ v.1 (-(y.1 v * z.1 v)) := by
            rw [hProd]
      _ = _ := by ring
  calc
    S.fourier A (referenceAddHaar S μ) (S.tensorFunction arch finite) y =
        ∫ x, S.tensorFunction arch finite x * S.e A (-(x * y)) ∂referenceAddHaar S μ := rfl
    _ = ∫ z, finTerm z.1 * archTerm z.2 ∂(μFin.prod μArch) := hglobal
    _ = (∫ z, finTerm z ∂μFin) * ∫ z, archTerm z ∂μArch :=
          MeasureTheory.integral_prod_mul finTerm archTerm
    _ = (∏ v : S.Sf, ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
          v.1 A (μ v.1) (finite v).1 (y.1 v)) *
        ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiFourier
          (arch : (InfinitePlace F → ℂ) → ℂ) y.2 := by
      have hfinProd := MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun v : S.Sf => (μ v.1).μ)
        (fun v z => (finite v).1 z * A.ψ v.1 (-(y.1 v * z)))
      have harchEq : ∫ z, archTerm z ∂μArch =
          ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiFourier
            (arch : (InfinitePlace F → ℂ) → ℂ) y.2 := by
        unfold ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiFourier
        dsimp [archTerm]
        apply integral_congr_ae
        filter_upwards with z
        change arch z * (∏ w : InfinitePlace F, A1.psiC (-(y.2 w * z w))) =
          (∏ w : InfinitePlace F, A1.psiC (-(y.2 w * z w))) * arch z
        ring
      have hfiniteEq : ∫ z, finTerm z ∂μFin =
          ∏ v : S.Sf, ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
            v.1 A (μ v.1) (finite v).1 (y.1 v) := by
        dsimp [μFin, finTerm]
        simpa [ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier, mul_comm] using hfinProd
      calc
        (∫ z, finTerm z ∂μFin) * ∫ z, archTerm z ∂μArch =
            (∏ v : S.Sf, ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
              v.1 A (μ v.1) (finite v).1 (y.1 v)) * ∫ z, archTerm z ∂μArch := by
                rw [hfiniteEq]
        _ = _ := by rw [harchEq]


end ArtinPrimitiveRoots.Proofs.a2_weights_p

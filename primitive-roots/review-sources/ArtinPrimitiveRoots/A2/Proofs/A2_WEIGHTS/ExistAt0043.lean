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

@[instance_reducible] noncomputable def fsProductMeas (S : SData F CE condη) :
    MeasurableSpace S.FS := Prod.instMeasurableSpace

theorem fsProductMeas_eq_borel (S : SData F CE condη) :
    fsProductMeas S = borel S.FS := by
  letI : MeasurableSpace S.FS := fsProductMeas S
  letI : BorelSpace S.FS := inferInstance
  exact BorelSpace.measurable_eq

noncomputable def fsULiftProductMeas (S : SData F CE condη) :
    MeasurableSpace (ULift.{0} S.FS) := @ULift.instMeasurableSpace S.FS (fsProductMeas S)

noncomputable def fsUpAddEquiv (S : SData F CE condη) : S.FS ≃+ ULift.{0} S.FS where
  toFun := ULift.up
  invFun := ULift.down
  left_inv _ := rfl
  right_inv x := by cases x; rfl
  map_add' _ _ := rfl

noncomputable def fsDownAddEquiv (S : SData F CE condη) : ULift.{0} S.FS ≃+ S.FS :=
  (fsUpAddEquiv S).symm

theorem fsUpMeasurableProd (S : SData F CE condη) :
    @Measurable S.FS (ULift.{0} S.FS) (fsProductMeas S) (fsULiftProductMeas S) ULift.up := by
  letI : MeasurableSpace S.FS := fsProductMeas S
  letI : MeasurableSpace (ULift.{0} S.FS) := fsULiftProductMeas S
  exact measurable_up

theorem fsDownMeasurableProd (S : SData F CE condη) :
    @Measurable (ULift.{0} S.FS) S.FS (fsULiftProductMeas S) (fsProductMeas S) ULift.down := by
  letI : MeasurableSpace S.FS := fsProductMeas S
  letI : MeasurableSpace (ULift.{0} S.FS) := fsULiftProductMeas S
  exact measurable_down

noncomputable def fsUpProdMeasEquiv (S : SData F CE condη) :
    @MeasurableEquiv S.FS (ULift.{0} S.FS) (fsProductMeas S) (fsULiftProductMeas S) := by
  letI : MeasurableSpace S.FS := fsProductMeas S
  letI : MeasurableSpace (ULift.{0} S.FS) := fsULiftProductMeas S
  exact @MeasurableEquiv.mk S.FS (ULift.{0} S.FS) (fsProductMeas S) (fsULiftProductMeas S)
    (fsUpAddEquiv S).toEquiv (fsUpMeasurableProd S) (fsDownMeasurableProd S)

noncomputable def fsDownBorelMeasEquiv (S : SData F CE condη) :
    @MeasurableEquiv (ULift.{0} S.FS) S.FS (fsULiftProductMeas S) (borel S.FS) := by
  letI : MeasurableSpace (ULift.{0} S.FS) := fsULiftProductMeas S
  letI : MeasurableSpace S.FS := borel S.FS
  have hEq := fsProductMeas_eq_borel S
  have hdown : @Measurable (ULift.{0} S.FS) S.FS (fsULiftProductMeas S)
      (borel S.FS) ULift.down := by
    apply Measurable.of_le_map
    change borel S.FS ≤ (fsULiftProductMeas S).map ULift.down
    calc
      _ = fsProductMeas S := hEq.symm
      _ ≤ _ := (fsDownMeasurableProd S).le_map
  have hup : @Measurable S.FS (ULift.{0} S.FS) (borel S.FS)
      (fsULiftProductMeas S) ULift.up := by
    apply Measurable.of_le_map
    change fsULiftProductMeas S ≤ (borel S.FS).map ULift.up
    calc
      _ ≤ (fsProductMeas S).map ULift.up := (fsUpMeasurableProd S).le_map
      _ = _ := congrArg (fun m => m.map ULift.up) hEq
  exact @MeasurableEquiv.mk (ULift.{0} S.FS) S.FS (fsULiftProductMeas S) (borel S.FS)
    (fsDownAddEquiv S).toEquiv hdown hup

noncomputable def referenceAddHaarProd
    (S : SData F CE condη) (μ : ∀ v : FinPlace F, Theta.LocHaar v) :
    @Measure S.FS (fsProductMeas S) :=
  (Measure.pi fun v : S.Sf => (μ v.1).μ).prod
    (ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiSelfDualHaar (InfinitePlace F))

theorem referenceAddHaarProd_isHaar
    (S : SData F CE condη) (μ : ∀ v : FinPlace F, Theta.LocHaar v) :
    @Measure.IsAddHaarMeasure S.FS inferInstance inferInstance (fsProductMeas S)
      (referenceAddHaarProd S μ) := by
  letI : MeasurableSpace S.FS := fsProductMeas S
  letI : BorelSpace S.FS := inferInstance
  letI : ∀ v : S.Sf, SigmaFinite ((μ v.1).μ) := fun v => by
    letI : ProperSpace (v.1.adicCompletion F) := bridgeFin_properSpace v.1
    letI : SigmaCompactSpace (v.1.adicCompletion F) := inferInstance
    infer_instance
  have hfin : Measure.IsAddHaarMeasure (Measure.pi fun v : S.Sf => (μ v.1).μ) :=
    inferInstance
  have harch : Measure.IsAddHaarMeasure
      (ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiSelfDualHaar (InfinitePlace F)) :=
    ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiSelfDualHaar_isAddHaar
  letI : Measure.IsAddHaarMeasure (Measure.pi fun v : S.Sf => (μ v.1).μ) := hfin
  letI : Measure.IsAddHaarMeasure
      (ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiSelfDualHaar (InfinitePlace F)) := harch
  letI : SFinite (Measure.pi fun v : S.Sf => (μ v.1).μ) := inferInstance
  letI : SFinite
      (ArtinPrimitiveRoots.Proofs.a2_zf_top.complexPiSelfDualHaar (InfinitePlace F)) := by
    letI : SigmaCompactSpace (InfinitePlace F → ℂ) := inferInstance
    infer_instance
  exact Measure.prod.instIsAddHaarMeasure _ _

noncomputable def fsProductBorelEquiv (S : SData F CE condη) :
    @MeasurableEquiv S.FS S.FS (fsProductMeas S) (borel S.FS) := by
  let hEq := fsProductMeas_eq_borel S
  have h₁ : @Measurable S.FS S.FS (fsProductMeas S) (borel S.FS) id := by
    apply Measurable.of_le_map
    change borel S.FS ≤ (fsProductMeas S).map id
    simpa only [MeasurableSpace.map_id] using hEq.symm.le
  have h₂ : @Measurable S.FS S.FS (borel S.FS) (fsProductMeas S) id := by
    apply Measurable.of_le_map
    change fsProductMeas S ≤ (borel S.FS).map id
    simpa only [MeasurableSpace.map_id] using hEq.le
  exact @MeasurableEquiv.mk S.FS S.FS (fsProductMeas S) (borel S.FS)
    (Equiv.refl S.FS) h₁ h₂

noncomputable def referenceAddHaarUp
    (S : SData F CE condη) (μ : ∀ v : FinPlace F, Theta.LocHaar v) :
    @Measure (ULift.{0} S.FS) (fsULiftProductMeas S) :=
  @Measure.map S.FS (ULift.{0} S.FS) (fsProductMeas S) (fsULiftProductMeas S)
    (fsUpProdMeasEquiv S) (referenceAddHaarProd S μ)

noncomputable def referenceAddHaar
    (S : SData F CE condη) (μ : ∀ v : FinPlace F, Theta.LocHaar v) :
    @Measure S.FS (borel S.FS) :=
  @Measure.map (ULift.{0} S.FS) S.FS (fsULiftProductMeas S) (borel S.FS)
    (fsDownBorelMeasEquiv S) (referenceAddHaarUp S μ)

theorem referenceAddHaarUp_isHaar
    (S : SData F CE condη) (μ : ∀ v : FinPlace F, Theta.LocHaar v) :
    @Measure.IsAddHaarMeasure (ULift.{0} S.FS) inferInstance inferInstance
      (fsULiftProductMeas S) (referenceAddHaarUp S μ) := by
  letI : MeasurableSpace S.FS := fsProductMeas S
  letI : BorelSpace S.FS := ⟨fsProductMeas_eq_borel S⟩
  letI : MeasurableSpace (ULift.{0} S.FS) := fsULiftProductMeas S
  letI : BorelSpace (ULift.{0} S.FS) := ULift.instBorelSpace
  letI : Measure.IsAddHaarMeasure (referenceAddHaarProd S μ) :=
    referenceAddHaarProd_isHaar S μ
  have h := (fsUpAddEquiv S).isAddHaarMeasure_map (referenceAddHaarProd S μ)
    (by change Continuous (fun x : S.FS => ULift.up x); fun_prop)
    (by change Continuous (fun x : ULift.{0} S.FS => ULift.down x); fun_prop)
  simpa [referenceAddHaarUp, fsUpProdMeasEquiv, fsUpAddEquiv] using h

theorem referenceAddHaar_isHaar
    (S : SData F CE condη) (μ : ∀ v : FinPlace F, Theta.LocHaar v) :
    @Measure.IsAddHaarMeasure S.FS inferInstance inferInstance (borel S.FS)
      (referenceAddHaar S μ) := by
  letI : MeasurableSpace (ULift.{0} S.FS) := fsULiftProductMeas S
  letI : BorelSpace (ULift.{0} S.FS) := by
    letI : MeasurableSpace S.FS := fsProductMeas S
    letI : BorelSpace S.FS := ⟨fsProductMeas_eq_borel S⟩
    exact ULift.instBorelSpace
  letI : Measure.IsAddHaarMeasure (referenceAddHaarUp S μ) :=
    referenceAddHaarUp_isHaar S μ
  have h := (fsDownAddEquiv S).isAddHaarMeasure_map
    (referenceAddHaarUp S μ)
    (by change Continuous (fun x : ULift.{0} S.FS => ULift.down x); fun_prop)
    (by change Continuous (fun x : S.FS => ULift.up x); fun_prop)
  simpa [referenceAddHaar, fsDownBorelMeasEquiv, fsDownAddEquiv] using h


end ArtinPrimitiveRoots.Proofs.a2_weights_p

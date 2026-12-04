import ArtinPrimitiveRoots.A2.Reflection.MissingPart006

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Filter Topology Asymptotics
open scoped Classical FourierTransform Pointwise
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section Reflection
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)

attribute [local instance] rfResidueMaximal rfResidueField
theorem reflectionAux_rf_class_eq_one_of_T5_support (z : S.FSˣ)
    (hzU : z.val.1 ∈ R.T.U) : cls z = 1 := by
  classical
  have hcFin := R.T.U_spec.2.2.2.2.2.1 z.val.1 hzU
  rcases hcFin with ⟨cFinVal, hcFinVal⟩
  have hzFin (v : S.Sf) : z.val.1 v ≠ 0 := by
    have hprod := (Prod.isUnit_iff.mp z.isUnit).1
    have hpi := (Pi.isUnit_iff.mp hprod) v
    exact (isUnit_iff_ne_zero.mp hpi)
  have hcFinNe (v : S.Sf) : cFinVal v ≠ 0 := by
    intro hz
    have hpow : cFinVal v ^ 6 = z.val.1 v := by
      simpa using (congrFun hcFinVal v).symm
    apply hzFin v
    simpa [hz] using hpow.symm
  let cFinUnit : ∀ v : S.Sf, (v.1.adicCompletion F)ˣ :=
    fun v => Units.mk0 (cFinVal v) (hcFinNe v)
  choose cArchVal hcArchVal using fun w : InfinitePlace F =>
    IsAlgClosed.exists_pow_nat_eq (z.val.2 w) (by norm_num : 0 < 6)
  have hzArch (w : InfinitePlace F) : z.val.2 w ≠ 0 := by
    have hprod := (Prod.isUnit_iff.mp z.isUnit).2
    have hpi := (Pi.isUnit_iff.mp hprod) w
    exact (isUnit_iff_ne_zero.mp hpi)
  have hcArchNe (w : InfinitePlace F) : cArchVal w ≠ 0 := by
    intro hz
    have hpow := hcArchVal w
    apply hzArch w
    simpa [hz] using hpow.symm
  let cArchUnit : ∀ w : InfinitePlace F, ℂˣ :=
    fun w => Units.mk0 (cArchVal w) (hcArchNe w)
  let c : S.FSˣ := {
    val := (fun v => (cFinUnit v : v.1.adicCompletion F),
      fun w => (cArchUnit w : ℂ))
    inv := (fun v => ((cFinUnit v)⁻¹ : v.1.adicCompletion F),
      fun w => ((cArchUnit w)⁻¹ : ℂ))
    val_inv := by
      ext v
      · exact congrArg (fun x => x.toCompletion) (Units.val_inv (cFinUnit v))
      · exact Units.val_inv (cArchUnit v)
    inv_val := by
      ext v
      · exact congrArg (fun x => x.toCompletion) (Units.inv_val (cFinUnit v))
      · exact Units.inv_val (cArchUnit v)
  }
  have hcPow : c ^ (6 : ℕ) = z := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val]
    ext v
    · exact congrArg (fun x => x.toCompletion) ((congrFun hcFinVal v).symm)
    · simpa [c, cArchUnit] using hcArchVal v
  change (QuotientGroup.mk z : S.V) = 1
  rw [QuotientGroup.eq_one_iff]
  change z ∈ (powMonoidHom 6 : S.FSˣ →* S.FSˣ).range
  exact MonoidHom.mem_range.mpr ⟨c, hcPow⟩

end Reflection

end ArtinPrimitiveRoots.A2

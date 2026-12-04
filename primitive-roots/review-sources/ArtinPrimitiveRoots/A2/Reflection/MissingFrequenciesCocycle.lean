import ArtinPrimitiveRoots.A2.Reflection.MissingFrequenciesSupport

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
theorem reflectionAux_rf_forward_frequencies_cocycle :
      (∀ u ν y, bCut (Bd := Bd) y * unrotated R u (S.diagU ν * y) ≠ 0 → sCocycle (D := D) (H := H) (S.diagU ν) y = 1) := by
  intro u ν y hne
  have hb : bCut (Bd := Bd) y ≠ 0 := by
    intro hz
    apply hne
    simp [hz]
  have hUrot : unrotated R u (S.diagU ν * y) ≠ 0 := by
    intro hz
    apply hne
    simp [hz]
  have hsc : sCocycle (D := D) (H := H) (S.diagU ν) y ≠ 0 := by
    unfold sCocycle
    apply pow_ne_zero
    have hHS : ((S.HS H (S.diagU ν) y : Fˣ) : F) ≠ 0 := Units.ne_zero _
    intro hz
    exact hHS (D.σ0.injective (by simpa using hz))
  have hfac : R.T.WS (R.chars.L u)
      (R.C.aS (S.diagU ν) * R.C.aS y) =
        sCocycle (D := D) (H := H) (S.diagU ν) y *
          unrotated R u (S.diagU ν * y) := by
    rw [R.C.aS_mul]
    rw [R.T.WS_genuine (R.chars.L u) (R.mem_family u)]
    simp [sCocycle, unrotated, muThree, map_pow]
  have hWSprod : R.T.WS (R.chars.L u)
      (R.C.aS (S.diagU ν) * R.C.aS y) ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero hsc hUrot
  have hWSbase : R.T.WS (R.chars.L u)
      (R.C.aS (S.diagU ν * y)) ≠ 0 := by
    have hmul := R.C.aS_mul (S.diagU ν) y
    have hgen := R.T.WS_genuine (R.chars.L u) (R.mem_family u)
      (muThree D (S.HS H (S.diagU ν) y)) (R.C.aS (S.diagU ν * y))
    rw [hmul, hgen] at hWSprod
    have hζ : (((muThree D (S.HS H (S.diagU ν) y) : rootsOfUnity 3 ℂ) : ℂˣ) : ℂ) ≠ 0 :=
      Units.ne_zero _
    intro hz
    apply hWSprod
    rw [hz]
    simp
  let z : S.FSˣ := S.diagU ν * y
  have hT5 := R.T.T5 (R.chars.L u) (R.mem_family u) z
  have hzU : z.val.1 ∈ R.T.U := by
    by_contra hout
    have hz0 : R.T.WS (R.chars.L u) (R.C.aS z) = 0 := by
      rw [hT5]
      simp [hout]
    exact hWSbase (by simpa [z] using hz0)
  have hbClass : cls y ∈ Bd.B := by
    by_contra hnot
    apply hb
    simp [bCut, hnot]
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
  have hzClass : cls z = 1 := by
    change (QuotientGroup.mk z : S.V) = 1
    rw [QuotientGroup.eq_one_iff]
    change z ∈ (powMonoidHom 6 : S.FSˣ →* S.FSˣ).range
    exact MonoidHom.mem_range.mpr ⟨c, hcPow⟩
  have hclassProd : cls (S.diagU ν) * cls y = 1 := by
    simpa [cls, z] using hzClass
  have hνClass : cls (S.diagU ν) = (cls y)⁻¹ := by
    exact (mul_eq_one_iff_eq_inv.mp hclassProd)
  have hνB : cls (S.diagU ν) ∈ Bd.B := by
    rw [hνClass]
    exact Bd.B.inv_mem hbClass
  have hHS := Bd.isotropic (S.diagU ν) y hνB hbClass
  simp [sCocycle, hHS]

end Reflection

end ArtinPrimitiveRoots.A2

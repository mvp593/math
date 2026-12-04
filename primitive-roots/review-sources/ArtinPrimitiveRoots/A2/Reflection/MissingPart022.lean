import ArtinPrimitiveRoots.A2.Reflection.MissingPart021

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
def reflectionAux_rf_localUnitSubgroup (v : FinPlace F) :
    Subgroup ((v.adicCompletion F)ˣ) where
  carrier := ArtinPrimitiveRoots.A1.Theta.IsLocUnit v
  one_mem' := by
    constructor <;> simp [HeightOneSpectrum.mem_adicCompletionIntegers]
  mul_mem' := by
    intro a b ha hb
    constructor
    · exact mul_mem ha.1 hb.1
    · simpa [Units.val_inv_eq_inv_val] using (mul_mem hb.2 ha.2)
  inv_mem' := by
    intro a ha
    exact ⟨ha.2, ha.1⟩

def reflectionAux_rf_localChiUnitHom (D : FieldData F) (v : FinPlace F)
    (hv6 : (6 : 𝓞 F) ∉ v.asIdeal) : reflectionAux_rf_localUnitSubgroup v →* ℂˣ where
  toFun u := Units.mk0 (localChi D v u.1) (by
    have h6 := (ArtinPrimitiveRoots.A1.Theta.localChi_basic (D := D) (v := v) hv6).2.2.2.1
      u.1 u.2
    intro hzero
    rw [hzero] at h6
    norm_num at h6)
  map_one' := by
    apply Units.ext
    exact (ArtinPrimitiveRoots.A1.Theta.localChi_basic (D := D) (v := v) hv6).1
  map_mul' := by
    intro u u'
    apply Units.ext
    exact (ArtinPrimitiveRoots.A1.Theta.localChi_basic (D := D) (v := v) hv6).2.2.1
      u.1 u'.1 u.2 u'.2

theorem reflectionAux_rf_localChi_zpow (D : FieldData F) (v : FinPlace F)
    (hv6 : (6 : 𝓞 F) ∉ v.asIdeal) (u : (v.adicCompletion F)ˣ)
    (hu : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v u) (e : ℤ) :
    localChi D v (u ^ e) = localChi D v u ^ e := by
  let u' : reflectionAux_rf_localUnitSubgroup v := ⟨u, hu⟩
  have h := congrArg (fun z : ℂˣ => (z : ℂ))
    ((reflectionAux_rf_localChiUnitHom D v hv6).map_zpow u' e)
  dsimp [reflectionAux_rf_localChiUnitHom] at h
  simpa [u', reflectionAux_rf_localUnitSubgroup, Units.val_zpow_eq_zpow_val] using h

theorem reflectionAux_rf_local_ordv_mul (v : FinPlace F) (x y : (v.adicCompletion F)ˣ) :
    ordv v (x * y) = ordv v x + ordv v y := by
  have hx0 : Valued.v (x : v.adicCompletion F) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr x.ne_zero
  have hy0 : Valued.v (y : v.adicCompletion F) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr y.ne_zero
  have hxy0 : Valued.v ((x * y : (v.adicCompletion F)ˣ) : v.adicCompletion F) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (mul_ne_zero x.ne_zero y.ne_zero)
  have hxy : Valued.v ((x * y : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      Valued.v (x : v.adicCompletion F) * Valued.v (y : v.adicCompletion F) := by simp
  unfold ordv
  rw [WithZero.toAdd_unzero_eq_log hxy0,
    WithZero.toAdd_unzero_eq_log hx0, WithZero.toAdd_unzero_eq_log hy0]
  rw [hxy, WithZero.log_mul hx0 hy0]
  ring

theorem reflectionAux_rf_local_ordv_zpow (v : FinPlace F) (x : (v.adicCompletion F)ˣ) (e : ℤ) :
    ordv v (x ^ e) = e * ordv v x := by
  have hx0 : Valued.v (x : v.adicCompletion F) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr x.ne_zero
  have he0 : Valued.v ((x ^ e : (v.adicCompletion F)ˣ) : v.adicCompletion F) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (Units.ne_zero (x ^ e))
  have hpow : Valued.v ((x ^ e : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      (Valued.v (x : v.adicCompletion F)) ^ e := by simp
  unfold ordv
  rw [WithZero.toAdd_unzero_eq_log he0, WithZero.toAdd_unzero_eq_log hx0]
  rw [hpow, WithZero.log_zpow]
  simp [zsmul_eq_mul]

theorem reflectionAux_rf_ordv_zero_of_localUnit (v : FinPlace F) (x : (v.adicCompletion F)ˣ)
    (hx : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v x) : ordv v x = 0 := by
  have hx0 : Valued.v (x : v.adicCompletion F) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr x.ne_zero
  have hxle : Valued.v (x : v.adicCompletion F) ≤ 1 := by
    rw [← HeightOneSpectrum.mem_adicCompletionIntegers]
    exact hx.1
  have hInvLe : (Valued.v (x : v.adicCompletion F))⁻¹ ≤ 1 := by
    have hle : Valued.v (((x⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)) ≤ 1 := by
      rw [← HeightOneSpectrum.mem_adicCompletionIntegers]
      exact hx.2
    have hvalInv : Valued.v (((x⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)) =
        (Valued.v (x : v.adicCompletion F))⁻¹ := by simp
    rw [← hvalInv]
    exact hle
  have hxpos : 0 < Valued.v (x : v.adicCompletion F) :=
    pos_iff_ne_zero.mpr hx0
  have hxge : 1 ≤ Valued.v (x : v.adicCompletion F) :=
    (inv_le_one₀ hxpos).mp hInvLe
  have hval : Valued.v (x : v.adicCompletion F) = 1 := le_antisymm hxle hxge
  unfold ordv
  rw [WithZero.toAdd_unzero_eq_log hx0, hval]
  simp

theorem reflectionAux_rf_valued_eq_exp_neg_ordv (v : FinPlace F) (x : (v.adicCompletion F)ˣ) :
    Valued.v (x : v.adicCompletion F) = WithZero.exp (-ordv v x) := by
  have hx0 : Valued.v (x : v.adicCompletion F) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr x.ne_zero
  rw [← WithZero.exp_log hx0]
  simp [ordv, WithZero.toAdd_unzero_eq_log hx0]

theorem reflectionAux_rf_local_addchar_trivial_of_ord_nonneg (v : FinPlace F)
    (x : (v.adicCompletion F)ˣ) (hx : 0 ≤ ordv v x) : A.ψ v (x : v.adicCompletion F) = 1 := by
  have hval : Valued.v (x : v.adicCompletion F) = WithZero.exp (-ordv v x) :=
    reflectionAux_rf_valued_eq_exp_neg_ordv v x
  have hle : Valued.v (x : v.adicCompletion F) ≤ 1 := by
    rw [hval]
    exact WithZero.exp_le_one_iff.mpr (by omega)
  have hmem : (x : v.adicCompletion F) ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    exact hle
  exact A.integral v (x : v.adicCompletion F) hmem

theorem reflectionAux_rf_valued_lt_one_le_exp_neg_one (v : FinPlace F)
    (z : v.adicCompletion F) (hz : Valued.v z < 1) :
    Valued.v z ≤ WithZero.exp (-1 : ℤ) := by
  by_cases hz0 : Valued.v z = 0
  · simp [hz0]
  · lift Valued.v z to ℤ using hz0 with n hn
    have hnlt : n < 0 := by
      have hz' : WithZero.exp n < WithZero.exp 0 := by simpa [hn] using hz
      exact (WithZero.exp_lt_exp).mp hz'
    have hnle : n ≤ -1 := by omega
    have hle' : WithZero.exp n ≤ WithZero.exp (-1 : ℤ) :=
      (WithZero.exp_le_exp).2 hnle
    simpa [hn] using hle'

theorem reflectionAux_rf_localChi_has_approximant (D : FieldData F) (v : FinPlace F)
    (hv6 : (6 : 𝓞 F) ∉ v.asIdeal) (u : (v.adicCompletion F)ˣ)
    (hu : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v u) :
    ∃ a : 𝓞 F, a ∉ v.asIdeal ∧
      Valued.v ((u : v.adicCompletion F) - algebraMap F _ (algebraMap (𝓞 F) F a)) < 1 := by
  have hchi6 :=
    ArtinPrimitiveRoots.A1.Theta.localChi_basic (D := D) (v := v) hv6 |>.2.2.2.1 u hu
  have hchiNe : localChi D v u ≠ 0 := by
    intro hzero
    rw [hzero] at hchi6
    norm_num at hchi6
  by_contra hno
  have hzero : localChi D v u = 0 := by
    rw [ArtinPrimitiveRoots.A1.localChi, dif_neg hno]
  exact hchiNe hzero

theorem reflectionAux_rf_local_phase_approximant
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (v : FinPlace F) (hv : v ∉ S.Sf)
    (u : (v.adicCompletion F)ˣ) (a : 𝓞 F) (ha : a ∉ v.asIdeal)
    (hclose : Valued.v ((u : v.adicCompletion F) -
      algebraMap F _ (algebraMap (𝓞 F) F a)) < 1) :
    A.ψ v ((toLoc v (primeGen R v))⁻¹ * (u : v.adicCompletion F)) =
      A.ψ v (algebraMap F (v.adicCompletion F)
        ((algebraMap (𝓞 F) F a) / (primeGen R v : F))) := by
  let pLoc := toLoc v (primeGen R v)
  let aF : F := algebraMap (𝓞 F) F a
  have hpVal : Valued.v (pLoc : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    change Valued.v (algebraMap F (v.adicCompletion F) (primeGen R v : F)) = _
    calc
      Valued.v (algebraMap F (v.adicCompletion F) (primeGen R v : F)) =
          v.valuation F (primeGen R v : F) :=
            v.valuedAdicCompletion_eq_valuation' (primeGen R v : F)
      _ = WithZero.exp (-1 : ℤ) := reflectionAux_rf_local_primeGen_valuation R v hv
  have hnumle : Valued.v ((u : v.adicCompletion F) - algebraMap F _ aF) ≤
      WithZero.exp (-1 : ℤ) := reflectionAux_rf_valued_lt_one_le_exp_neg_one v _ hclose
  have hdivval : Valued.v (((u : v.adicCompletion F) - algebraMap F _ aF) / pLoc) ≤ 1 := by
    rw [map_div₀, hpVal]
    have hpPos : 0 < WithZero.exp (-1 : ℤ) :=
      lt_of_le_of_ne zero_le (Ne.symm WithZero.exp_ne_zero)
    exact (div_le_one₀ hpPos).2 hnumle
  have herrorInt :
      (((u : v.adicCompletion F) - algebraMap F _ aF) / pLoc) ∈
        v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    exact hdivval
  have herror : A.ψ v (((u : v.adicCompletion F) - algebraMap F _ aF) / pLoc) = 1 :=
    A.integral v _ herrorInt
  have hsum :
      (u : v.adicCompletion F) / pLoc =
        (algebraMap F (v.adicCompletion F) aF) / pLoc +
          ((u : v.adicCompletion F) - algebraMap F _ aF) / pLoc := by
    field_simp [pLoc, Units.ne_zero (primeGen R v)]
    ring
  have hfirst :
      (algebraMap F (v.adicCompletion F) aF) / pLoc =
        algebraMap F (v.adicCompletion F) (aF / (primeGen R v : F)) := by
    change (algebraMap F (v.adicCompletion F) aF) /
        algebraMap F (v.adicCompletion F) (primeGen R v : F) = _
    rw [← map_div₀]
  calc
    A.ψ v ((toLoc v (primeGen R v))⁻¹ * (u : v.adicCompletion F)) =
        A.ψ v ((u : v.adicCompletion F) / pLoc) := by
          congr 1
          simp [pLoc, div_eq_mul_inv, mul_comm]
    _ = A.ψ v ((algebraMap F (v.adicCompletion F) aF) / pLoc +
          ((u : v.adicCompletion F) - algebraMap F _ aF) / pLoc) := by rw [hsum]
    _ = A.ψ v ((algebraMap F (v.adicCompletion F) aF) / pLoc) *
          A.ψ v (((u : v.adicCompletion F) - algebraMap F _ aF) / pLoc) :=
            (A.ψ v).map_add_eq_mul _ _
    _ = A.ψ v (algebraMap F (v.adicCompletion F) (aF / (primeGen R v : F))) := by
          rw [hfirst, herror, mul_one]
    _ = _ := by rfl


end Reflection

end ArtinPrimitiveRoots.A2

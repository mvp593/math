import ArtinPrimitiveRoots.Theta.LocalIntFin25

open MeasureTheory Filter
open Topology

set_option autoImplicit false

open NumberField IsDedekindDomain
open ArtinPrimitiveRoots.Proofs.th_jacquet_p
open scoped Classical Valued

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-INT -/

open MeasureTheory Filter

section LocalInt

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

set_option maxHeartbeats 5000000

noncomputable def localIntAux_localUnitShell.charPower (D : FieldData F) (j : ℤ)
    (x : localIntAux_localUnitShell v) : ℂ := localChi D v (localIntAux_localUnitShell.unit x) ^ j

theorem localIntAux_localUnitShell_charPower_locallyConstant (D : FieldData F)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal) (j : ℤ) :
    IsLocallyConstant (localIntAux_localUnitShell.charPower (D := D) (v := v) j) := by
  apply (IsLocallyConstant.iff_eventually_eq
    (localIntAux_localUnitShell.charPower (D := D) (v := v) j)).2
  intro x
  have hballopen : IsOpen (ball v 1) := by
    exact v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero
  let U : Set (localIntAux_localUnitShell v) :=
    {y | (y : v.adicCompletion F) - x ∈ ball v 1}
  have hUopen : IsOpen U := by
    change IsOpen ((fun y : localIntAux_localUnitShell v => (y : v.adicCompletion F) - x) ⁻¹' ball v 1)
    exact hballopen.preimage (continuous_subtype_val.sub continuous_const)
  have hxU : x ∈ U := by
    change (x : v.adicCompletion F) - x ∈ ball v 1
    simp [ball]
  filter_upwards [hUopen.mem_nhds hxU] with y hy
  exact localIntAux_localUnitShell_charPower_congr D hv j x y hy

noncomputable def localIntAux_localChiPowerField (D : FieldData F) (j : ℤ)
    (x : v.adicCompletion F) : ℂ :=
  if hx : x ≠ 0 then localChi D v (Units.mk0 x hx) ^ j else 0

theorem localIntAux_localChiPowerField_integrableOn (D : FieldData F) (μ : LocHaar v)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal) (j : ℤ) :
    IntegrableOn (localIntAux_localChiPowerField D j) (localIntAux_localUnitShell v) μ.μ := by
  have hcont : ContinuousOn (localIntAux_localChiPowerField D j) (localIntAux_localUnitShell v) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : (localIntAux_localUnitShell v).domRestrict (localIntAux_localChiPowerField D j) =
        localIntAux_localUnitShell.charPower (D := D) (v := v) j := by
      funext x
      simp [localIntAux_localChiPowerField, localIntAux_localUnitShell.charPower, localIntAux_localUnitShell.unit,
        localIntAux_localUnitShell_ne_zero]
    rw [heq]
    exact (localIntAux_localUnitShell_charPower_locallyConstant (v := v) D hv j).continuous
  exact hcont.integrableOn_compact (localIntAux_localUnitShell_compact v)


end LocalInt

end ArtinPrimitiveRoots.A1.Theta

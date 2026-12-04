import ArtinPrimitiveRoots.Theta.LocalIntFin29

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

attribute [local instance] localResidueMaximal localResidueField

theorem localIntAux_localUnitShell_charPower_integral_eq_zero (D : FieldData F) (μ : LocHaar v)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal) (j : ℤ) (a : (v.adicCompletion F)ˣ)
    (ha : Valued.v (a : v.adicCompletion F) = 1)
    (hχ : localChi D v a ^ j ≠ 1) :
    ∫ x in localIntAux_localUnitShell v, localIntAux_localChiPowerField D j x ∂μ.μ = 0 := by
  have haLoc : IsLocUnit v a := by
    have hai : Valued.v ((a⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
      simp [ha]
    constructor
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers, ha]
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers, hai]
  have habs : absFin v a = 1 := by
    unfold absFin
    rw [dif_pos (HeightOneSpectrum.absNorm_ne_zero v), ha]
    simp
  let f : v.adicCompletion F → ℂ :=
    (localIntAux_localUnitShell v).indicator (localIntAux_localChiPowerField D j)
  have hmeas : MeasurableSet (localIntAux_localUnitShell v) := (localIntAux_localUnitShell_compact v).measurableSet
  have hf : Integrable f μ.μ := by
    dsimp [f]
    exact (localIntAux_localChiPowerField_integrableOn D μ hv j).integrable_indicator hmeas
  have hca0 : localChi D v a ≠ 0 := by
    have h := (localChi_basic (D := D) (v := v) hv).2.2.2.1 a haLoc
    intro hz
    rw [hz] at h
    norm_num at h
  have hpoint (x : v.adicCompletion F) :
      f ((a : v.adicCompletion F) * x) = localChi D v a ^ j * f x := by
    by_cases hx : x ∈ localIntAux_localUnitShell v
    · let xU : localIntAux_localUnitShell v := ⟨x, hx⟩
      have hxval : Valued.v x = 1 := hx
      have haxval : Valued.v ((a : v.adicCompletion F) * x) = 1 := by
        rw [map_mul, ha, hxval]
        simp
      have hax : (a : v.adicCompletion F) * x ∈ localIntAux_localUnitShell v := haxval
      let axU : localIntAux_localUnitShell v := ⟨(a : v.adicCompletion F) * x, hax⟩
      have hxne : x ≠ 0 := localIntAux_localUnitShell_ne_zero xU
      have haxne : (a : v.adicCompletion F) * x ≠ 0 := localIntAux_localUnitShell_ne_zero axU
      have huEq : Units.mk0 ((a : v.adicCompletion F) * x) haxne =
          a * localIntAux_localUnitShell.unit xU := by
        apply Units.ext
        rfl
      have hχx0 : localChi D v (localIntAux_localUnitShell.unit xU) ≠ 0 := by
        have h := (localChi_basic (D := D) (v := v) hv).2.2.2.1
          (localIntAux_localUnitShell.unit xU) (localIntAux_localUnitShell_isLocUnit xU)
        intro hz
        rw [hz] at h
        norm_num at h
      have hχxEq : localIntAux_localUnitShell.unit xU = Units.mk0 x hxne := by
        apply Units.ext
        rfl
      have hχmul :
          localChi D v (a * localIntAux_localUnitShell.unit xU) =
            localChi D v a * localChi D v (localIntAux_localUnitShell.unit xU) :=
        (localChi_basic (D := D) (v := v) hv).2.2.1 a (localIntAux_localUnitShell.unit xU)
          haLoc (localIntAux_localUnitShell_isLocUnit xU)
      have hpow :
          (localChi D v a * localChi D v (localIntAux_localUnitShell.unit xU)) ^ j =
            localChi D v a ^ j * localChi D v (localIntAux_localUnitShell.unit xU) ^ j := by
        simpa [Mathlib.Tactic.FieldSimp.zpow', hca0, hχx0] using
          (Mathlib.Tactic.FieldSimp.mul_zpow' j
            (localChi D v a) (localChi D v (localIntAux_localUnitShell.unit xU)))
      have hfa : f ((a : v.adicCompletion F) * x) =
          localChi D v (Units.mk0 ((a : v.adicCompletion F) * x) haxne) ^ j := by
        simp [f, hax, localIntAux_localChiPowerField, haxne]
      have hfx : f x = localChi D v (Units.mk0 x hxne) ^ j := by
        simp [f, hx, localIntAux_localChiPowerField, hxne]
      calc
        f ((a : v.adicCompletion F) * x) =
            localChi D v (a * localIntAux_localUnitShell.unit xU) ^ j := by rw [hfa, huEq]
        _ = (localChi D v a * localChi D v (localIntAux_localUnitShell.unit xU)) ^ j := by
          rw [hχmul]
        _ = localChi D v a ^ j * localChi D v (localIntAux_localUnitShell.unit xU) ^ j := hpow
        _ = localChi D v a ^ j * f x := by rw [hχxEq, ← hfx]
    · have hax : (a : v.adicCompletion F) * x ∉ localIntAux_localUnitShell v := by
        intro hax
        apply hx
        change Valued.v ((a : v.adicCompletion F) * x) = 1 at hax
        rw [map_mul, ha] at hax
        simpa [localIntAux_localUnitShell] using hax
      simp [f, hx, hax]
  have hlin :
      (∫ x, f ((a : v.adicCompletion F) * x) ∂μ.μ) =
        localChi D v a ^ j * ∫ x, f x ∂μ.μ := by
    calc
      _ = ∫ x, localChi D v a ^ j * f x ∂μ.μ := by
        apply integral_congr_ae
        filter_upwards with x
        exact hpoint x
      _ = localChi D v a ^ j * ∫ x, f x ∂μ.μ := by rw [integral_const_mul]
  have hscale := LocHaar.integral_comp_mul μ a f
  rw [habs] at hscale
  have hscale' :
      (∫ x, f ((a : v.adicCompletion F) * x) ∂μ.μ) = ∫ x, f x ∂μ.μ := by
    simpa using hscale
  have hI :
      (∫ x in localIntAux_localUnitShell v, localIntAux_localChiPowerField D j x ∂μ.μ) =
        ∫ x, f x ∂μ.μ := by
    symm
    simpa [f] using (MeasureTheory.integral_indicator hmeas
      (f := localIntAux_localChiPowerField D j) (μ := μ.μ))
  have hEq : localChi D v a ^ j *
      (∫ x in localIntAux_localUnitShell v, localIntAux_localChiPowerField D j x ∂μ.μ) =
        ∫ x in localIntAux_localUnitShell v, localIntAux_localChiPowerField D j x ∂μ.μ := by
    calc
      _ = ∫ x, f ((a : v.adicCompletion F) * x) ∂μ.μ := by rw [hI, hlin]
      _ = ∫ x, f x ∂μ.μ := hscale'
      _ = _ := hI.symm
  have hmul :
      (localChi D v a ^ j - 1) *
        (∫ x in localIntAux_localUnitShell v, localIntAux_localChiPowerField D j x ∂μ.μ) = 0 := by
    rw [sub_mul, one_mul, hEq]
    ring
  rcases mul_eq_zero.mp hmul with hzero | hzero
  · exact (False.elim (hχ (sub_eq_zero.mp hzero)))
  · exact hzero

theorem localIntAux_localUnitShell_chiPower_integral (D : FieldData F) (μ : LocHaar v)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal) (l : ℕ) :
    ∫ x in localIntAux_localUnitShell v, localIntAux_localChiPowerField D (-2 * (l : ℤ)) x ∂μ.μ =
      if 3 ∣ l then 1 - (qv v)⁻¹ else 0 := by
  let j : ℤ := -2 * (l : ℤ)
  by_cases h3div : 3 ∣ l
  · obtain ⟨k, hk⟩ := h3div
    have h3div' : 3 ∣ l := ⟨k, hk⟩
    have hexp : j = 6 * (-(k : ℤ)) := by
      dsimp [j]
      rw [hk]
      push_cast
      ring
    have hpoint (x : v.adicCompletion F) (hx : x ∈ localIntAux_localUnitShell v) :
        localIntAux_localChiPowerField D j x = 1 := by
      let xU : localIntAux_localUnitShell v := ⟨x, hx⟩
      let u := localIntAux_localUnitShell.unit xU
      have h6 := (localChi_basic (D := D) (v := v) hv).2.2.2.1 u
        (localIntAux_localUnitShell_isLocUnit xU)
      have hxne : x ≠ 0 := localIntAux_localUnitShell_ne_zero xU
      have huEq : localIntAux_localUnitShell.unit xU = Units.mk0 x hxne := by
        apply Units.ext
        rfl
      have hfield : localIntAux_localChiPowerField D j x = localChi D v u ^ j := by
        change (if hx' : x ≠ 0 then localChi D v (Units.mk0 x hx') ^ j else 0) =
          localChi D v (localIntAux_localUnitShell.unit xU) ^ j
        rw [dif_pos hxne]
        exact (congrArg (fun z : (v.adicCompletion F)ˣ => localChi D v z ^ j) huEq).symm
      have h6z : localChi D v u ^ (6 : ℤ) = 1 := by simpa using h6
      rw [hfield, hexp, zpow_mul, h6z]
      simp
    have hcongr :
        (∫ x in localIntAux_localUnitShell v, localIntAux_localChiPowerField D j x ∂μ.μ) =
          ∫ x in localIntAux_localUnitShell v, (1 : ℂ) ∂μ.μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (localIntAux_localUnitShell_compact v).measurableSet] with x hx
      exact hpoint x hx
    have hconst :
        (∫ x in localIntAux_localUnitShell v, (1 : ℂ) ∂μ.μ) =
          ((μ.μ.real (localIntAux_localUnitShell v) : ℝ) : ℂ) := by
      simp [MeasureTheory.measureReal_def]
    have hmain :
        (∫ x in localIntAux_localUnitShell v, localIntAux_localChiPowerField D j x ∂μ.μ) =
          ((1 - (qv v)⁻¹ : ℝ) : ℂ) := by
      calc
        _ = ∫ x in localIntAux_localUnitShell v, (1 : ℂ) ∂μ.μ := hcongr
        _ = ((μ.μ.real (localIntAux_localUnitShell v) : ℝ) : ℂ) := hconst
        _ = ((1 - (qv v)⁻¹ : ℝ) : ℂ) := by
          rw [localIntAux_localUnitShell_realMeasure μ]
    rw [show -2 * (l : ℤ) = j by rfl]
    rw [if_pos (show 3 ∣ l from ⟨k, hk⟩)]
    exact hmain
  · have h3not : ¬3 ∣ l := h3div
    obtain ⟨u, hu, huval, hprim⟩ := localIntAux_exists_localChi_primitive_unit (D := D) hv
    have hχ : localChi D v u ^ j ≠ 1 := by
      intro hχone
      have hχ6 : localChi D v u ^ (6 : ℕ) = 1 := by
        exact (localChi_basic (D := D) (v := v) hv).2.2.2.1 u hu
      have hχne : localChi D v u ≠ 0 := by
        intro hz
        rw [hz] at hχ6
        norm_num at hχ6
      let χU : ℂˣ := Units.mk0 (localChi D v u) hχne
      have hprimU : IsPrimitiveRoot χU 6 := by
        apply IsPrimitiveRoot.coe_units_iff.mp
        simpa [χU] using hprim
      have hχoneU : χU ^ j = 1 := by
        apply Units.ext
        simpa [χU] using hχone
      have horder : (orderOf χU : ℤ) ∣ j := by
        rw [orderOf_dvd_iff_zpow_eq_one]
        exact hχoneU
      have horderNat : (6 : ℕ) = orderOf χU := hprimU.eq_orderOf
      have horder' : (6 : ℤ) ∣ j := by
        calc
          (6 : ℤ) = (orderOf χU : ℤ) := by exact_mod_cast horderNat
          _ ∣ j := horder
      have hdiv' : (6 : ℤ) ∣ -2 * (l : ℤ) := by simpa [j] using horder'
      have hdivNat : 3 ∣ l := by omega
      exact h3not hdivNat
    have hzero := localIntAux_localUnitShell_charPower_integral_eq_zero D μ hv j u huval hχ
    simpa [j, h3not] using hzero


end LocalInt

end ArtinPrimitiveRoots.A1.Theta

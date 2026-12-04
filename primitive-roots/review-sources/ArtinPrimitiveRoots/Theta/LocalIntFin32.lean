import ArtinPrimitiveRoots.Theta.LocalIntFin31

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

theorem localIntAux_localShellScalar_integrableOn (D : FieldData F) (A : AddCharData F)
    (μ : LocHaar v) (hv : (6 : 𝓞 F) ∉ v.asIdeal) (e l : ℕ) :
    IntegrableOn (localIntAux_localShellScalar (v := v) D A e l) (localIntAux_localUnitShell v) μ.μ := by
  have hcont : ContinuousOn (localIntAux_localShellScalar (v := v) D A e l) (localIntAux_localUnitShell v) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : (localIntAux_localUnitShell v).domRestrict (localIntAux_localShellScalar (v := v) D A e l) =
        localIntAux_localShellScalarOnUnit (v := v) D A e l := by
      funext x
      simp [localIntAux_localShellScalar, localIntAux_localShellScalarOnUnit, localIntAux_localUnitShell.charPower,
        localIntAux_localChiPowerField, localIntAux_localUnitShell.unit, localIntAux_localUnitShell_ne_zero]
    rw [heq]
    exact (localIntAux_localShellScalarOnUnit_locallyConstant (v := v) D A hv e l).continuous
  exact hcont.integrableOn_compact (localIntAux_localUnitShell_compact v)

theorem localIntAux_localChiPowerField_eq_of_ball_diff (D : FieldData F)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal) (j : ℤ) (x y : v.adicCompletion F)
    (hx : x ∈ localIntAux_localUnitShell v) (hy : y ∈ localIntAux_localUnitShell v)
    (hxy : y - x ∈ ball v 1) :
    localIntAux_localChiPowerField D j y = localIntAux_localChiPowerField D j x := by
  let xU : localIntAux_localUnitShell v := ⟨x, hx⟩
  let yU : localIntAux_localUnitShell v := ⟨y, hy⟩
  have hfy : localIntAux_localChiPowerField D j y = localIntAux_localUnitShell.charPower (D := D) j yU := by
    change (if hy' : y ≠ 0 then localChi D v (Units.mk0 y hy') ^ j else 0) = _
    rw [dif_pos (localIntAux_localUnitShell_ne_zero yU)]
    rfl
  have hfx : localIntAux_localChiPowerField D j x = localIntAux_localUnitShell.charPower (D := D) j xU := by
    change (if hx' : x ≠ 0 then localChi D v (Units.mk0 x hx') ^ j else 0) = _
    rw [dif_pos (localIntAux_localUnitShell_ne_zero xU)]
    rfl
  rw [hfy, hfx]
  exact localIntAux_localUnitShell_charPower_congr D hv j xU yU hxy

theorem localIntAux_localUnitShell_add_ball (δ : v.adicCompletion F) (hδ : δ ∈ ball v 1)
    (x : v.adicCompletion F) : x + δ ∈ localIntAux_localUnitShell v ↔ x ∈ localIntAux_localUnitShell v := by
  have hδval : Valued.v δ < 1 := by
    have hδ' : Valued.v δ ≤ WithZero.exp (-1 : ℤ) := hδ
    have hlt : WithZero.exp (-1 : ℤ) < (1 : WithZero (Multiplicative ℤ)) := by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      norm_num
    exact lt_of_le_of_lt hδ' hlt
  constructor
  · intro hxplus
    change Valued.v (x + δ) = 1 at hxplus
    have hsmall : Valued.v (x - (x + δ)) < Valued.v (x + δ) := by
      have hneg : x - (x + δ) = -δ := by ring
      rw [hneg, (Valued.v : Valuation (v.adicCompletion F)
        (WithZero (Multiplicative ℤ))).map_neg, hxplus]
      exact hδval
    have hval := (Valued.v : Valuation (v.adicCompletion F)
      (WithZero (Multiplicative ℤ))).map_eq_of_sub_lt hsmall
    rw [hxplus] at hval
    exact hval
  · intro hx
    change Valued.v x = 1 at hx
    have hlt : Valued.v δ < Valued.v x := by rw [hx]; exact hδval
    have hval : Valued.v (δ + x) = Valued.v x := by
      exact (Valued.v : Valuation (v.adicCompletion F)
        (WithZero (Multiplicative ℤ))).map_add_eq_of_lt_right hlt
    change Valued.v (x + δ) = 1
    simpa [add_comm] using hval.trans hx

theorem localIntAux_localShellScalar_add_ball (D : FieldData F) (A : AddCharData F)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal) (e l : ℕ) (δ : v.adicCompletion F)
    (hδ : δ ∈ ball v 1) (x : v.adicCompletion F) :
    localIntAux_localShellScalar D A e l (x + δ) =
      A.ψ v (-(((localIntAux_localShellScale (v := v) e l : (v.adicCompletion F)ˣ) :
        v.adicCompletion F) * δ)) * localIntAux_localShellScalar D A e l x := by
  by_cases hx : x ∈ localIntAux_localUnitShell v
  · have hxplus : x + δ ∈ localIntAux_localUnitShell v := (localIntAux_localUnitShell_add_ball δ hδ x).2 hx
    have hχ := localIntAux_localChiPowerField_eq_of_ball_diff D hv (-2 * (l : ℤ)) x
      (x + δ) hx hxplus (by simpa using hδ)
    have hphase : A.ψ v (-((localIntAux_localShellScale (v := v) e l :
        v.adicCompletion F) * (x + δ))) =
        A.ψ v (-((localIntAux_localShellScale (v := v) e l : v.adicCompletion F) * x)) *
          A.ψ v (-((localIntAux_localShellScale (v := v) e l : v.adicCompletion F) * δ)) := by
      have harg : -((localIntAux_localShellScale (v := v) e l : v.adicCompletion F) * (x + δ)) =
          -((localIntAux_localShellScale (v := v) e l : v.adicCompletion F) * x) +
            -((localIntAux_localShellScale (v := v) e l : v.adicCompletion F) * δ) := by ring
      rw [harg, (A.ψ v).map_add_eq_mul]
    simp only [localIntAux_localShellScalar, dif_pos hxplus, dif_pos hx]
    rw [hχ, hphase]
    ring
  · have hxplus : x + δ ∉ localIntAux_localUnitShell v := by
      intro hxplus
      exact hx ((localIntAux_localUnitShell_add_ball δ hδ x).1 hxplus)
    simp [localIntAux_localShellScalar, hx, hxplus]

theorem localIntAux_completionResidueCenter_zero_mem_ball :
    (localIntAux_completionResidueCenter (v := v) (0 : 𝓞 F ⧸ v.asIdeal) : v.adicCompletion F) ∈ ball v 1 := by
  let M := IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)
  let e := v.residueFieldEquivAdicCompletionIntegers (K := F)
  have hclass := localIntAux_completionResidueClass_center (v := v) (0 : 𝓞 F ⧸ v.asIdeal)
  have hmk : Ideal.Quotient.mk M (localIntAux_completionResidueCenter (v := v) (0 : 𝓞 F ⧸ v.asIdeal)) = 0 := by
    apply e.symm.injective
    rw [map_zero e.symm]
    exact hclass
  have hmem : localIntAux_completionResidueCenter (v := v) (0 : 𝓞 F ⧸ v.asIdeal) ∈ M :=
    Ideal.Quotient.eq_zero_iff_mem.mp hmk
  have hlt := (localIntAux_localCompletionMaximalIdeal_iff (v := v)
    (localIntAux_completionResidueCenter (v := v) (0 : 𝓞 F ⧸ v.asIdeal))).mp hmem
  exact (localIntAux_valued_lt_one_iff_ball_one (v := v) _).mp hlt

theorem localIntAux_completionResidueFiber_zero_eq_ball :
    localIntAux_completionResidueFiber (v := v) (0 : 𝓞 F ⧸ v.asIdeal) = ball v 1 := by
  rw [localIntAux_completionResidueFiber_eq]
  ext x
  constructor
  · rintro ⟨_, hx⟩
    have hc := localIntAux_completionResidueCenter_zero_mem_ball (v := v)
    change Valued.v (x - (localIntAux_completionResidueCenter (v := v) (0 : 𝓞 F ⧸ v.asIdeal) :
      v.adicCompletion F)) ≤ WithZero.exp (-1 : ℤ) at hx
    change Valued.v (localIntAux_completionResidueCenter (v := v) (0 : 𝓞 F ⧸ v.asIdeal) :
      v.adicCompletion F) ≤ WithZero.exp (-1 : ℤ) at hc
    change Valued.v x ≤ WithZero.exp (-1 : ℤ)
    have hsum := (Valued.v : Valuation (v.adicCompletion F)
      (WithZero (Multiplicative ℤ))).map_add_le hx hc
    have harg : (x - (localIntAux_completionResidueCenter (v := v) (0 : 𝓞 F ⧸ v.asIdeal) :
        v.adicCompletion F)) + localIntAux_completionResidueCenter (v := v) (0 : 𝓞 F ⧸ v.asIdeal) = x :=
      sub_add_cancel x _
    rw [harg] at hsum
    exact hsum
  · intro hx
    refine ⟨localIntAux_localPrimeBall_subset_integer (v := v) hx, ?_⟩
    have hc := localIntAux_completionResidueCenter_zero_mem_ball (v := v)
    change Valued.v x ≤ WithZero.exp (-1 : ℤ) at hx
    change Valued.v (localIntAux_completionResidueCenter (v := v) (0 : 𝓞 F ⧸ v.asIdeal) :
      v.adicCompletion F) ≤ WithZero.exp (-1 : ℤ) at hc
    change Valued.v (x - (localIntAux_completionResidueCenter (v := v) (0 : 𝓞 F ⧸ v.asIdeal) :
      v.adicCompletion F)) ≤ WithZero.exp (-1 : ℤ)
    have hneg : Valued.v (-(localIntAux_completionResidueCenter (v := v)
        (0 : 𝓞 F ⧸ v.asIdeal) : v.adicCompletion F)) ≤ WithZero.exp (-1 : ℤ) := by
      simpa using hc
    rw [sub_eq_add_neg]
    exact (Valued.v : Valuation (v.adicCompletion F)
      (WithZero (Multiplicative ℤ))).map_add_le hx hneg

theorem localIntAux_localTerminalScalar_const_on_fiber (D : FieldData F) (A : AddCharData F)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal) (l : ℕ) (r : 𝓞 F ⧸ v.asIdeal) (hr : r ≠ 0)
    (x : v.adicCompletion F) (hx : x ∈ localIntAux_completionResidueFiber (v := v) r) :
    localIntAux_localTerminalScalar D A l x =
      localIntAux_localTerminalScalar D A l (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F) := by
  have hx' := hx
  rw [localIntAux_completionResidueFiber_eq (v := v) r] at hx'
  rcases hx' with ⟨hxO, hxdiff⟩
  have hxunit : x ∈ localIntAux_localUnitShell v := by
    change Valued.v x = 1
    exact localIntAux_completionResidueFiber_val_one (v := v) r hr x hx
  have hcunit : (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F) ∈
      localIntAux_localUnitShell v := localIntAux_completionResidueCenter_val_one (v := v) r hr
  let xU : localIntAux_localUnitShell v := ⟨x, hxunit⟩
  let cU : localIntAux_localUnitShell v := ⟨(localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F), hcunit⟩
  let j : ℤ := -2 * (l : ℤ)
  have hχ : localIntAux_localUnitShell.charPower (D := D) j xU =
      localIntAux_localUnitShell.charPower (D := D) j cU := by
    exact localIntAux_localUnitShell_charPower_congr D hv j cU xU hxdiff
  have hfx : localIntAux_localChiPowerField D j x = localIntAux_localUnitShell.charPower (D := D) j xU := by
    change (if hx' : x ≠ 0 then localChi D v (Units.mk0 x hx') ^ j else 0) = _
    rw [dif_pos (localIntAux_localUnitShell_ne_zero xU)]
    rfl
  have hfc : localIntAux_localChiPowerField D j (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F) =
      localIntAux_localUnitShell.charPower (D := D) j cU := by
    change (if hc' : (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F) ≠ 0 then
      localChi D v (Units.mk0 _ hc') ^ j else 0) = _
    rw [dif_pos (localIntAux_localUnitShell_ne_zero cU)]
    rfl
  let πi : v.adicCompletion F := (((unifLoc v)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)
  have hψ : A.ψ v (-(πi * x)) = A.ψ v
      (-(πi * (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F))) := by
    simpa [πi] using localIntAux_localPsi_mul_inv_uniformizer_eq_of_diff_ball (v := v) A x
      (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F) hxdiff
  simp only [localIntAux_localTerminalScalar, dif_pos hxunit, dif_pos hcunit]
  change localIntAux_localChiPowerField D j x *
      A.ψ v (-(πi * x)) =
    localIntAux_localChiPowerField D j (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F) *
      A.ψ v (-(πi * (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F)))
  rw [hfx, hfc, hχ, hψ]


end LocalInt

end ArtinPrimitiveRoots.A1.Theta

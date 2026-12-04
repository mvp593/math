import ArtinPrimitiveRoots.Theta.LocalIntFin32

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

theorem localIntAux_localTerminalScalar_zero_fiber (D : FieldData F) (A : AddCharData F)
    (l : ℕ) (x : v.adicCompletion F)
    (hx : x ∈ localIntAux_completionResidueFiber (v := v) (0 : 𝓞 F ⧸ v.asIdeal)) :
    localIntAux_localTerminalScalar D A l x = 0 := by
  have hxball : x ∈ ball v 1 := by
    rw [← localIntAux_completionResidueFiber_zero_eq_ball (v := v)]
    exact hx
  have hnot : x ∉ localIntAux_localUnitShell v := by
    intro hu
    rw [localIntAux_localUnitShell_eq_diff] at hu
    exact hu.2 hxball
  simp [localIntAux_localTerminalScalar, hnot]

theorem localIntAux_localTerminalScalar_integral_fiber_sum (D : FieldData F) (A : AddCharData F)
    (μ : LocHaar v) (hv : (6 : 𝓞 F) ∉ v.asIdeal) (l : ℕ)
    [Fintype (𝓞 F ⧸ v.asIdeal)] :
    ∫ x in localIntAux_localUnitShell v, localIntAux_localTerminalScalar D A l x ∂μ.μ =
      ∑ r : 𝓞 F ⧸ v.asIdeal,
        ((μ.μ.real (localIntAux_completionResidueFiber (v := v) r) : ℝ) : ℂ) *
          localIntAux_localTerminalScalar D A l
            (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F) := by
  classical
  let R := 𝓞 F ⧸ v.asIdeal
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field R := Ideal.Quotient.field v.asIdeal
  letI : Finite R := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let S : R → Set (v.adicCompletion F) := fun r =>
    localIntAux_completionResidueFiber (v := v) r ∩ localIntAux_localUnitShell v
  have hS_meas (r : R) : MeasurableSet (S r) :=
    (localIntAux_completionResidueFiber_measurable (v := v) r).inter
      (localIntAux_localUnitShell_compact (v := v)).measurableSet
  have hS_disj : Pairwise fun r r' => Disjoint (S r) (S r') := by
    intro r r' hrr'
    exact (localIntAux_completionResidueFiber_pairwise (v := v) hrr').mono
      (fun x hx => hx.1) (fun x hx => hx.1)
  have hS_union : (⋃ r : R, S r) = localIntAux_localUnitShell v := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨r, hr⟩
      exact hr.2
    · intro hx
      have hxO : x ∈ v.adicCompletionIntegers F := by
        rw [localIntAux_localUnitShell_eq_diff] at hx
        exact hx.1
      have hxUnion : x ∈ ⋃ r : R, localIntAux_completionResidueFiber (v := v) r := by
        rw [localIntAux_completionResidueFiber_iUnion]
        exact hxO
      rcases Set.mem_iUnion.mp hxUnion with ⟨r, hr⟩
      exact Set.mem_iUnion.mpr ⟨r, ⟨hr, hx⟩⟩
  have hfinite (r : R) : μ.μ (localIntAux_completionResidueFiber (v := v) r) ≠ ⊤ := by
    have hle : μ.μ (localIntAux_completionResidueFiber (v := v) r) ≤ 1 := by
      calc
        μ.μ (localIntAux_completionResidueFiber (v := v) r) ≤
            μ.μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) :=
          measure_mono (fun _ hx => hx.1)
        _ = 1 := μ.norm_O
    exact ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)
  have hS_integrable (r : R) :
      IntegrableOn (localIntAux_localTerminalScalar D A l) (S r) μ.μ := by
    by_cases hr : r = 0
    · rw [hr]
      have hsempty : S 0 = ∅ := by
        ext x
        constructor
        · rintro ⟨hx, hu⟩
          have hb : x ∈ ball v 1 := by
            rw [← localIntAux_completionResidueFiber_zero_eq_ball (v := v)]
            exact hx
          rw [localIntAux_localUnitShell_eq_diff] at hu
          exact (hu.2 hb).elim
        · simp [S]
      rw [hsempty]
      exact integrableOn_empty
    · have hconst : Set.EqOn (localIntAux_localTerminalScalar D A l)
          (fun _ => localIntAux_localTerminalScalar D A l
            (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F))
          (localIntAux_completionResidueFiber (v := v) r) := by
        intro x hx
        exact localIntAux_localTerminalScalar_const_on_fiber D A hv l r hr x hx
      have hconstInt : IntegrableOn (fun _ : v.adicCompletion F =>
          localIntAux_localTerminalScalar D A l (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F))
          (localIntAux_completionResidueFiber (v := v) r) μ.μ := integrableOn_const (hfinite r)
      have hfiber : IntegrableOn (localIntAux_localTerminalScalar D A l)
          (localIntAux_completionResidueFiber (v := v) r) μ.μ :=
        (integrableOn_congr_fun hconst (localIntAux_completionResidueFiber_measurable (v := v) r)).2 hconstInt
      exact hfiber.mono_set (fun _ hx => hx.1)
  have hterm (r : R) :
      ∫ x in S r, localIntAux_localTerminalScalar D A l x ∂μ.μ =
        ((μ.μ.real (localIntAux_completionResidueFiber (v := v) r) : ℝ) : ℂ) *
          localIntAux_localTerminalScalar D A l
            (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F) := by
    by_cases hr : r = 0
    · subst r
      have hsempty : S 0 = ∅ := by
        ext x
        constructor
        · rintro ⟨hx, hu⟩
          have hb : x ∈ ball v 1 := by
            rw [← localIntAux_completionResidueFiber_zero_eq_ball (v := v)]
            exact hx
          rw [localIntAux_localUnitShell_eq_diff] at hu
          exact (hu.2 hb).elim
        · simp [S]
      have hcball := localIntAux_completionResidueCenter_zero_mem_ball (v := v)
      have hcnot : (localIntAux_completionResidueCenter (v := v) (0 : R) : v.adicCompletion F) ∉
          localIntAux_localUnitShell v := by
        intro hc
        change Valued.v (localIntAux_completionResidueCenter (v := v) (0 : R) : v.adicCompletion F) = 1 at hc
        change Valued.v (localIntAux_completionResidueCenter (v := v) (0 : R) : v.adicCompletion F) ≤
          WithZero.exp (-1 : ℤ) at hcball
        have hlt : WithZero.exp (-1 : ℤ) < (1 : WithZero (Multiplicative ℤ)) := by
          rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
          norm_num
        have hc' : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-1 : ℤ) := by
          simpa [hc] using hcball
        exact (not_le_of_gt hlt) hc'
      rw [hsempty]
      simp [localIntAux_localTerminalScalar, hcnot]
    · have hS_eq : S r = localIntAux_completionResidueFiber (v := v) r := by
        ext x
        constructor
        · exact fun hx => hx.1
        · intro hx
          refine ⟨hx, ?_⟩
          change Valued.v x = 1
          exact localIntAux_completionResidueFiber_val_one (v := v) r hr x hx
      rw [hS_eq]
      have hconst : Set.EqOn (localIntAux_localTerminalScalar D A l)
          (fun _ => localIntAux_localTerminalScalar D A l
            (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F))
          (localIntAux_completionResidueFiber (v := v) r) := by
        intro x hx
        exact localIntAux_localTerminalScalar_const_on_fiber D A hv l r hr x hx
      calc
        _ = ∫ x in localIntAux_completionResidueFiber (v := v) r,
              (fun _ => localIntAux_localTerminalScalar D A l
                (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F)) x ∂μ.μ := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem
            (localIntAux_completionResidueFiber_measurable (v := v) r)] with x hx
          exact hconst hx
        _ = ((μ.μ.real (localIntAux_completionResidueFiber (v := v) r) : ℝ) : ℂ) *
              localIntAux_localTerminalScalar D A l
                (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F) := by
          simp [MeasureTheory.measureReal_def]
  calc
    _ = ∫ x in ⋃ r : R, S r, localIntAux_localTerminalScalar D A l x ∂μ.μ := by rw [hS_union]
    _ = ∑ r : R, ∫ x in S r, localIntAux_localTerminalScalar D A l x ∂μ.μ :=
      integral_iUnion_fintype hS_meas hS_disj hS_integrable
    _ = _ := by
      simp_rw [hterm]
      apply Finset.sum_congr rfl
      intro r hr
      rfl


end LocalInt

end ArtinPrimitiveRoots.A1.Theta

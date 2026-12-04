import ArtinPrimitiveRoots.A2.Poisson.MissingPart040

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory
open Filter
open scoped Topology
open scoped Classical
open scoped Topology
noncomputable section
open Lean Elab Tactic
namespace ArtinPrimitiveRoots.A2

-- Reuse the imported closed proofs that the original definition order shared.
run_cmd Lean.Elab.Command.liftCoreM (ArtinPrimitiveRoots.Proofs.a2_euler_sol.seedImportedClosedProofs #[`ArtinPrimitiveRoots.A2.WeightSpec._proof_1, `ArtinPrimitiveRoots.A2.probeIntegrand._proof_1, `ArtinPrimitiveRoots.A2.calFTerm._proof_1, `ArtinPrimitiveRoots.A2.EulerHypotheses._proof_1])
open ArtinPrimitiveRoots A1 A2 ArtinPrimitiveRoots.Proofs.a2_euler_sol
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section PoissonSupplementary
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)
  (W : PoissonWeights (S := S)) (η : HeckeChar F) (U : FrequencyData S D η)
variable (HC : EulerCorrection R η U)
variable (HA : HeckeAnalysis F)
/-- po:mellin-triple, 05:353–389. `Summable` prevents interpreting a divergent total tsum as 0. -/
theorem po_mellin_triple : WeightSpec R sd W → ∀ X Y Z, 0 < X → 0 < Y → 0 < Z →
  (∀ ξ w z : ℂ, ξ.re = 4 → w.re = 4 → z.re = 2 →
    (∀ u, Summable (fun p => ‖calFTerm R η U u ξ w z p‖)) ∧
      Summable (fun u => ‖(U.q u : ℂ) ^ (-z) * calF R η U u ξ w z‖)) ∧
  Integrable (fun t : ℝ × ℝ × ℝ =>
    mellinWeight R sd W X Y Z (4 + t.1 * Complex.I) (4 + t.2.1 * Complex.I) (2 + t.2.2 * Complex.I) *
      ∑' u, (U.q u : ℂ) ^ (-(2 + t.2.2 * Complex.I)) * calF R η U u
        (4 + t.1 * Complex.I) (4 + t.2.1 * Complex.I) (2 + t.2.2 * Complex.I)) ∧
  probe R W X Y Z = tripleVertical 4 4 2 (fun ξ w z =>
    mellinWeight R sd W X Y Z ξ w z * ∑' u, (U.q u : ℂ) ^ (-z) * calF R η U u ξ w z) := by
  intro hSpec X Y Z hX hY hZ
  have hdecay : WeightDecay R sd W := (po_weights_exist R sd).2 W
  refine ⟨?_, ?_, ?_⟩
  · intro ξ w z hξ hw hz
    constructor
    · intro u
      exact poissonAux_po_calFTerm_abs_summable R η U u ξ w z hξ hw hz
    · exact (poissonAux_po_calF_frequency_summable R η U ξ w z hξ hw hz).1
  · exact poissonAux_po_mellin_triple_integrable R sd W η U hdecay X Y Z hX hY hZ
  · let W' := poissonAux_po_probeWeights W
    have hdecay' : ArtinPrimitiveRoots.Proofs.a2_probe_sol.LeadWeightDecay R sd W' := hdecay
    have hOrbit := po_poisson_orbits R sd W η U hSpec
    have hExpansion : ArtinPrimitiveRoots.Proofs.a2_probe_sol.LeadExpansionContract R sd W' η U :=
      hOrbit.2.2.2
    have hV0 : ∀ T : ℝ, 0 < T →
        ArtinPrimitiveRoots.Proofs.a2_probe_sol.leadV0 R sd W' T =
          ArtinPrimitiveRoots.Proofs.a2_probe_sol.leadVertical 2 (fun z =>
            ArtinPrimitiveRoots.Proofs.a2_probe_sol.leadM R sd W' z * (T : ℂ) ^ (-z)) :=
      fun T hT => hOrbit.2.2.1 2 T (by norm_num) hT
    have hInversions : ArtinPrimitiveRoots.Proofs.a2_probe_sol.LeadInversionsContract R sd W' :=
      ArtinPrimitiveRoots.Proofs.a2_probe_sol.mellin_inversions_of_v0 R sd W' hV0 hdecay'
    have hCoeff : ArtinPrimitiveRoots.Proofs.a2_probe_sol.LeadCoeffBoundContract R η U :=
      fun ξ w z hξ hw hz u p => poissonAux_po_calFTerm_norm_bound R η U u ξ w z hξ hw hz p
    exact ArtinPrimitiveRoots.Proofs.a2_probe_sol.mellin_identity
      R sd W' η U hExpansion hInversions hdecay' hCoeff X Y Z hX hY hZ

/-- po:H-local-bounds: C,Q0 chosen before the field, set S, phases, or frequency.
This is the absolute-cutoff obligation used when choosing S in A1. -/
theorem po_H_local_bounds_absolute :
  ∃ C Q0 : ℝ, 0 < C ∧ 1 < Q0 ∧
  ∀ (F' : Type) [Field F'] [NumberField F'] (CE' : ℕ) (cond' : Ideal (𝓞 F'))
    (D' : FieldData F') (S' : SData F' CE' cond') (H' : HilbertData F') (Bd' : BData S' H')
    (A' : AddCharData F') (ϑ' : HeckeChar F') (bc' : BalancedChoices D' S' H' Bd')
    (μ' : ∀ v : FinPlace F', Theta.LocHaar v) (v0' : InfinitePlace F')
    (R' : ReflectionSetup D' S' H' Bd' A' ϑ' bc' μ' v0') (η' : HeckeChar F')
    (U' : FrequencyData S' D' η'),
      EulerHypotheses R' η' → HasPoHLocalBounds R' η' U' C Q0 := by
  refine ⟨128, (2 : ℝ) ^ (2000 : ℕ), by norm_num, by exact one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by decide : (2000 : ℕ) ≠ 0), ?_⟩
  intro F' instF instNF CE' cond' D' S' H' Bd' A' ϑ' bc' μ' v0' R' η' U' hE
  exact poissonAux_euler_absolute_local_bounds R' η' U' hE
/-- po:H-local-bounds, 05:660-729. The numerical Q1 cutoff is fixed independently of arithmetic data. -/
theorem po_H_cutoff_from_constants (C Q0 : ℝ) : ∃ Q1 : ℕ,
  Q0 < (Q1 : ℝ) ∧ ∀ Q : ℝ, (Q1 : ℝ) < Q → C * Q ^ (-(1 + 1 / 4000 : ℝ)) < 1 / 2 := by
  let M : ℝ := max Q0 (max 1 (2 * C))
  obtain ⟨Q1, hQ1⟩ := exists_nat_gt M
  refine ⟨Q1, ?_, ?_⟩
  · exact lt_of_le_of_lt (le_max_left _ _) hQ1
  · intro Q hQ
    have hMQ : M < Q := lt_trans hQ1 hQ
    have hQone : 1 < Q := lt_of_le_of_lt
      (le_trans (le_max_left 1 (2 * C)) (le_max_right Q0 (max 1 (2 * C)))) hMQ
    have hQpos : 0 < Q := by linarith
    by_cases hC : C ≤ 0
    · have hp : 0 < Q ^ (-(1 + 1 / 4000 : ℝ)) := Real.rpow_pos_of_pos hQpos _
      have hle : C * Q ^ (-(1 + 1 / 4000 : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC hp.le
      linarith
    · have hCpos : 0 < C := lt_of_not_ge hC
      have hQ2C : 2 * C < Q := lt_of_le_of_lt
        (le_trans (le_max_right 1 (2 * C)) (le_max_right Q0 (max 1 (2 * C)))) hMQ
      have hpow : Q ^ (-(1 + 1 / 4000 : ℝ)) ≤ Q ^ (-1 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hQone.le
        norm_num
      rw [Real.rpow_neg_one] at hpow
      have hdiv : C / Q < 1 / 2 := (div_lt_iff₀ hQpos).2 (by nlinarith)
      calc
        C * Q ^ (-(1 + 1 / 4000 : ℝ)) ≤ C * Q⁻¹ :=
          mul_le_mul_of_nonneg_left hpow hCpos.le
        _ < 1 / 2 := by simpa [div_eq_mul_inv] using hdiv
/-- Named refutation gate: saturated subtraction changes the J=t-1 boundary in a naive translation. -/
theorem localC_natural_subtraction_gate : (0 - 1 + 1 : ℕ) = 1 ∧ (0 + 1 - 1 : ℕ) = 0 := by decide

/-- Named refutation gate: ordinary zeroth powers cannot implement the masked nonunit value. -/
theorem zeroth_power_mask_gate : (0 : ℂ) ^ (0 : ℕ) ≠ 0 := by norm_num


end PoissonSupplementary

end ArtinPrimitiveRoots.A2

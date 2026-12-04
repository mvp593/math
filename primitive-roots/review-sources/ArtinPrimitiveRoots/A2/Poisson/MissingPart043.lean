import ArtinPrimitiveRoots.A2.Poisson.MissingEulerCorrection
import ArtinPrimitiveRoots.A2.Poisson.MissingPart042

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

section CanonicalEulerObject
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
  (η : HeckeChar F) (U : FrequencyData S D η)

/-- po:H-local-bounds: installing the numerical cutoff in the frozen CE parameter implies
small principal factors on the entire enlarged neighborhoods. -/
theorem po_H_principal_cutoff (C Q0 : ℝ) (Q1 : ℕ) :
  EulerHypotheses R η → HasPoHLocalBounds R η U C Q0 → Q0 < (Q1 : ℝ) → Q1 ≤ CE →
  (∀ Q : ℝ, (Q1 : ℝ) < Q → C * Q ^ (-(1 + 1 / 4000 : ℝ)) < 1 / 2) →
  ∀ v hv p, eulerNeighborhood p →
    ‖normalizedLocal R η U U.one v hv (p 0) (p 1) (p 2) - 1‖ < 1 / 2 := by
  intro hEuler hBounds hQ0 hQ1 hCut v hv p hp
  have hreprCount : 0 ≤ FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (U.repr U.one : F)) :=
    (U.sixth_power_free U.one v hv).1
  have hfreq := poissonAux_euler_frequency_valuation_one_eq_zero (D := D) (S := S)
    (η := η) (U := U) v hv hreprCount
  have hnorm : (Q1 : ℝ) < qI v.asIdeal := by
    have hnot : ¬ Ideal.absNorm v.asIdeal ≤ CE := by
      intro hle
      exact hv (S.euler_mem v hle)
    have hCE : CE < Ideal.absNorm v.asIdeal := Nat.lt_of_not_ge hnot
    have hqCE : (CE : ℝ) < qI v.asIdeal := by
      change (CE : ℝ) < (Ideal.absNorm v.asIdeal : ℝ)
      exact_mod_cast hCE
    have hQ1CE : (Q1 : ℝ) ≤ (CE : ℝ) := by exact_mod_cast hQ1
    exact lt_of_le_of_lt hQ1CE hqCE
  have hnorm0 : Q0 < qI v.asIdeal := lt_trans hQ0 hnorm
  rcases hBounds with ⟨hC, hQ0pos, hLocal⟩
  have hlocal := (hLocal U.one v hv p hnorm0 hp).2
  have hcut := hCut (qI v.asIdeal) hnorm
  have hexp : (-1 - 1 / 4000 : ℝ) = -(1 + 1 / 4000 : ℝ) := by ring
  have hlocal' : ‖normalizedLocal R η U U.one v hv (p 0) (p 1) (p 2) - 1‖ ≤
      C * qI v.asIdeal ^ (-(1 + 1 / 4000 : ℝ)) := by
    rw [if_pos hfreq] at hlocal
    rw [hexp] at hlocal
    exact hlocal
  exact lt_of_le_of_lt hlocal' hcut

end CanonicalEulerObject

end ArtinPrimitiveRoots.A2

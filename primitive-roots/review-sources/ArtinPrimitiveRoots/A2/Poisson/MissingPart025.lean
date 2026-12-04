import ArtinPrimitiveRoots.A2.Poisson.MissingLocalCZero
import ArtinPrimitiveRoots.A2.Poisson.MissingLocalCPositiveZero
import ArtinPrimitiveRoots.A2.Poisson.MissingLocalCPositiveOne
import ArtinPrimitiveRoots.A2.Poisson.MissingLocalCPositiveHigh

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
theorem po_C_local_values : ∀ v (hv : v ∉ S.Sf) J,
  localC R v hv 0 0 J = 1 ∧
  (∀ k : ℕ, 0 < k → localC R v hv 0 k J = if J = 0 then 1 else 0) ∧
  (∀ t : ℕ, 0 < t →
    localC R v hv t 0 J = (if t - 1 ≤ J then
      (qI v.asIdeal : ℂ) ^ (t - 1) * localT R v t ((primeGen R v : F) ^ (J + 1 - t)) else 0) ∧
    localC R v hv t 1 J = (if t ≤ J then localT R v 1 1 * (qI v.asIdeal : ℂ) ^ (t - 1) *
      localT R v ((t : ℤ) - 1) ((primeGen R v : F) ^ (J - t)) else 0) ∧
    (∀ k : ℕ, 2 ≤ k → localC R v hv t k J = 0) ∧
    ‖localC R v hv t 0 J‖ ≤ qI v.asIdeal ^ (t : ℝ) ∧
    ‖localC R v hv t 1 J‖ ≤ qI v.asIdeal ^ ((t : ℝ) + 1 / 2)) := by
  intro v hv J
  obtain ⟨h00, h0k⟩ := poissonLocalCZero R v hv J
  refine ⟨h00, h0k, ?_⟩
  intro t ht
  have h0 := poissonLocalCPositiveZero R v hv J t ht
  have hC1 := poissonLocalCPositiveOne R v hv J t ht
  refine ⟨h0, hC1, poissonLocalCPositiveHigh R v hv J t ht, ?_, ?_⟩
  · by_cases hcut : t - 1 ≤ J
    · let m : ℕ := J + 1 - t
      obtain ⟨_, _, pRm, hpm, _⟩ :=
        poissonAux_euler_prime_power_quotient_generator R v hv m
      have hT := poissonAux_euler_localT_norm_le R v hv (t : ℤ) pRm
      have hT' : ‖localT R v t ((primeGen R v : F) ^ m)‖ ≤
          qI v.asIdeal := by
        simpa [hpm] using hT
      have hqnonneg : 0 ≤ qI v.asIdeal := by simp [qI]
      have hpowNorm :
          ‖(qI v.asIdeal : ℂ) ^ (t - 1)‖ = qI v.asIdeal ^ (t - 1) := by
        rw [norm_pow]
        simp [qI, Real.norm_eq_abs, abs_of_nonneg hqnonneg]
      rw [h0, if_pos hcut]
      calc
        ‖(qI v.asIdeal : ℂ) ^ (t - 1) *
            localT R v t ((primeGen R v : F) ^ (J + 1 - t))‖ =
            qI v.asIdeal ^ (t - 1) *
              ‖localT R v t ((primeGen R v : F) ^ (J + 1 - t))‖ := by
          rw [norm_mul, hpowNorm]
        _ ≤ qI v.asIdeal ^ (t - 1) * qI v.asIdeal :=
          mul_le_mul_of_nonneg_left hT'
            (pow_nonneg hqnonneg (t - 1))
        _ = qI v.asIdeal ^ t := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ = qI v.asIdeal ^ (t : ℝ) := by
          rw [Real.rpow_natCast]
    · rw [h0, if_neg hcut]
      simpa only [norm_zero] using
        (Real.rpow_nonneg (show 0 ≤ qI v.asIdeal by simp [qI]) (t : ℝ))
  · by_cases hcut : t ≤ J
    · rw [hC1, if_pos hcut]
      let m : ℕ := J - t
      obtain ⟨_, _, pRm, hpm, _⟩ :=
        poissonAux_euler_prime_power_quotient_generator R v hv m
      have hT2 :
          ‖localT R v ((t : ℤ) - 1)
            ((primeGen R v : F) ^ (J - t))‖ ≤ qI v.asIdeal := by
        have h := poissonAux_euler_localT_norm_le R v hv ((t : ℤ) - 1) pRm
        simpa [m, hpm] using h
      have hT1 : ‖localT R v 1 1‖ = qI v.asIdeal ^ (1 / 2 : ℝ) := by
        exact (po_C_local_T_values R v hv (1 : ℤ) (1 : S.R)).2.1
          (by norm_num)
      have hqnonneg : 0 ≤ qI v.asIdeal := by simp [qI]
      have hqpos : 0 < qI v.asIdeal := by
        have hqone : 1 < qI v.asIdeal := by
          have hn : 1 < Ideal.absNorm v.asIdeal :=
            HeightOneSpectrum.one_lt_absNorm v
          have hr : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
            exact_mod_cast hn
          simpa [qI] using hr
        linarith
      have hpowNorm :
          ‖(qI v.asIdeal : ℂ) ^ (t - 1)‖ = qI v.asIdeal ^ (t - 1) := by
        rw [norm_pow]
        simp [qI, Real.norm_eq_abs, abs_of_nonneg hqnonneg]
      have hpowComb :
          qI v.asIdeal ^ (1 / 2 : ℝ) *
            qI v.asIdeal ^ (t - 1) * qI v.asIdeal =
              qI v.asIdeal ^ ((t : ℝ) + 1 / 2) := by
        calc
          _ = qI v.asIdeal ^ (1 / 2 : ℝ) *
              qI v.asIdeal ^ ((t - 1 : ℕ) : ℝ) *
              qI v.asIdeal ^ (1 : ℝ) := by simp [Real.rpow_natCast]
          _ = qI v.asIdeal ^ ((1 / 2 : ℝ) +
              ((t - 1 : ℕ) : ℝ) + 1) := by
            rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
          _ = _ := by
            congr 1
            have ht : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
              norm_cast
              omega
            calc
              _ = ((t - 1 : ℕ) : ℝ) + 1 + (1 / 2 : ℝ) := by ring
              _ = (t : ℝ) + 1 / 2 := by rw [ht]
      calc
        _ = ‖localT R v 1 1‖ * qI v.asIdeal ^ (t - 1) *
            ‖localT R v ((t : ℤ) - 1)
              ((primeGen R v : F) ^ (J - t))‖ := by
          simp only [norm_mul, hpowNorm]
        _ ≤ qI v.asIdeal ^ (1 / 2 : ℝ) *
            qI v.asIdeal ^ (t - 1) * qI v.asIdeal := by
          rw [hT1]
          exact mul_le_mul_of_nonneg_left hT2
            (mul_nonneg (Real.rpow_nonneg hqnonneg _)
              (pow_nonneg hqnonneg _))
        _ = qI v.asIdeal ^ ((t : ℝ) + 1 / 2) := hpowComb
    · rw [hC1, if_neg hcut]
      simpa only [norm_zero] using
        (Real.rpow_nonneg (show 0 ≤ qI v.asIdeal by simp [qI])
          ((t : ℝ) + 1 / 2))


end PoissonSupplementary

end ArtinPrimitiveRoots.A2

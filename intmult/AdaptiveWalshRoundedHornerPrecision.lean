/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshMixedPrecision
import AdaptiveWalshScheduledNumeratorBound

namespace AdaptiveTape.SharedExecution
open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code PhysicalWalsh WalshGeneratedPhysical
open OAI.LinearAlgebra.FiniteFourier
open private sh N Bank halfCount numeratorCoeff scaledBank slotScale from AdaptiveWalshScheduledDescriptorFilm
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
open private freeVector_bound from AdaptiveWalshFreeRectangleExecution

noncomputable section
set_option maxHeartbeats 20000000
variable {k : ℕ} {I : Type}
variable (mask : Finset (Fin k)) (j : Fin (agenda mask).length)

/-- Bounds for the reached norm and the comparison error obey the same
chronological recurrence, with different local budgets. -/
def scheduledHornerBudget (Q B : ℝ) (ds : List ℕ) (x : ℝ) : ℝ :=
  ds.foldl (fun a _ => Q * a + B) x

/-- Propagation through the actual emitted numerator, conditional on the
identification of the exact mixed step with a bounded linear operator and
on a scalar envelope for the reached prefixes. -/
theorem scheduledNumeratorFold_propagation : ∃ cutoff : ℕ, ∀ k ≥ cutoff,
    ∀ (mask : Finset (Fin k)) (j : Fin (agenda mask).length)
      (hs : (sh mask j).level = 1) {I : Type} (saved src out : Bank (I := I) mask j)
      (ds : List ℕ) (_traj : ScheduledNumeratorFold mask j hs saved ds src out)
      (i : I) (L : Vector (N mask j) →ₗ[ℂ] Vector (N mask j))
      (Q B A D : ℝ) (x : Vector (N mask j)),
    let read : Bank (I := I) mask j → Vector (N mask j) := fun a => WithLp.toLp 2 (value k ∘ a i)
    let δ := Real.sqrt (N mask j) * (4 / (2 : ℝ)^(62*k))
    (∀ a, ‖L a‖ ≤ Q * ‖a‖) → 0 ≤ Q →
    (∀ (a : Bank (I := I) mask j) z, mixedReachedExact mask j hs a i
      (fun z => (halfCount k : ℂ) * value k (a i z)) z = L (read a) z) →
    (∀ d ∈ ds, ‖(numeratorCoeff k d : ℂ) • read saved‖ ≤ B ∧
      ∀ z, ‖(numeratorCoeff k d : ℂ) * value k (saved i z)‖ ≤ (2:ℝ)^(23*k)) →
    (∀ p s : List ℕ, ds = p ++ s → scheduledHornerBudget Q (B + δ) p A ≤ (2:ℝ)^(14*k)) →
    ‖read src‖ ≤ A → ‖read src - x‖ ≤ D →
    ‖read out‖ ≤ scheduledHornerBudget Q (B + δ) ds A ∧
    ‖read out - ds.foldl (fun a d => L a + (numeratorCoeff k d : ℂ) • read saved) x‖ ≤
      scheduledHornerBudget Q δ ds D := by
  obtain ⟨cut, step⟩ := scheduledHornerIteration_reached_precision
  refine ⟨cut, ?_⟩
  intro k hk mask j hs I saved src out ds traj i L Q B A D x read δ op hQ bridge inject fence init err
  induction traj generalizing A D x with
  | nil => exact ⟨init, err⟩
  | @cons d ds src total out film tail ih =>
    let next : Bank (I := I) mask j := fun i z =>
      walshGrainMulAdd (exactFraction (numeratorCoeff k d)) (saved i z) (total i z)
    have srcFence z : ‖value k (src i z)‖ ≤ (2:ℝ)^(14*k) :=
      (PiLp.norm_apply_le (read src) z).trans (init.trans (fence [] (d :: ds) rfl))
    have inj := inject d List.mem_cons_self
    obtain ⟨_, defect⟩ := step k hk mask j hs src saved total i (numeratorCoeff k d)
      film srcFence inj.2
    let y := L (read src) + (numeratorCoeff k d : ℂ) • read saved
    have localError : ‖read next - y‖ ≤ δ := by
      apply freeVector_bound _ _ (by positivity)
      intro z
      change ‖value k (next i z) - ((L (read src)) z + (numeratorCoeff k d : ℂ) * value k (saved i z))‖ ≤ _
      rw [← bridge src z]
      exact defect z
    have nextNorm : ‖read next‖ ≤ Q * A + (B + δ) := by
      have hy : ‖y‖ ≤ Q * A + B := (norm_add_le ..).trans
        (add_le_add ((op _).trans (mul_le_mul_of_nonneg_left init hQ)) inj.1)
      linarith [(norm_le_norm_sub_add (read next) y).trans (add_le_add localError hy)]
    let x' := L x + (numeratorCoeff k d : ℂ) • read saved
    have nextError : ‖read next - x'‖ ≤ Q * D + δ := by
      have heq : read next - x' = (read next - y) + L (read src - x) := by
        rw [map_sub]
        dsimp [x', y]
        abel
      rw [heq]
      linarith [(norm_add_le (read next - y) (L (read src - x))).trans
        (add_le_add localError ((op _).trans (mul_le_mul_of_nonneg_left err hQ)))]
    exact ih (Q * A + (B + δ)) (Q * D + δ) x'
      (fun n hn => inject n (List.mem_cons_of_mem _ hn))
      (fun p s h => fence (d :: p) s (congrArg (List.cons d) h)) nextNorm nextError

open private predictorScale from AdaptiveWalshScheduledDescriptorFilm
open private phase from AdaptiveWalshSharedPencil

private theorem slotScale_norm (hs : (sh mask j).level = 1) (z : Fin (N mask j)) :
    ‖(slotScale mask j hs z : ℂ)‖ ≤ 1 := by
  unfold slotScale predictorScale
  rw [Rat.cast_div, norm_div, Rat.cast_pow, norm_pow]
  simp only [Rat.cast_neg, Rat.cast_one, norm_neg, norm_one, one_pow,
    Rat.cast_natCast, Complex.norm_natCast]
  exact div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos (walshWindowDegree k)) (by positivity)

private theorem piLp_coord_sub_le {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) {B : ℝ}
    (h : ‖u - v‖ ≤ B) (z : Fin n) : ‖u z - v z‖ ≤ B :=
  (PiLp.norm_apply_le (u - v) z).trans h

private theorem final_scale_bound {ε B : ℝ} {v a b s : ℂ}
    (h1 : ‖v - s * a‖ ≤ ε) (h2 : ‖a - b‖ ≤ B) (hs : ‖s‖ ≤ 1) :
    ‖v - s * b‖ ≤ ε + B := by
  have e : v - s * b = (v - s * a) + s * (a - b) := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add h1 ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans h2

private theorem scale_defect (q : Fin (N mask j) → ℚ) (a : Bank (I := I) mask j) (i : I)
    (z : Fin (N mask j)) (fit : ‖(q z : ℂ) * value k (a i z)‖ ≤ (2:ℝ)^(24*k)) :
    ‖value k (scaledBank mask j q a i z) - (q z : ℂ) * value k (a i z)‖ ≤
      1 / (2:ℝ)^(70*k) := by
  have hz : value k (0 : Record k) = 0 := by
    unfold FixedPoint.value Grid.meaning Grid.aspect Grid.toC Grid.lift
    simp
  apply (show ‖value k (scaledBank mask j q a i z) - (q z : ℂ) * value k (a i z)‖ ≤ _ from ?_)
  simpa only [scaledBank, hz, add_zero] using
    scheduledPredictor_macDefect (q z) (a i z) 0
      (walshFixedPoint_headroom _ (by simpa only [hz, add_zero] using fit))

/-- The Euclidean read-out of a bank slice, as an ordinary constant so
statements do not unfold a nested `let` during elaboration. -/
def hornerRead {I : Type} (i : I) (a : Bank (I := I) mask j) : Vector (N mask j) :=
  WithLp.toLp 2 (value k ∘ a i)

theorem hornerRead_apply {I : Type} (i : I) (a : Bank (I := I) mask j) (z : Fin (N mask j)) :
    hornerRead mask j i a z = value k (a i z) := rfl

/-- Scale tail: rounding the reached numerator bank costs one local
radius, and the final slot scale has norm at most one. -/
private theorem scale_tail (hs : (sh mask j).level = 1) {I : Type}
    (num : Bank (I := I) mask j) (i : I) (y : Vector (N mask j)) (E : ℝ)
    (hnum : ‖hornerRead mask j i num‖ ≤ (2:ℝ)^(24*k))
    (herr : ‖hornerRead mask j i num - y‖ ≤ E) (z : Fin (N mask j)) :
    ‖value k (scaledBank mask j (slotScale mask j hs) num i z) -
      (slotScale mask j hs z : ℂ) * y z‖ ≤ 1 / (2:ℝ)^(70*k) + E := by
  have hq : ‖(slotScale mask j hs z : ℂ)‖ ≤ 1 := slotScale_norm mask j hs z
  have product : ‖(slotScale mask j hs z : ℂ) * value k (num i z)‖ ≤ (2:ℝ)^(24*k) := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq).trans
      ((PiLp.norm_apply_le (hornerRead mask j i num) z).trans hnum)
  have rnd := scale_defect mask j (slotScale mask j hs) num i z product
  have hz : ‖value k (num i z) - y z‖ ≤ E :=
    piLp_coord_sub_le (hornerRead mask j i num) y herr z
  exact final_scale_bound rnd hz hq

/-- Seed and scale included. The prefixFence envelope is a scalar inequality for
all prefixes of the emitted list. The saved-source fence is stated in the
same Euclidean geometry as the numerator recurrence. The degree is carried
by the hypothesis `hd` so the statement never evaluates
`scheduledDescending (walshWindowDegree k)`. -/
theorem scheduledRoundedPredictor_propagation : ∃ cutoff : ℕ, ∀ k ≥ cutoff,
    ∀ (mask : Finset (Fin k)) (j : Fin (agenda mask).length)
      (hs : (sh mask j).level = 1) {I : Type} (saved num : Bank (I := I) mask j)
      (d : ℕ) (_hd : d = walshWindowDegree k)
      (_ : ScheduledNumeratorFold mask j hs saved (scheduledDescending d)
        (scaledBank mask j (fun _ => numeratorCoeff k d) saved) num)
      (i : I) (L : Vector (N mask j) →ₗ[ℂ] Vector (N mask j)) (Q C S : ℝ),
    (∀ a, ‖L a‖ ≤ Q * ‖a‖) → 0 ≤ Q →
    (∀ (a : Bank (I := I) mask j) z, mixedReachedExact mask j hs a i
      (fun z => (halfCount k : ℂ) * value k (a i z)) z = L (hornerRead mask j i a) z) →
    (∀ n, ‖(numeratorCoeff k n : ℂ)‖ ≤ C) →
    ‖hornerRead mask j i saved‖ ≤ S → C * S ≤ (2:ℝ)^(23*k) →
    (∀ p s : List ℕ, scheduledDescending d = p ++ s →
      scheduledHornerBudget Q (C*S + Real.sqrt (N mask j) * (4 / (2:ℝ)^(62*k))) p
        (C*S + Real.sqrt (N mask j) * (1 / (2:ℝ)^(70*k))) ≤ (2:ℝ)^(14*k)) →
    ∀ z, ‖value k (scaledBank mask j (slotScale mask j hs) num i z) -
      (slotScale mask j hs z : ℂ) * ((scheduledDescending d).foldl
        (fun a n => L a + (numeratorCoeff k n : ℂ) • hornerRead mask j i saved)
        ((numeratorCoeff k d : ℂ) • hornerRead mask j i saved)) z‖ ≤
      1 / (2:ℝ)^(70*k) + scheduledHornerBudget Q (Real.sqrt (N mask j) * (4 / (2:ℝ)^(62*k)))
        (scheduledDescending d)
        (Real.sqrt (N mask j) * (1 / (2:ℝ)^(70*k))) := by
  obtain ⟨cut, prop⟩ := scheduledNumeratorFold_propagation
  refine ⟨cut, ?_⟩
  intro k hk mask j hs I saved num d _hd traj i L Q C S op hQ bridge coeff source injection prefixFence
  have hC := (norm_nonneg ((numeratorCoeff k d : ℂ))).trans (coeff d)
  have envelope n : ‖(numeratorCoeff k n : ℂ) • hornerRead mask j i saved‖ ≤ C*S := by
    rw [norm_smul]
    exact mul_le_mul (coeff n) source (norm_nonneg _) hC
  have coord n z : ‖(numeratorCoeff k n : ℂ) * value k (saved i z)‖ ≤ C*S :=
    (PiLp.norm_apply_le ((numeratorCoeff k n : ℂ) • hornerRead mask j i saved) z).trans (envelope n)
  have mono {a b : ℕ} (h : a ≤ b) : (2:ℝ)^(a*k) ≤ 2^(b*k) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right k h)
  let seed := scaledBank mask j (fun _ => numeratorCoeff k d) saved
  let x : Vector (N mask j) := (numeratorCoeff k d : ℂ) • hornerRead mask j i saved
  have seedError : ‖hornerRead mask j i seed - x‖ ≤
      Real.sqrt (N mask j) * (1 / (2:ℝ)^(70*k)) := by
    apply freeVector_bound _ _ (by positivity)
    intro z
    exact scale_defect mask j _ saved i z ((coord d z).trans (injection.trans (mono (by decide))))
  have seedNorm : ‖hornerRead mask j i seed‖ ≤
      C*S + Real.sqrt (N mask j) * (1 / (2:ℝ)^(70*k)) := by
    linarith [(norm_le_norm_sub_add (hornerRead mask j i seed) x).trans (add_le_add seedError (envelope d))]
  obtain ⟨numNorm, numErr⟩ := prop k hk mask j hs saved seed num (scheduledDescending d) traj i L Q
    (C*S) (C*S + Real.sqrt (N mask j) * (1 / (2:ℝ)^(70*k)))
    (Real.sqrt (N mask j) * (1 / (2:ℝ)^(70*k))) x op hQ bridge
    (fun n _ => ⟨envelope n, fun z => (coord n z).trans injection⟩) prefixFence seedNorm seedError
  intro z
  have hnum : ‖hornerRead mask j i num‖ ≤ (2:ℝ)^(24*k) :=
    numNorm.trans ((prefixFence (scheduledDescending d) [] (by simp)).trans (mono (by decide)))
  exact scale_tail mask j hs num i _ _ hnum numErr z

#print axioms scheduledNumeratorFold_propagation
#print axioms scheduledRoundedPredictor_propagation
#print axioms scale_tail

end
end AdaptiveTape.SharedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

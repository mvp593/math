/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import TightCorner.UpstreamSeedEmbedding
import OAI.Probability.MatroidProphet.Main
import TightCorner.Reduction

/-! The existing online decision rule can be run on the exact record seed layout by projecting
its bits into the upstream seed interface. This gives a concrete target-length policy and
transfers every-prefix feasibility; it does not transfer the upstream biased seed law or reward
bound. -/

namespace TightCorner

open OAI.MatroidProphet MeasureTheory OAI.MatroidProphet.MainAlgorithm

/-- Run the upstream hidden rule after deterministically decoding the record seed. -/
noncomputable def recordHiddenRule {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ) :
    HiddenRule n (53 * n + 27) := by
  let A := completeHiddenRule M hE
  let decode : Seed (53 * n + 27) → Seed (mainSeedBits n) :=
    fun r => recordSourceSeed (recordSeedEquiv n r)
  exact {
    mask := fun r => A.mask (decode r)
    core := {
      decide := fun k r s h => A.core.decide k (decode r) s h
      measurable_decide := fun k => by
        have hm : Measurable (fun x : Seed (53 * n + 27) ×
            (Weights n × History n k) => (decode x.1, x.2)) :=
          ((measurable_of_countable decode).comp measurable_fst).prodMk measurable_snd
        convert (A.core.measurable_decide k).comp hm using 1
        rfl
    }
  }

@[simp] theorem recordHiddenRule_acceptedThrough {n : ℕ} (M : Matroid (Fin n))
    (hE : M.E = Set.univ) (r : Seed (53 * n + 27)) (w : Weights n)
    (π : ArrivalOrder n) (t : ℕ) :
    hiddenAcceptedThrough (recordHiddenRule M hE) r w π t =
      hiddenAcceptedThrough (completeHiddenRule M hE)
        (recordSourceSeed (recordSeedEquiv n r)) w π t := by
  rfl

@[simp] theorem recordHiddenRule_worstReward {n : ℕ} (M : Matroid (Fin n))
    (hE : M.E = Set.univ) (r : Seed (53 * n + 27)) (w : Weights n) :
    hiddenWorstReward (recordHiddenRule M hE) w r =
      hiddenWorstReward (completeHiddenRule M hE) w
        (recordSourceSeed (recordSeedEquiv n r)) := by
  rfl

/-- The concrete fair-record policy inherits the upstream pointwise branch lower bound after
projecting its seed. Unlike a distributional transfer, this is valid for every seed value. -/
theorem recordHiddenRule_branch_lower {n : ℕ} (M : Matroid (Fin n))
    (hE : M.E = Set.univ) (w : Weights n) (hw : ∀ e, 0 ≤ w e)
    (r : Seed (53 * n + 27)) :
    (if mainBranch (recordSourceSeed (recordSeedEquiv n r)) then
      mainWorstRounded M hE (mainMasks (recordSourceSeed (recordSeedEquiv n r)))
        (fun e => roundedLevel weightBase (w e))
    else maximumForMask M w (mainMasks (recordSourceSeed (recordSeedEquiv n r))).H) ≤
      hiddenWorstReward (recordHiddenRule M hE) w r := by
  rw [recordHiddenRule_worstReward]
  exact completeHiddenRule_lower M hE w hw
    (recordSourceSeed (recordSeedEquiv n r))

/-- Integrating the pointwise branch certificate gives a genuine lower bound under the exact
fair-record seed measure. This is a branchwise analysis route that does not invoke the upstream
source-law payoff theorem. -/
theorem recordHiddenRule_branch_integral_lower {n : ℕ} (M : Matroid (Fin n))
    (hE : M.E = Set.univ) (w : Weights n) (hw : ∀ e, 0 ≤ w e) :
    (∫ r, (if mainBranch (recordSourceSeed (recordSeedEquiv n r)) then
      mainWorstRounded M hE (mainMasks (recordSourceSeed (recordSeedEquiv n r)))
        (fun e => roundedLevel weightBase (w e))
    else maximumForMask M w (mainMasks (recordSourceSeed (recordSeedEquiv n r))).H)
      ∂recordFairSeedMeasure n) ≤
    ∫ r, hiddenWorstReward (recordHiddenRule M hE) w r ∂recordFairSeedMeasure n := by
  apply integral_mono (μ := recordFairSeedMeasure n) Integrable.of_finite Integrable.of_finite
  intro r
  exact recordHiddenRule_branch_lower M hE w hw r

/-- Expected worst-order reward of the record policy is exactly the upstream rule's reward
averaged under the deterministic projected seed. This identifies the remaining reward integral
without asserting that this pushforward has the upstream seed law. -/
theorem recordHiddenRule_reward_integral_eq_projection {n : ℕ} (M : Matroid (Fin n))
    (hE : M.E = Set.univ) (w : Weights n) :
    (∫ r, hiddenWorstReward (recordHiddenRule M hE) w r ∂recordFairSeedMeasure n) =
      ∫ r, hiddenWorstReward (completeHiddenRule M hE) w
        (recordSourceSeed (recordSeedEquiv n r)) ∂recordFairSeedMeasure n := by
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun r => recordHiddenRule_worstReward M hE r w

/-- The same reward identity on the projected seed law. This packages the exact measure under
which the missing payoff inequality must be proved. -/
theorem recordHiddenRule_reward_integral_eq_pushforward {n : ℕ} (M : Matroid (Fin n))
    (hE : M.E = Set.univ) (w : Weights n) :
    (∫ r, hiddenWorstReward (recordHiddenRule M hE) w r ∂recordFairSeedMeasure n) =
      ∫ r, hiddenWorstReward (completeHiddenRule M hE) w r ∂
        Measure.map (fun s : Seed (53 * n + 27) =>
          recordSourceSeed (recordSeedEquiv n s)) (recordFairSeedMeasure n) := by
  let g : Seed (53 * n + 27) → Seed (mainSeedBits n) := fun s =>
    recordSourceSeed (recordSeedEquiv n s)
  let f : Seed (mainSeedBits n) → ℝ :=
    fun r => hiddenWorstReward (completeHiddenRule M hE) w r
  have hmap := MeasureTheory.integral_map_of_stronglyMeasurable
    (μ := recordFairSeedMeasure n) (measurable_of_countable g)
    (measurable_of_countable f).stronglyMeasurable
  calc
    _ = ∫ s, f (g s) ∂recordFairSeedMeasure n := by
      simp [f, g]
    _ = ∫ r, f r ∂Measure.map g (recordFairSeedMeasure n) := hmap.symm

/-- The deterministic record-seed projection preserves the upstream policy's matroid
feasibility at every prefix. -/
theorem recordHiddenRule_feasible {n : ℕ} (M : Matroid (Fin n))
    (hE : M.E = Set.univ) :
    ∀ (w : Weights n) (hw : ∀ e, 0 ≤ w e)
      (r : Seed (53 * n + 27)) (π : ArrivalOrder n) (t : ℕ),
      M.Indep (hiddenAcceptedThrough (recordHiddenRule M hE) r w π t : Set (Fin n)) := by
  intro w _hw r π t
  rw [recordHiddenRule_acceptedThrough]
  exact completeHiddenRule_feasible M hE w _hw
    (recordSourceSeed (recordSeedEquiv n r)) π t

/-- All constructive setup fields of `FixedVectorAt` are met by the concrete record-seed
policy: exact seed length and fair product law, and prefix feasibility. The remaining field is
the expected worst-order reward inequality. -/
theorem recordHiddenRule_fixedVector_setup {n : ℕ} (M : Matroid (Fin n))
    (hE : M.E = Set.univ) :
    ∃ (bits : ℕ) (ν : Measure (Seed bits)), bits = 53 * n + 27 ∧
      ν = bernoulliSeedLaw (fun _ : Fin bits => (1 / 2 : ℝ))
        (by intro; norm_num) (by intro; norm_num) ∧ IsProbabilityMeasure ν ∧
      ∃ (A : HiddenRule n bits),
        (∀ (w : Weights n), (∀ e, 0 ≤ w e) →
          ∀ (r : Seed bits) (π : ArrivalOrder n) (t : ℕ),
            M.Indep (hiddenAcceptedThrough A r w π t : Set (Fin n))) := by
  refine ⟨53 * n + 27, recordFairSeedMeasure n, rfl,
    recordFairSeedMeasure_eq_explicit n, inferInstance,
    recordHiddenRule M hE, ?_⟩
  intro w hw r π t
  exact recordHiddenRule_feasible M hE w hw r π t

/-- Once the concrete record policy's expected worst-order payoff bound is proved, all exact
fixed-vector fields follow from the already checked seed and feasibility setup. This isolates the
remaining policy-level theorem as a single universally quantified analytic obligation. -/
theorem fixedVectorAt_of_recordHiddenRule_reward_bound {c : ℝ}
    (hreward : ∀ (n : ℕ) (M : Matroid (Fin n)) (hE : M.E = Set.univ),
      ∀ (w : Weights n), (∀ e, 0 ≤ w e) →
        c * optimum M w ≤
          ∫ r, hiddenWorstReward (recordHiddenRule M hE) w r
            ∂recordFairSeedMeasure n) :
    FixedVectorAt c := by
  intro n M hE
  refine ⟨53 * n + 27, recordFairSeedMeasure n, rfl,
    recordFairSeedMeasure_eq_explicit n, inferInstance, recordHiddenRule M hE, ?_, ?_⟩
  · intro w hw r π t
    exact recordHiddenRule_feasible M hE w hw r π t
  · intro w hw
    exact hreward n M hE w hw

/-- A payoff theorem stated directly under the exact projected measure is sufficient for the
fixed-vector target. This is the precise unproved analytic obligation after the policy and seed
setup are discharged. -/
theorem fixedVectorAt_of_recordHiddenRule_pushforward_reward_bound {c : ℝ}
    (hreward : ∀ (n : ℕ) (M : Matroid (Fin n)) (hE : M.E = Set.univ),
      ∀ (w : Weights n), (∀ e, 0 ≤ w e) →
        c * optimum M w ≤
          ∫ r, hiddenWorstReward (completeHiddenRule M hE) w r ∂
            Measure.map (fun s : Seed (53 * n + 27) =>
              recordSourceSeed (recordSeedEquiv n s)) (recordFairSeedMeasure n)) :
    FixedVectorAt c := by
  apply fixedVectorAt_of_recordHiddenRule_reward_bound
  intro n M hE w hw
  rw [recordHiddenRule_reward_integral_eq_pushforward M hE w]
  exact hreward n M hE w hw

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

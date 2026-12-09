/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import TightCorner.RecordSeed
import OAI.Probability.MatroidProphet.Main

/-! Coordinate projection from the record seed layout to the old 4n+2-bit construction.
This identifies the source masks deterministically; it does not claim that their laws match
or improve the source reward guarantee. -/

namespace TightCorner

open OAI.MatroidProphet MeasureTheory

/-- The old algorithm's four mask arrays and two shared coins, extracted from disjoint
record-seed coordinates. -/
noncomputable def recordSourceSeed {n : ℕ} (r : RecordSeed n) : Seed (mainSeedBits n) :=
  encodeMainSeed
    ( (fun e => recordMaxBit r e),
      (fun e => decide (recordBitCode (recordDBits r e) < 64)),
      (fun e => decide (recordBitCode (recordCBits r e) < 23)),
      (fun e => decide (recordBitCode (recordTBits r e) < 23)),
      (fun j => if j.val = 0 then decide (recordBitCode (recordBranchBits r) < 2 ^ 17)
        else recordParityBit r) )

/-- Projection produces precisely the four threshold masks encoded by the selected record
coordinates. -/
theorem recordSourceSeed_masks {n : ℕ} (r : RecordSeed n) :
    mainMasks (recordSourceSeed r) =
      ⟨seedSet (fun e => recordMaxBit r e),
       seedSet (fun e => decide (recordBitCode (recordDBits r e) < 64)),
       seedSet (fun e => decide (recordBitCode (recordCBits r e) < 23)),
       seedSet (fun e => decide (recordBitCode (recordTBits r e) < 23)),
       recordParityBit r⟩ := by
  rw [recordSourceSeed, mainMasks_encodeMainSeed]
  simp [recordParityBit]

/-- The projected first shared coin is the half-threshold of the 18-bit branch block. -/
theorem recordSourceSeed_branch (n : ℕ) (r : RecordSeed n) :
    mainBranch (recordSourceSeed r) = decide (recordBitCode (recordBranchBits r) < 2 ^ 17) := by
  rw [recordSourceSeed, encodeMainSeed_branch]
  simp [recordBranchBits]


/-- The projected branch bit's true event is precisely the half-threshold event on the shared
18-bit branch block. -/
theorem recordSourceSeed_branch_true_iff {n : ℕ} (r : RecordSeed n) :
    mainBranch (recordSourceSeed r) = true ↔
      recordBitCode (recordBranchBits r) < 2 ^ 17 := by
  rw [recordSourceSeed_branch]
  simp only [decide_eq_true_eq]

/-- The four per-element coins exposed by the projection have exactly the upstream
marginals under the fair record seed. This is only a marginal statement, not joint-law
identification for the whole projected seed. -/
theorem recordSourceSeed_local_coin_marginals (n : ℕ) (e : Fin (n + 1)) :
    (∫ r, if recordMaxBit (recordSeedEquiv (n + 1) r) e = true then (1 : ℝ) else 0
      ∂recordFairSeedMeasure (n + 1)) = 1 / 2 ∧
    (∫ r, if recordBitCode (recordDBits (recordSeedEquiv (n + 1) r) e) < 64
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure (n + 1)) = 1 / 4 ∧
    (∫ r, if recordBitCode (recordCBits (recordSeedEquiv (n + 1) r) e) < 23
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure (n + 1)) = (23 : ℝ) / 262144 ∧
    (∫ r, if recordBitCode (recordTBits (recordSeedEquiv (n + 1) r) e) < 23
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure (n + 1)) = (23 : ℝ) / 262144 := by
  have hHcard : (Fintype.card {x : RecordLocalSeed // x.1 = true} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) = 1 / 2 := by
    let γ : Type := (Fin 2 → Bool) × ((Fin 8 → Bool) ×
      ((Fin 18 → Bool) × (Fin 18 → Bool)))
    change (Fintype.card {x : Bool × γ // x.1 = true} : ℝ) /
      (Fintype.card (Bool × γ) : ℝ) = 1 / 2
    have hn : Fintype.card {x : Bool × γ // x.1 = true} =
        Fintype.card {b : Bool // b = true} * Fintype.card γ :=
      uniform_product_fst_card (fun b : Bool => b = true)
    rw [hn, Fintype.card_prod]
    norm_num [γ]
  have hDcard : (Fintype.card {x : RecordLocalSeed //
      recordBitCode (recordLocalDTranspose x).1 < 64} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) = 1 / 4 := by
    rw [recordLocal_transposed_threshold_probability recordLocalDTranspose 64 (by norm_num)]
    norm_num
  have hH := recordFairSeed_each_local_event_probability n e
    (fun x : RecordLocalSeed => x.1 = true) (1 / 2) hHcard
  have hD := recordFairSeed_each_local_event_probability n e
    (fun x : RecordLocalSeed => recordBitCode (recordLocalDTranspose x).1 < 64)
    (1 / 4) hDcard
  refine ⟨?_, ?_, recordFairSeed_each_local_c_threshold_probability n e,
    recordFairSeed_each_local_t_threshold_probability n e⟩
  · exact hH
  · exact hD

/-- The D and C coordinates in the projected source seed are independent within each
local block, with their exact product probability under the fair record seed. -/
theorem recordSourceSeed_local_DC_joint_probability (n : ℕ) (e : Fin (n + 1)) :
    (∫ r, if recordBitCode (recordDBits (recordSeedEquiv (n + 1) r) e) < 64 ∧
      recordBitCode (recordCBits (recordSeedEquiv (n + 1) r) e) < 23
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure (n + 1)) =
        (1 / 4 : ℝ) * ((23 : ℝ) / 262144) := by
  have hcard : (Fintype.card {x : RecordLocalSeed //
      recordBitCode (recordLocalDCTranspose x).1 < 64 ∧
      recordBitCode (recordLocalDCTranspose x).2.1 < 23} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) =
        (1 / 4 : ℝ) * ((23 : ℝ) / 262144) := by
    rw [recordLocal_two_transposed_threshold_probability
      recordLocalDCTranspose 64 23 (by norm_num) (by norm_num)]
    norm_num
  have h := recordFairSeed_each_local_event_probability n e
    (fun x : RecordLocalSeed =>
      recordBitCode (recordLocalDCTranspose x).1 < 64 ∧
      recordBitCode (recordLocalDCTranspose x).2.1 < 23)
    ((1 / 4 : ℝ) * ((23 : ℝ) / 262144)) hcard
  exact h

/-- Across all labels, the projected D/C threshold events factor with the exact product
rate. This handles a useful family of events but is not the full law of the projected seed. -/
theorem recordSourceSeed_all_local_DC_joint_probability (n : ℕ) :
    (∫ r, if (∀ e, recordBitCode (recordDBits (recordSeedEquiv n r) e) < 64 ∧
        recordBitCode (recordCBits (recordSeedEquiv n r) e) < 23)
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) =
        ((1 / 4 : ℝ) * ((23 : ℝ) / 262144)) ^ n := by
  have hcard : (Fintype.card {x : RecordLocalSeed //
      recordBitCode (recordLocalDCTranspose x).1 < 64 ∧
      recordBitCode (recordLocalDCTranspose x).2.1 < 23} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) =
        (1 / 4 : ℝ) * ((23 : ℝ) / 262144) := by
    rw [recordLocal_two_transposed_threshold_probability
      recordLocalDCTranspose 64 23 (by norm_num) (by norm_num)]
    norm_num
  exact recordFairSeed_all_local_predicate_probability n
    (fun x : RecordLocalSeed =>
      recordBitCode (recordLocalDCTranspose x).1 < 64 ∧
      recordBitCode (recordLocalDCTranspose x).2.1 < 23)
    ((1 / 4 : ℝ) * ((23 : ℝ) / 262144)) hcard


/-- The half-threshold chosen for the projected shared branch coordinate has exact fair
frequency in the 27-bit shared block. -/
theorem recordSharedBranch_half_threshold_probability :
    (Fintype.card {s : RecordSharedSeed //
      recordBitCode (recordSharedBranchTranspose s).1 < 2 ^ 17} : ℝ) /
      (Fintype.card RecordSharedSeed : ℝ) = 1 / 2 := by
  rw [product_bitCode_threshold_probability recordSharedBranchTranspose
    (2 ^ 17) (by norm_num)]
  norm_num

/-- Under the upstream seed law, each C-mask coordinate has the thinning-rate marginal.
This makes the law mismatch of the deterministic fair-seed projection explicit. -/
theorem sourceSeed_C_marginal (n : ℕ) (e : Fin n) :
    (∫ r, if e ∈ (mainMasks r).C then (1 : ℝ) else 0 ∂sourceSeedLaw n) = thinningRate := by
  change (∫ r, (fun m (_ : Bool) => if e ∈ m.C then (1 : ℝ) else 0)
    (mainMasks r) (mainBranch r) ∂sourceSeedLaw n) = _
  rw [integral_sourceSeedLaw (fun m _ => if e ∈ m.C then (1 : ℝ) else 0)]
  simp [branchExpectation, fairParityExpectation, bitsExpectation_const]
  have hpoint : ∀ C : Finset (Fin n),
      (if e ∈ C then 1 - branchRate else 0) +
        (if e ∈ C then branchRate else 0) = if e ∈ C then (1 : ℝ) else 0 := by
    intro C
    by_cases h : e ∈ C <;> simp [h]
  rw [bitsExpectation_congr (fun _ : Fin n => thinningRate) Finset.univ
    (fun C _ => hpoint C)]
  exact bitsExpectation_mem (fun _ : Fin n => thinningRate) Finset.univ e (Finset.mem_univ e)

/-- The projected record seed has its actual C-mask marginal, obtained from the fair
record-layout threshold count. -/
theorem recordProjection_C_marginal (n : ℕ) (e : Fin (n + 1)) :
    (∫ r, if e ∈ (mainMasks (recordSourceSeed (recordSeedEquiv (n + 1) r))).C
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure (n + 1)) = (23 : ℝ) / 262144 := by
  have heq : ∀ r : Seed (47 * (n + 1) + 27),
      (if e ∈ (mainMasks (recordSourceSeed (recordSeedEquiv (n + 1) r))).C
        then (1 : ℝ) else 0) =
      (if recordBitCode (recordCBits (recordSeedEquiv (n + 1) r) e) < 23
        then (1 : ℝ) else 0) := by
    intro r
    rw [recordSourceSeed_masks]
    simp [seedSet]
  calc
    _ = ∫ r, if recordBitCode (recordCBits (recordSeedEquiv (n + 1) r) e) < 23
        then (1 : ℝ) else 0 ∂recordFairSeedMeasure (n + 1) := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall heq
    _ = (23 : ℝ) / 262144 := recordFairSeed_each_local_c_threshold_probability n e

/-- Thus the projection's C-mask marginal differs from that of the upstream source law; in
particular, the projected seed law cannot equal `sourceSeedLaw`. -/
theorem recordProjection_C_marginal_ne_source (n : ℕ) (e : Fin (n + 1)) :
    (∫ r, if e ∈ (mainMasks (recordSourceSeed (recordSeedEquiv (n + 1) r))).C
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure (n + 1)) ≠
    (∫ r, if e ∈ (mainMasks r).C then (1 : ℝ) else 0 ∂sourceSeedLaw (n + 1)) := by
  rw [recordProjection_C_marginal, sourceSeed_C_marginal]
  norm_num [thinningRate]

/-- The full pushforward seed law of the deterministic projection is not the upstream
biased seed law. The differing C-coordinate statistic witnesses this directly. -/
theorem recordSourceSeed_map_ne_sourceSeedLaw (n : ℕ) :
    Measure.map (fun r : Seed (47 * (n + 1) + 27) =>
      recordSourceSeed (recordSeedEquiv (n + 1) r)) (recordFairSeedMeasure (n + 1)) ≠
      sourceSeedLaw (n + 1) := by
  intro hmap
  let g : Seed (47 * (n + 1) + 27) → Seed (mainSeedBits (n + 1)) := fun r =>
    recordSourceSeed (recordSeedEquiv (n + 1) r)
  let f : Seed (mainSeedBits (n + 1)) → ℝ := fun r =>
    if (0 : Fin (n + 1)) ∈ (mainMasks r).C then 1 else 0
  have hintegral := MeasureTheory.integral_map_of_stronglyMeasurable
    (μ := recordFairSeedMeasure (n + 1)) (measurable_of_countable g)
    (measurable_of_countable f).stronglyMeasurable
  have hne := recordProjection_C_marginal_ne_source n 0
  apply hne
  change (∫ r, f (g r) ∂recordFairSeedMeasure (n + 1)) =
    ∫ r, f r ∂sourceSeedLaw (n + 1)
  rw [← hintegral, hmap]

/-- The C-coordinate threshold in this experimental projection does not reproduce the
older upstream algorithm's thinning rate. This prevents treating the projection as a
law-preserving embedding of that algorithm. -/
theorem recordSourceSeed_C_rate_ne_upstream :
    (23 : ℝ) / 262144 ≠ sourceCoinProbability ⟨2, by omega⟩ := by
  norm_num [sourceCoinProbability, thinningRate]


/-- The projected upstream branch coin is fair under the full record seed measure. This is a
marginal statement only; it does not identify the projected seed law. -/
theorem recordSourceSeed_branch_probability (n : ℕ) :
    (∫ r, if mainBranch (recordSourceSeed (recordSeedEquiv n r))
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) = 1 / 2 := by
  let pShared : RecordSharedSeed → Prop := fun s =>
    recordBitCode (recordSharedBranchTranspose s).1 < 2 ^ 17
  have hfreq : (Fintype.card {s : RecordSharedSeed // pShared s} : ℝ) /
      (Fintype.card RecordSharedSeed : ℝ) = 1 / 2 := by
    have h := product_bitCode_threshold_probability (k := 18) (α := RecordSharedSeed)
      (γ := (Fin 8 → Bool) × Bool) recordSharedBranchTranspose (2 ^ 17) (by norm_num)
    change (Fintype.card {s : RecordSharedSeed //
      recordBitCode (recordSharedBranchTranspose s).1 < 2 ^ 17} : ℝ) /
      (Fintype.card RecordSharedSeed : ℝ) = 1 / 2
    rw [h]
    norm_num
  have hind := recordFairSeed_local_shared_independent n
    (fun _ : Fin n → RecordLocalSeed => True) pShared
  have hlocal : (Fintype.card {x : Fin n → RecordLocalSeed // True} : ℝ) /
      (Fintype.card (Fin n → RecordLocalSeed) : ℝ) = 1 := by
    rw [Fintype.card_subtype_true]
    exact div_self (by positivity)
  have hchange : (∫ r, if pShared (recordSeedEquiv n r).2
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) =
      (Fintype.card {s : RecordSharedSeed // pShared s} : ℝ) /
        (Fintype.card RecordSharedSeed : ℝ) := by
    rw [hlocal, one_mul] at hind
    simpa only [true_and] using hind
  calc
    _ = (∫ r, if pShared (recordSeedEquiv n r).2
        then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) := by
          apply integral_congr_ae
          filter_upwards [] with r
          have hcoin : mainBranch (recordSourceSeed (recordSeedEquiv n r)) = true ↔
              pShared (recordSeedEquiv n r).2 := by
            have h := recordSourceSeed_branch_true_iff (recordSeedEquiv n r)
            have hbits : recordBranchBits (recordSeedEquiv n r) =
                (recordSharedBranchTranspose (recordSeedEquiv n r).2).1 := rfl
            rw [hbits] at h
            exact h
          by_cases h : pShared (recordSeedEquiv n r).2
          · have hb : mainBranch (recordSourceSeed (recordSeedEquiv n r)) = true :=
              hcoin.mpr h
            simp [hb, h]
          · have hb : mainBranch (recordSourceSeed (recordSeedEquiv n r)) = false := by
              cases hmain : mainBranch (recordSourceSeed (recordSeedEquiv n r)) with
              | false => rfl
              | true => exact (h (hcoin.mp hmain)).elim
            simp [hb, h]
    _ = _ := hchange.trans hfreq

/-- The projected branch bit is independent of every event determined by the per-label
record blocks. The shared phase/parity bits are not included in this claim. -/
theorem recordFairSeed_local_branch_independent (n : ℕ)
    (pLocal : (Fin n → RecordLocalSeed) → Prop) [DecidablePred pLocal] :
    (∫ r, if pLocal (recordSeedEquiv n r).1 ∧
        mainBranch (recordSourceSeed (recordSeedEquiv n r)) = true
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) =
      ((Fintype.card {x : Fin n → RecordLocalSeed // pLocal x} : ℝ) /
        (Fintype.card (Fin n → RecordLocalSeed) : ℝ)) * (1 / 2) := by
  let pShared : RecordSharedSeed → Prop := fun s =>
    recordBitCode (recordSharedBranchTranspose s).1 < 2 ^ 17
  have hfreq : (Fintype.card {s : RecordSharedSeed // pShared s} : ℝ) /
      (Fintype.card RecordSharedSeed : ℝ) = 1 / 2 := by
    have h := product_bitCode_threshold_probability (k := 18) (α := RecordSharedSeed)
      (γ := (Fin 8 → Bool) × Bool) recordSharedBranchTranspose (2 ^ 17) (by norm_num)
    change (Fintype.card {s : RecordSharedSeed //
      recordBitCode (recordSharedBranchTranspose s).1 < 2 ^ 17} : ℝ) /
      (Fintype.card RecordSharedSeed : ℝ) = 1 / 2
    rw [h]
    norm_num
  have hind := recordFairSeed_local_shared_independent n pLocal pShared
  have hchange : (∫ r, if pLocal (recordSeedEquiv n r).1 ∧
      pShared (recordSeedEquiv n r).2 then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) =
      ((Fintype.card {x : Fin n → RecordLocalSeed // pLocal x} : ℝ) /
        (Fintype.card (Fin n → RecordLocalSeed))) *
        ((Fintype.card {s : RecordSharedSeed // pShared s} : ℝ) /
          (Fintype.card RecordSharedSeed : ℝ)) := hind
  calc
    _ = (∫ r, if pLocal (recordSeedEquiv n r).1 ∧
        pShared (recordSeedEquiv n r).2 then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) := by
          apply integral_congr_ae
          filter_upwards [] with r
          have hcoin : mainBranch (recordSourceSeed (recordSeedEquiv n r)) = true ↔
              pShared (recordSeedEquiv n r).2 := by
            have h := recordSourceSeed_branch_true_iff (recordSeedEquiv n r)
            have hbits : recordBranchBits (recordSeedEquiv n r) =
                (recordSharedBranchTranspose (recordSeedEquiv n r).2).1 := rfl
            rw [hbits] at h
            exact h
          simp only [hcoin]
    _ = _ := by rw [hchange, hfreq]

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

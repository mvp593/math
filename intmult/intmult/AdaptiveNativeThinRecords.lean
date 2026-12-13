/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI
import AdaptiveNativeThinPath
import AdaptiveNativeThinSweepSize

namespace AdaptiveTape.NativeFourier.Batch

open AstraSolve NativeGood
open OAI.Computability.IntegerMultiplication.Code

noncomputable section
set_option linter.style.haveILetI false

variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
variable (g : Generated p B.m) (hp : 2 < p)

/-! ## Records bound for an arbitrary sheet satisfying `FitsGate` -/

/-- If every entry of a sheet fits the gate bound, the flattened
`ThinRun.records` list (one entry per `(r, d)` pair) is bounded by
`(B.span * B.S + 1) * 50 * (B.R + 1)^2`.  Here `B.R = rows B.m`. -/
theorem records_size_le_of_fitsGate (a : B.Sheet) (ha : B.FitsGate a) :
    size (ThinRun.records B a) ≤ (B.span * B.S + 1) * 50 * (B.R + 1) ^ 2 := by
  have hlen : (ThinRun.records B a).length = B.span * B.S := by
    simp [ThinRun.records]
  have hentry : ∀ i (hi : i < (ThinRun.records B a).length),
      size (ThinRun.records B a)[i] ≤ 40 * (rows B.m + 1) ^ 2 := by
    intro i hi
    have hi' : i < B.span * B.S := by rwa [hlen] at hi
    have hget : (ThinRun.records B a)[i]'(by rwa [hlen]) =
        a ((finProdFinEquiv (m := B.span) (n := B.S)).symm ⟨i, hi'⟩).1
          ((finProdFinEquiv (m := B.span) (n := B.S)).symm ⟨i, hi'⟩).2 := by
      simp [ThinRun.records]
    rw [hget]
    exact ha _ _
  have h := size_list_le (ThinRun.records B a) (40 * (rows B.m + 1) ^ 2) hentry
  rw [hlen] at h
  refine h.trans ?_
  have hQ : 1 ≤ (B.R + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hR : B.R = rows B.m := rfl
  rw [hR]
  nlinarith [hQ, Nat.zero_le (B.span * B.S)]

#print axioms records_size_le_of_fitsGate

variable {cutoff parameter : ℕ} (H : NativeLiveFrame.Ready cutoff parameter)
  (i : InterchangeFrameExec.WidePacket cutoff)

private theorem physical_small :
    ThinRun.prime parameter i ≤ (ThinRun.B H i).m + 2 :=
  physical_prime H i

private theorem physical_gt_two : 2 < ThinRun.prime parameter i :=
  (modulus_spec parameter i).2

private theorem physical_prime_fact :
    Fact (ThinRun.prime parameter i).Prime :=
  ⟨(modulus_spec parameter i).1⟩

/-- Rectangularity of the seed sheet: `formed` (for `b = false`) and
`decoded` (for `b = true`) both have `B.thin` entries in each bank,
by the `ThinFormCap` length theorems. -/
private theorem seed_rectangular (b : Bool) :
    (ThinRun.B H i).Rectangular (ThinRun.seed H i b) := by
  haveI : Fact (ThinRun.prime parameter i).Prime := physical_prime_fact (parameter := parameter) i
  intro r d
  cases b with
  | false =>
    simp only [ThinRun.seed, Bool.cond_false]
    unfold ThinRun.formed
    exact form_length (ThinRun.B H i) (physicalPlan H i).size
      (physicalPlan H i).generated (physical_gt_two (parameter := parameter) i) _ _ r d
  | true =>
    simp only [ThinRun.seed, Bool.cond_true]
    unfold ThinRun.decoded
    exact decode_length (ThinRun.B H i) (physicalPlan H i).size
      (physicalPlan H i).generated (physical_gt_two (parameter := parameter) i) _ r d

/-- The seed sheet fits the gate bound, from the `ThinFormCap` size
theorems for `formed` and `decoded` (small-prime hypothesis `hs`). -/
private theorem seed_fitsGate (b : Bool) :
    (ThinRun.B H i).FitsGate (ThinRun.seed H i b) := by
  haveI : Fact (ThinRun.prime parameter i).Prime := physical_prime_fact (parameter := parameter) i
  intro r d
  cases b with
  | false =>
    simp only [ThinRun.seed, Bool.cond_false]
    unfold ThinRun.formed
    exact form_size_le40 (ThinRun.B H i) (physicalPlan H i).size
      (physicalPlan H i).generated (physical_gt_two (parameter := parameter) i) (physical_small H i) _ _ r d
  | true =>
    simp only [ThinRun.seed, Bool.cond_true]
    unfold ThinRun.decoded
    exact decode_size_le40 (ThinRun.B H i) (physicalPlan H i).size
      (physicalPlan H i).generated (physical_gt_two (parameter := parameter) i) (physical_small H i) _ r d

/-- Combined invariant for `ThinRun.after H i b ks` at every list `ks`:
the sheet is rectangular (each bank has `B.thin` entries, as required
by `gateStep`) and fits the gate bound.

Proof by reverse induction on `ks`: the empty list is the seed
(`ThinFormCap` bounds above); appending one index `k` is a single
`gateStep` (`ThinRun.after_append`), whose output is rectangular
unconditionally (`Wire.Skinny.gateStep_rect`) and fits the gate bound
under the small-prime hypothesis and rectangularity of its input
(`ThinSweepSize.gateStep_fitsGate`). -/
private theorem after_rectangular_and_fitsGate (b : Bool) (ks : List (ThinRun.Slot H i)) :
    (ThinRun.B H i).Rectangular (ThinRun.after H i b ks) ∧
    (ThinRun.B H i).FitsGate (ThinRun.after H i b ks) := by
  induction ks using List.reverseRecOn with
  | nil =>
    have h0 : ThinRun.after H i b ([] : List (ThinRun.Slot H i)) = ThinRun.seed H i b := rfl
    rw [h0]
    exact ⟨seed_rectangular H i b, seed_fitsGate H i b⟩
  | append_singleton ks k ih =>
    obtain ⟨hrect, _⟩ := ih
    rw [ThinRun.after_append]
    haveI : Fact (ThinRun.prime parameter i).Prime := physical_prime_fact (parameter := parameter) i
    refine ⟨Wire.Skinny.gateStep_rect _ _ _ _ _ _ _, ?_⟩
    exact gateStep_fitsGate (ThinRun.job H i) (physicalArity H i) (physicalStride H i)
      (physicalPlan H i).generated (physical_gt_two (parameter := parameter) i) (physical_small H i)
      k (ThinRun.after H i b ks) hrect b

/-- `B.FitsGate` for `ThinRun.after H i b ks`, for every direction `b`
and every list `ks` of slot indices: empty list by the `ThinFormCap`
seed bounds, nonempty lists by the last `gateStep`
(`ThinSweepSize`). -/
theorem fitsGate_after (b : Bool) (ks : List (ThinRun.Slot H i)) :
    (ThinRun.B H i).FitsGate (ThinRun.after H i b ks) :=
  (after_rectangular_and_fitsGate H i b ks).2

/-- `B.Rectangular` for `ThinRun.after H i b ks`, for every direction
`b` and every list `ks`: the seed is rectangular by the `ThinFormCap`
length theorems and every `gateStep` preserves rectangularity. -/
theorem rectangular_after (b : Bool) (ks : List (ThinRun.Slot H i)) :
    (ThinRun.B H i).Rectangular (ThinRun.after H i b ks) :=
  (after_rectangular_and_fitsGate H i b ks).1

/-- Size bound for the flattened records of `ThinRun.after H i b ks`:
`size (ThinRun.records B (ThinRun.after H i b ks)) ≤
(B.span * B.S + 1) * 50 * (B.R + 1)^2`, for every `b` and `ks`. -/
theorem records_after_size_le (b : Bool) (ks : List (ThinRun.Slot H i)) :
    size (ThinRun.records (ThinRun.B H i) (ThinRun.after H i b ks)) ≤
      ((ThinRun.B H i).span * (ThinRun.B H i).S + 1) * 50 *
        ((ThinRun.B H i).R + 1) ^ 2 :=
  records_size_le_of_fitsGate (ThinRun.B H i) _ (fitsGate_after H i b ks)

#print axioms fitsGate_after
#print axioms rectangular_after
#print axioms records_after_size_le

end

end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

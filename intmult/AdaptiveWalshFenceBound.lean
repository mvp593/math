/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTrajectory
import AdaptiveWalshArrayScanBridge
import AdaptiveWalshArrayExecution
import AdaptivePrecisionSchedule
import AdaptiveWalshWidthBudget
import AdaptiveWalshHornerProduction
import AdaptiveWalshHermite
import AdaptiveWalshNodeInputConstruction
import OAI.Computability.NearSquareRoot.PrecisionGrid

/-! # Sharpest true prefix bound for the saved-bank fence (W2c2)

The production Horner discharge
(`AdaptiveWalshHornerProduction.scheduledRoundedPredictor_propagation_walsh_of_recordArray_fence`)
needs the fence `C * ‖recordArray (saved i)‖ ≤ 2^(13k)` where
`C = walshNumeratorCoeffBound k`.  The saved slice is a *prefix state* of an
assembled trajectory (`walshArrayRecords plan initial t` for some `t ≤ N`),
so the question is: what growth factor `G` satisfies
`‖recordArray (state t)‖ ≤ G * ‖recordArray initial‖ + 1` for all prefixes
`t`, and what payload-size hypothesis then implies the fence?

## The upstream prefix proof that is actually available

`OAI.Computability.NearSquareRoot.PrecisionPieceTrajectory.trajectory_bound`
does NOT itself bound prefixes; it delegates to
`roundedLayerPrefix_bound` (`PrecisionLayers.lean:32`), whose statement is
`‖v j‖ ≤ R` whenever `‖v 0‖ + m*δ ≤ R` and `‖v (j+1) - U j (v j)‖ ≤ δ` for
*unitary* `U j` (`norm_exactLayerPrefix`: the exact prefix has the initial
norm).  That hypothesis (every exact step an isometry) is FALSE for
`walshArrayRecords` trajectories: a `mulAdd` step has operator norm up to
`1 + B` (`walshRoleMultiplyAdd_opNorm`), and the schedule only gives the
exact interval gains `‖exactInterval op s j‖ ≤ (A^B)^(d+1)` for prefixes
(`nestedInterval_bounds`).  So the ε-accumulation form
`‖state t‖ ≤ ‖initial‖ + t*δ` is not available for these trajectories; the
sharpest TRUE form provable from `WalshArraySchedule` alone is the gain
form of Theorem A, and it is exactly what `nestedWalshArray_accuracy`
(AdaptiveWalshArrayExecution) internalises.

**Theorem A (`prefix_norm_le_gain`).**  For a `WalshArraySchedule plan A B d 0 N`
trajectory with the usual regime hypotheses (validity, count/gain/volume,
`‖initial‖ ≤ 2^(13k)`), every prefix satisfies
`‖recordArray (walshArrayRecords plan initial t)‖ ≤ G * ‖recordArray initial‖ + 1`
with `G := (A^B)^(d+1)`, the exact-prefix gain from `nestedInterval_bounds`
(at most `B` immediate actions per rank, each elementary action of norm
`≤ A`, each contracting child of norm `≤ 1`).  The EXACT prefix needs no
additive term (second clause); the `+1` absorbs the total rounding fault
`< 1/2^(50k) ≤ 1` from `nestedWalshArray_accuracy`.

**Theorem B (`fence_of_strengthened`).**  In the regime plus the scalar
hypotheses `C*G ≤ 2^(3k/4)` and `C ≤ 2^(k/2)` (both eventually TRUE in the
production regime: `C ≤ 2^(14·batch^6)` by Theorem C and `G ≤ 2^(k/2)` is
the named regime gain bound, while `14·batch^6 ≤ k/4` eventually, whence
`C*G ≤ 2^(3k/4)` eventually — `eventually_C_mul_G_le`), the strengthened
payload hypothesis `‖recordArray initial‖ ≤ 2^(12k)` implies the fence
`C * ‖recordArray (state t)‖ ≤ 2^(13k)` at every prefix `t ≤ N` (in
particular at every saved slice, by Theorem E).  The lossy `+1` in
Theorem A is absorbed because both summands are `≤ 2^(13k)/2` for `k ≥ 4`.

**Theorem C (`walshNumeratorCoeffBound_le_eventual`).**  Eventually
`walshNumeratorCoeffBound k ≤ 2^(k/2)`, in the stronger form
`C ≤ 2^(14·walshBatchWidth k^6)` eventually, from the definition
`(d+1)·2^d·d!·(1+|start|+d)^d` with `d = walshWindowDegree k ≤ batch^5`
(reproved: `walshWindowDegree_le_batch_pow_five`, the same chain as inside
`AdaptiveWalshHornerProduction.eventually_walshQueryCount_pow_windowDegree_le`,
whose degree bound is internal to its proof), `|start| ≤ batch^6`,
`d! ≤ d^d`, and `14·batch^6 ≤ k/2` eventually via
`walshBatchWidth_pow_fits 7`.  Also `C ≥ 2` for ALL `k`
(`walshNumeratorCoeffBound_ge_two`: `d = 4·radius ≥ 4`, so the `(d+1)`
factor is `≥ 5` and every other factor is `≥ 1`).

**Theorem D (boundary obstruction).**  The fence does NOT follow from
`‖payload‖ ≤ 2^(13k)` alone: at prefix `t = 0` the state IS the initial
bank (`walshArrayRecords plan initial 0 = initial` definitionally), and
the payload concentrated on one coordinate with
`‖recordArray payload‖ = 2^(13k)` (a single `digitRecord`) has
`C * ‖saved‖ = C·2^(13k) > 2^(13k)` since `C ≥ 2`.  So the unstrengthened
`2^(13k)` payload bound is insufficient by exactly the factor `C`, and
the `2^(12k)` strengthening of Theorem B is the sharp scale.

**Theorem E (`norm_recordArray_slice_le`).**  For any embedding
`e : α ↪ β`, `‖recordArray (fun a => full (e a))‖ ≤ ‖recordArray full‖`
(sub-sum of squares); in particular a fixed-index slice of a product bank
is bounded by the full bank.  Labelled reproof (the generic form sits in
`AdaptiveWalshEmissionError`, whose olean is absent from the root cache).

Imports are all present in `build/adaptive-lean-4.34.1/proof/`:
`AdaptiveWalshTrajectory`, `AdaptiveWalshArrayScanBridge`,
`AdaptiveWalshArrayExecution`, `AdaptivePrecisionSchedule`,
`AdaptiveWalshWidthBudget`, `AdaptiveWalshHornerProduction`,
`AdaptiveWalshHermite`, `AdaptiveWalshNodeInputConstruction`, upstream
`PrecisionGridDigits`.  `AdaptiveWalshEmissionError` is NOT importable
(no olean), so its two needed lemmas (`WalshArraySchedule.nestedInterval`,
`norm_comp_embedding_le_local`, `value_zero_local`) are reproved in §0/§1
under `_local`/fresh names, verbatim in structure.  `PrecisionGridDigits`
(and hence upstream `digitRecord`/`value_digit`) has no olean in the root
cache either, so §5.0 reproves `digitRecord`/`value_digit` verbatim from
the pinned source (labelled `_local`).
-/

namespace AdaptiveTape.FenceBound

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.IntegerMultiplication
open Filter

noncomputable section

set_option maxHeartbeats 4000000

/-! ## §0 Local labelled copies (EmissionError closure) -/

/-- Labelled copy of `IntervalBlocks.of_list_local` from
`AdaptiveWalshEmissionError` §5. -/
theorem IntervalBlocks.of_list_local {P : ℕ → ℕ → Prop} (s : ℕ) (ls : List ℕ)
    (h : ∀ i : Fin ls.length, P (s + (ls.take i.val).sum) (ls.get i)) :
    IntervalBlocks P s ls.sum ls.length := by
  induction ls generalizing s with
  | nil => exact .nil s
  | cons m tl ih =>
    have h0 : P s m := by simpa using h ⟨0, by simp⟩
    have htl : IntervalBlocks P (s + m) tl.sum tl.length := by
      apply ih (s + m)
      intro i
      have hi := h ⟨i.val + 1, by simp [i.isLt]⟩
      simpa [List.take_succ_cons, List.sum_cons, Nat.add_assoc] using hi
    simpa [List.sum_cons, List.length_cons] using IntervalBlocks.cons h0 htl

/-- Labelled copy of `WalshArraySchedule.nestedInterval_local` from
`AdaptiveWalshEmissionError` §5: a schedule certificate lifts to a
`NestedInterval` certificate for the exact operators. -/
theorem WalshArraySchedule.nestedInterval_local {ι : Type*} [Fintype ι]
    {plan : ℕ → ι → WalshArrayEntry ι} {A : ℝ} {B d start len : ℕ}
    (h : WalshArraySchedule plan A B d start len) :
    NestedInterval (fun t => walshArrayOperator (plan t)) A B d start len := by
  induction d generalizing start len with
  | zero =>
    obtain ⟨fits, stageNorm⟩ := h
    exact walshArrayNestedInterval_rankZero plan A B start len fits stageNorm
  | succ d ih =>
    obtain ⟨ls, rfl, fits, items⟩ := h
    refine ⟨ls.length, fits, IntervalBlocks.of_list_local start ls ?_⟩
    intro i
    rcases items i with hstep | ⟨hchild, hcontr⟩
    · exact Or.inl hstep
    · exact Or.inr ⟨ih hchild, hcontr⟩

/-- Zero record has zero value (verbatim
`AdaptiveWalshEmissionError.value_zero_local`). -/
theorem value_zero_local (k : ℕ) : FixedPoint.value k (0 : Record k) = 0 := by
  unfold FixedPoint.value Grid.meaning Grid.aspect Grid.toC Grid.lift
  simp

/-! ## §1 Theorem E: slice norm by sub-sum of squares -/

/-- Restricting a record bank along an embedding never increases the norm.
Labelled reproof of `AdaptiveWalshEmissionError.norm_comp_embedding_le_local`
in `recordArray` form. -/
theorem norm_recordArray_comp_embedding_le {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) {k : ℕ} (full : β → Record k) :
    ‖recordArray (fun a => full (e a))‖ ≤ ‖recordArray full‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hcoord : ∀ a : α, (recordArray (fun a => full (e a))).ofLp a =
      value k (full (e a)) := fun _ => rfl
  have hcoord' : ∀ b : β, (recordArray full).ofLp b = value k (full b) := fun _ => rfl
  simp_rw [hcoord, hcoord']
  have hsum : ∑ a : α, ‖value k (full (e a))‖ ^ 2 =
      ∑ b ∈ Finset.univ.map e, ‖value k (full b)‖ ^ 2 := by rw [Finset.sum_map]
  rw [hsum]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)

/-- The fixed-index embedding `α ↪ ι × α`, `a ↦ (i, a)`. -/
def sliceEmbedding {ι α : Type*} (i : ι) : α ↪ ι × α :=
  ⟨fun a => (i, a), fun _ _ h => by simpa using congrArg Prod.snd h⟩

/-- A fixed-index slice of a product bank is bounded by the full bank. -/
theorem norm_recordArray_slice_le {ι α : Type*} [Fintype ι] [Fintype α]
    {k : ℕ} (full : ι × α → Record k) (i : ι) :
    ‖recordArray (fun a => full (i, a))‖ ≤ ‖recordArray full‖ :=
  norm_recordArray_comp_embedding_le (sliceEmbedding i) full

#print axioms norm_recordArray_comp_embedding_le
#print axioms norm_recordArray_slice_le

/-! ## §2 Theorem A: sharpest true prefix bound (gain form) -/

/-- **Prefix bound.**  Every prefix of a scheduled trajectory is bounded by
the exact gain `G = (A^B)^(d+1)` times the initial norm, plus `1` for the
accumulated rounding fault; the exact prefix itself needs no additive term.
See the file header for why this gain form, and not the unitary
`‖v 0‖ + t·δ` form of `roundedLayerPrefix_bound`, is the sharpest true
statement for `walshArrayRecords` trajectories. -/
theorem prefix_norm_le_gain {m k N B d : ℕ} {A : ℝ}
    (hk : 1 ≤ k) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (plan : ℕ → Fin m → WalshArrayEntry (Fin m))
    (initial : Fin m → Record k)
    (hsched : WalshArraySchedule plan A B d 0 N)
    (countBound : ((B ^ (d + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k)
    (gainBound : (((A ^ B) ^ (d + 1)) ^ 2 : ℝ) ≤ (2 : ℝ) ^ k)
    (volume : (m : ℝ) ≤ (2 : ℝ) ^ (2 * k))
    (hinit : ‖recordArray initial‖ ≤ (2 : ℝ) ^ (13 * k))
    (valid : ∀ i < N, ∀ r, (plan i r).Valid) :
    (∀ t ≤ N, ‖recordArray (walshArrayRecords plan initial t)‖ ≤
      (A ^ B) ^ (d + 1) * ‖recordArray initial‖ + 1) ∧
    (∀ t ≤ N, ‖exactInterval (fun s => walshArrayOperator (plan s)) 0 t
      (recordArray initial)‖ ≤ (A ^ B) ^ (d + 1) * ‖recordArray initial‖) := by
  have hnest := WalshArraySchedule.nestedInterval_local hsched
  have hbounds := nestedInterval_bounds (op := fun t => walshArrayOperator (plan t)) hA hB hnest
  have hvol : (Fintype.card (Fin m) : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
    simpa [Fintype.card_fin] using volume
  have hexact : ∀ t ≤ N, ‖exactInterval (fun s => walshArrayOperator (plan s)) 0 t
      (recordArray initial)‖ ≤ (A ^ B) ^ (d + 1) * ‖recordArray initial‖ := by
    intro t ht
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (hbounds.2.1 t ht) (norm_nonneg _)
  have hacc := nestedWalshArray_accuracy plan N k initial hk hA hB hnest
    countBound gainBound hvol hinit valid
  have hfault1 : ∀ t ≤ N, ‖recordArray (walshArrayRecords plan initial t) -
      exactInterval (fun s => walshArrayOperator (plan s)) 0 t
        (recordArray initial)‖ ≤ 1 := by
    intro t ht
    refine ((hacc t ht).2.le).trans ?_
    exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  refine ⟨fun t ht => ?_, hexact⟩
  calc
    ‖recordArray (walshArrayRecords plan initial t)‖
        ≤ ‖recordArray (walshArrayRecords plan initial t) -
            exactInterval (fun s => walshArrayOperator (plan s)) 0 t
              (recordArray initial)‖ +
          ‖exactInterval (fun s => walshArrayOperator (plan s)) 0 t
            (recordArray initial)‖ := norm_le_norm_sub_add _ _
    _ ≤ 1 + (A ^ B) ^ (d + 1) * ‖recordArray initial‖ :=
        add_le_add (hfault1 t ht) (hexact t ht)
    _ = (A ^ B) ^ (d + 1) * ‖recordArray initial‖ + 1 := by ring

#print axioms prefix_norm_le_gain

/-! ## §3 Theorem C: the numerator coefficient bound is eventually small -/

/-- The batch width is at least `64`: `walshShiftCount k = (2^t)^(6t)` with
`t = walshShiftDegree k ≥ 1`, and the batch width is a multiple of it. -/
theorem batch_ge_64 (k : ℕ) : 64 ≤ walshBatchWidth k := by
  have ht : 1 ≤ walshShiftDegree k := by
    unfold walshShiftDegree walshQueryCount
    exact Nat.clog_pos (by decide) (by have := Nat.two_pow_pos (walshQueryExponent k); omega)
  have hshift : 64 ≤ walshShiftCount k := by
    unfold walshShiftCount walshShiftMoment
    calc
      (64 : ℕ) = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ (6 * walshShiftDegree k) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ (2 ^ walshShiftDegree k) ^ (6 * walshShiftDegree k) := by
        calc
          2 ^ (6 * walshShiftDegree k) = (2 ^ 1) ^ (6 * walshShiftDegree k) := by simp
          _ ≤ (2 ^ walshShiftDegree k) ^ (6 * walshShiftDegree k) :=
            Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) ht) _
  unfold walshBatchWidth
  exact hshift.trans (Nat.le_mul_of_pos_right _ (by positivity))

/-- Window degree bound, reproved from
`AdaptiveWalshHornerProduction.eventually_walshQueryCount_pow_windowDegree_le`'s
internal chain (unconditional per `k`): the degree is at most
`walshBatchWidth k ^ 5`. -/
theorem walshWindowDegree_le_batch_pow_five (k : ℕ) :
    walshWindowDegree k ≤ walshBatchWidth k ^ 5 := by
  have hQe : walshQueryCount k ≤ 2 ^ (walshQueryExponent k + 1) := by
    unfold walshQueryCount
    have h := Nat.one_le_two_pow (n := walshQueryExponent k)
    rw [pow_succ]
    omega
  have h2eB : 2 ^ (walshQueryExponent k + 1) ≤ walshBatchWidth k := by
    have hstep : 2 ^ (walshQueryExponent k + 1) ≤
        (2 ^ (walshQueryExponent k + 1)) ^ (6 * (walshQueryExponent k + 1)) := by
      conv_lhs => rw [← pow_one (2 ^ (walshQueryExponent k + 1))]
      exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by positivity)) (by omega)
    have hshiftEq : walshShiftCount k =
        (2 ^ (walshQueryExponent k + 1)) ^ (6 * (walshQueryExponent k + 1)) := by
      unfold walshShiftCount walshShiftMoment walshShiftDegree
      rw [walshQueryCount_clog]
    have hshiftLe : walshShiftCount k ≤ walshBatchWidth k := by
      unfold walshBatchWidth
      exact Nat.le_mul_of_pos_right _ (by positivity)
    rw [hshiftEq] at hshiftLe
    exact hstep.trans hshiftLe
  have hQB : walshQueryCount k ≤ walshBatchWidth k := hQe.trans h2eB
  have heB : walshQueryExponent k + 1 ≤ walshBatchWidth k :=
    (Nat.lt_two_pow_self (n := walshQueryExponent k + 1)).le.trans h2eB
  have hmom : walshShiftMoment k = 6 * (walshQueryExponent k + 1) := by
    unfold walshShiftMoment walshShiftDegree
    rw [walshQueryCount_clog]
  have hradius : walshWindowRadius k ≤
      walshBatchWidth k * (6 * (walshQueryExponent k + 1)) + 1 := by
    unfold walshWindowRadius
    rw [hmom]
    have h1 := Nat.sqrt_le_self (walshQueryCount k * (6 * (walshQueryExponent k + 1)))
    have hle : walshQueryCount k * (6 * (walshQueryExponent k + 1)) ≤
        walshBatchWidth k * (6 * (walshQueryExponent k + 1)) :=
      Nat.mul_le_mul_right _ hQB
    have hsqrtmono := Nat.sqrt_le_sqrt hle
    omega
  have hB4 : 4 ≤ walshBatchWidth k := by
    have he1 : 1 ≤ walshQueryExponent k := Nat.one_le_two_pow
    exact (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ walshQueryExponent k + 1)).trans h2eB
  have hB1 : 1 ≤ walshBatchWidth k := by omega
  have hrad2 : walshWindowRadius k ≤ 6 * walshBatchWidth k ^ 2 + 1 := by
    refine hradius.trans ?_
    have hmul : walshBatchWidth k * (6 * (walshQueryExponent k + 1)) ≤
        walshBatchWidth k * (6 * walshBatchWidth k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 6 heB)
    have hsq : walshBatchWidth k * (6 * walshBatchWidth k) =
        6 * walshBatchWidth k ^ 2 := by ring
    omega
  unfold walshWindowDegree
  calc
    4 * walshWindowRadius k ≤ 4 * (6 * walshBatchWidth k ^ 2 + 1) :=
      Nat.mul_le_mul_left 4 hrad2
    _ ≤ 28 * walshBatchWidth k ^ 2 := by
      have hsq1 : 1 ≤ walshBatchWidth k ^ 2 := Nat.one_le_pow 2 _ hB1
      omega
    _ ≤ walshBatchWidth k ^ 2 * walshBatchWidth k ^ 3 := by
      have h28 : (28 : ℕ) ≤ walshBatchWidth k ^ 3 :=
        (by decide : (28 : ℕ) ≤ 4 ^ 3).trans (Nat.pow_le_pow_left hB4 3)
      calc
        28 * walshBatchWidth k ^ 2 ≤ walshBatchWidth k ^ 3 * walshBatchWidth k ^ 2 :=
          Nat.mul_le_mul_right _ h28
        _ = walshBatchWidth k ^ 2 * walshBatchWidth k ^ 3 := by ring
    _ = walshBatchWidth k ^ 5 := by rw [← pow_add]

/-- The window start is at most `batch^6` in absolute value: it is
    `Q/2 - 2·radius` with `Q ≤ batch` and `radius ≤ degree ≤ batch^5`. -/
  theorem walshWindowStart_abs_le (k : ℕ) :
    |(walshWindowStart k : ℚ)| ≤ (walshBatchWidth k ^ 6 : ℕ) := by
  have hB : 2 ≤ walshBatchWidth k := by have := batch_ge_64 k; omega
  have hB1 : 1 ≤ walshBatchWidth k := by omega
  have hQB : walshQueryCount k ≤ walshBatchWidth k := by
    have hQe : walshQueryCount k ≤ 2 ^ (walshQueryExponent k + 1) := by
      unfold walshQueryCount
      have h := Nat.one_le_two_pow (n := walshQueryExponent k)
      rw [pow_succ]
      omega
    have h2eB : 2 ^ (walshQueryExponent k + 1) ≤ walshBatchWidth k := by
      have hstep : 2 ^ (walshQueryExponent k + 1) ≤
          (2 ^ (walshQueryExponent k + 1)) ^ (6 * (walshQueryExponent k + 1)) := by
        conv_lhs => rw [← pow_one (2 ^ (walshQueryExponent k + 1))]
        exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by positivity)) (by omega)
      have hshiftEq : walshShiftCount k =
          (2 ^ (walshQueryExponent k + 1)) ^ (6 * (walshQueryExponent k + 1)) := by
        unfold walshShiftCount walshShiftMoment walshShiftDegree
        rw [walshQueryCount_clog]
      have hshiftLe : walshShiftCount k ≤ walshBatchWidth k := by
        unfold walshBatchWidth
        exact Nat.le_mul_of_pos_right _ (by positivity)
      rw [hshiftEq] at hshiftLe
      exact hstep.trans hshiftLe
    exact hQe.trans h2eB
  have hdeg := walshWindowDegree_le_batch_pow_five k
  have hrad : walshWindowRadius k ≤ walshBatchWidth k ^ 5 := by
    have hle : walshWindowRadius k ≤ walshWindowDegree k := by
      unfold walshWindowDegree; omega
    exact hle.trans hdeg
  have hnat : |walshWindowStart k| ≤ (walshBatchWidth k ^ 6 : ℤ) := by
    have h1 : (walshQueryCount k / 2 : ℕ) ≤ walshBatchWidth k ^ 5 := by
      calc
        walshQueryCount k / 2 ≤ walshQueryCount k := Nat.div_le_self _ _
        _ ≤ walshBatchWidth k := hQB
        _ ≤ walshBatchWidth k ^ 5 := Nat.le_self_pow (by decide) _
    have h2 : 2 * walshWindowRadius k + walshBatchWidth k ^ 5 ≤
        walshBatchWidth k ^ 6 := by
      have h2a : 2 * walshWindowRadius k ≤ 2 * walshBatchWidth k ^ 5 :=
        Nat.mul_le_mul_left 2 hrad
      have h6 : walshBatchWidth k ^ 6 =
          walshBatchWidth k * walshBatchWidth k ^ 5 := by rw [← pow_succ']
      have h2b : 3 * walshBatchWidth k ^ 5 ≤ walshBatchWidth k ^ 6 := by
        rw [h6]
        exact Nat.mul_le_mul_right _ (by have := batch_ge_64 k; omega)
      omega
    have hsum : (walshQueryCount k / 2 : ℕ) + 2 * walshWindowRadius k ≤
        walshBatchWidth k ^ 6 := by omega
    unfold walshWindowStart
    refine (abs_sub _ _).trans ?_
    have e1 : |(((walshQueryCount k / 2 : ℕ)) : ℤ)| =
        ((walshQueryCount k / 2 : ℕ) : ℤ) := abs_of_nonneg (by positivity)
    have e2 : |(2 * (walshWindowRadius k : ℤ))| = ((2 * walshWindowRadius k : ℕ) : ℤ) := by
      rw [abs_of_nonneg (by positivity)]
      push_cast
      ring
    rw [e1, e2]
    exact_mod_cast hsum
  have hcast : ((|walshWindowStart k| : ℤ) : ℚ) = |(walshWindowStart k : ℚ)| :=
    Int.cast_abs ..
  rw [← hcast]
  exact_mod_cast hnat

/-- **Strong scalar bound.**  Eventually
    `walshNumeratorCoeffBound k ≤ 2^(14 · batch^6)`, hence eventually
    `≤ 2^(k/2)`.  The exponent `14·batch^6` is what the factor-by-factor bound
    of the definition gives: `(d+1) ≤ batch^6`, `2^d ≤ batch^(batch^5)`,
    `d! ≤ batch^(5·batch^5)`, base `≤ batch^7` raised to `d ≤ batch^5`. -/
    theorem walshNumeratorCoeffBound_le_eventual :
        ∀ᶠ k : ℕ in atTop,
          SharedExecution.walshNumeratorCoeffBound k ≤
            (2 : ℝ) ^ (14 * walshBatchWidth k ^ 6) ∧
          SharedExecution.walshNumeratorCoeffBound k ≤ (2 : ℝ) ^ (k / 2) := by
      have hfit : ∀ᶠ k : ℕ in atTop,
          14 * walshBatchWidth k ^ 6 ≤ k / 2 := by
        filter_upwards [walshBatchWidth_pow_fits 7, eventually_ge_atTop (2 ^ 27)] with k hk hkbig
        have hlog : 27 ≤ Nat.log 2 k := by
          have h1 : Nat.log 2 (2 ^ 27) = 27 := by
            rw [Nat.log_pow (by decide : 1 < 2)]
          have h2 : Nat.log 2 (2 ^ 27) ≤ Nat.log 2 k := Nat.log_mono_right hkbig
          omega
        have hB1 : 1 ≤ walshBatchWidth k := walshBatchWidth_pos k
        have hpow : walshBatchWidth k ^ 6 ≤ walshBatchWidth k ^ 7 :=
          Nat.pow_le_pow_right hB1 (by decide)
        calc
          14 * walshBatchWidth k ^ 6 ≤ (Nat.log 2 k + 1) * walshBatchWidth k ^ 7 :=
            Nat.mul_le_mul (by omega) hpow
          _ ≤ k / 2 := hk
      filter_upwards [hfit] with k hk
      set d := walshWindowDegree k with hddef
      set Bw := walshBatchWidth k with hBwdef
      have hB2 : 2 ≤ Bw := by have := batch_ge_64 k; omega
      have hB1 : 1 ≤ Bw := by omega
      have hd5 : d ≤ Bw ^ 5 := walshWindowDegree_le_batch_pow_five k
      have hstart : |(walshWindowStart k : ℚ)| ≤ (Bw ^ 6 : ℕ) := walshWindowStart_abs_le k
      -- Factor bounds in ℚ.
      have hf1 : ((d + 1 : ℕ) : ℚ) ≤ ((Bw ^ 6 : ℕ) : ℚ) := by
        have h1 : d + 1 ≤ Bw ^ 6 := by
          have h2 : (1 : ℕ) ≤ Bw ^ 5 := Nat.one_le_pow 5 _ hB1
          have h4 : Bw ^ 5 + Bw ^ 5 ≤ Bw ^ 6 := by
            have h6 : Bw ^ 6 = Bw * Bw ^ 5 := by rw [← pow_succ']
            rw [h6]
            calc
              Bw ^ 5 + Bw ^ 5 = 2 * Bw ^ 5 := by ring
              _ ≤ Bw * Bw ^ 5 := Nat.mul_le_mul_right _ hB2
          have h5 : d + 1 ≤ Bw ^ 5 + Bw ^ 5 := by omega
          exact h5.trans h4
        exact_mod_cast h1
      have hf2 : (2 : ℚ) ^ d ≤ (Bw : ℚ) ^ (Bw ^ 5) := by
        have h2Bw : (2 : ℚ) ≤ (Bw : ℚ) := by exact_mod_cast hB2
        refine (pow_le_pow_left₀ (by norm_num) h2Bw d).trans ?_
        exact pow_le_pow_right₀ (by exact_mod_cast hB1) hd5
      have hf3 : ((d.factorial : ℕ) : ℚ) ≤ (Bw : ℚ) ^ (5 * Bw ^ 5) := by
        have hfact : d.factorial ≤ d ^ d := Nat.factorial_le_pow d
        have h1 : (d ^ d : ℚ) ≤ (Bw : ℚ) ^ (5 * Bw ^ 5) := by
          have h2 : (d : ℚ) ≤ (Bw : ℚ) ^ 5 := by
            have hcast : (d : ℚ) ≤ ((Bw ^ 5 : ℕ) : ℚ) := by exact_mod_cast hd5
            push_cast at hcast
            exact hcast
          have h3 : (d : ℚ) ^ d ≤ ((Bw : ℚ) ^ 5) ^ d :=
            pow_le_pow_left₀ (by positivity) h2 d
          refine h3.trans ?_
          rw [← pow_mul]
          exact pow_le_pow_right₀ (by exact_mod_cast hB1) (by
            exact Nat.mul_le_mul_left 5 hd5)
        have hfactq : ((d.factorial : ℕ) : ℚ) ≤ ((d ^ d : ℕ) : ℚ) := by
          exact_mod_cast hfact
        refine hfactq.trans ?_
        push_cast
        exact h1
      have hbase : (1 : ℚ) + |(walshWindowStart k : ℚ)| + (d : ℚ) ≤ (Bw : ℚ) ^ 7 := by
        have hs : |(walshWindowStart k : ℚ)| ≤ (Bw : ℚ) ^ 6 := by
          refine hstart.trans ?_
          push_cast
          exact le_rfl
        have hdd : (d : ℚ) ≤ (Bw : ℚ) ^ 6 := by
          have hd5q : (d : ℚ) ≤ (Bw : ℚ) ^ 5 := by exact_mod_cast hd5
          refine hd5q.trans ?_
          exact pow_le_pow_right₀ (by exact_mod_cast hB1) (by decide)
        have hone : (1 : ℚ) ≤ (Bw : ℚ) ^ 6 := by
          have h1Bw : (1 : ℚ) ≤ (Bw : ℚ) := by exact_mod_cast hB1
          exact one_le_pow₀ h1Bw
        have hB3 : (3 : ℚ) ≤ Bw := by
          have h3n : 3 ≤ Bw := by have := batch_ge_64 k; omega
          exact_mod_cast h3n
        calc
          1 + |(walshWindowStart k : ℚ)| + (d : ℚ)
              ≤ (Bw : ℚ) ^ 6 + (Bw : ℚ) ^ 6 + (Bw : ℚ) ^ 6 := by
            exact add_le_add (add_le_add hone hs) hdd
          _ = 3 * (Bw : ℚ) ^ 6 := by ring
          _ ≤ (Bw : ℚ) * (Bw : ℚ) ^ 6 :=
              mul_le_mul_of_nonneg_right hB3 (by positivity)
          _ = (Bw : ℚ) ^ 7 := (pow_succ' _ _).symm
      have hf4 : (1 + |(walshWindowStart k : ℚ)| + (d : ℚ)) ^ d ≤
          (Bw : ℚ) ^ (7 * Bw ^ 5) := by
        have hbase0 : (0 : ℚ) ≤ 1 + |(walshWindowStart k : ℚ)| + (d : ℚ) := by positivity
        refine (pow_le_pow_left₀ hbase0 hbase d).trans ?_
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by exact_mod_cast hB1) (by exact Nat.mul_le_mul_left 7 hd5)
      have hprod : (((d + 1 : ℕ) : ℚ) * (2 : ℚ) ^ d * ((d.factorial : ℕ) : ℚ) *
          (1 + |(walshWindowStart k : ℚ)| + (d : ℚ)) ^ d) ≤
          (Bw : ℚ) ^ (14 * Bw ^ 5) := by
        have h6 : (6 : ℕ) ≤ Bw ^ 5 := by
          calc
            (6 : ℕ) ≤ 2 ^ 5 := by norm_num
            _ ≤ Bw ^ 5 := Nat.pow_le_pow_left hB2 5
        have hf1' : ((d + 1 : ℕ) : ℚ) ≤ (Bw : ℚ) ^ 6 := by
          refine hf1.trans ?_
          push_cast
          exact le_rfl
        have hexp : (Bw : ℚ) ^ 6 * (Bw : ℚ) ^ (Bw ^ 5) * (Bw : ℚ) ^ (5 * Bw ^ 5) *
            (Bw : ℚ) ^ (7 * Bw ^ 5) = (Bw : ℚ) ^ (13 * Bw ^ 5 + 6) := by
          rw [← pow_add, ← pow_add, ← pow_add]
          congr 1
          ring
        refine (mul_le_mul (mul_le_mul (mul_le_mul hf1' hf2 (by positivity) (by positivity))
          hf3 (by positivity) (by positivity)) hf4 (by positivity) (by positivity)).trans ?_
        rw [hexp]
        refine pow_le_pow_right₀ (by exact_mod_cast hB1) ?_
        have h6' : 6 ≤ Bw ^ 5 := h6
        omega
      have hCq : (((d + 1 : ℕ) : ℚ) * (2 : ℚ) ^ d * ((d.factorial : ℕ) : ℚ) *
          (1 + |(walshWindowStart k : ℚ)| + (d : ℚ)) ^ d) ≤
          (2 : ℚ) ^ (14 * Bw ^ 6) := by
        have h2B : (Bw : ℚ) ≤ (2 : ℚ) ^ Bw := by
          exact_mod_cast (Nat.lt_two_pow_self (n := Bw)).le
        refine hprod.trans ?_
        calc
          (Bw : ℚ) ^ (14 * Bw ^ 5) ≤ ((2 : ℚ) ^ Bw) ^ (14 * Bw ^ 5) :=
            pow_le_pow_left₀ (by positivity) h2B _
          _ = (2 : ℚ) ^ (14 * Bw ^ 6) := by
            rw [← pow_mul]
            congr 1
            ring
      have hCR : SharedExecution.walshNumeratorCoeffBound k ≤ (2 : ℝ) ^ (14 * Bw ^ 6) := by
        unfold SharedExecution.walshNumeratorCoeffBound
        rw [← hddef]
        exact_mod_cast hCq
      refine ⟨hCR, hCR.trans ?_⟩
      exact pow_le_pow_right₀ (by norm_num) hk

    /-- Corollary: eventually `C ≤ 2^(k/2)`. -/
    theorem walshNumeratorCoeffBound_le_khalf_eventual :
        ∀ᶠ k : ℕ in atTop,
          SharedExecution.walshNumeratorCoeffBound k ≤ (2 : ℝ) ^ (k / 2) := by
      filter_upwards [walshNumeratorCoeffBound_le_eventual] with k hk
      exact hk.2

    /-- `C ≥ 2` for every `k`: `d = walshWindowDegree k = 4·radius ≥ 4`, so the
    `(d+1)` factor is `≥ 5` and `2^d`, `d!`, and the base power are all `≥ 1`. -/
    theorem walshNumeratorCoeffBound_ge_two (k : ℕ) :
        2 ≤ SharedExecution.walshNumeratorCoeffBound k := by
      set d := walshWindowDegree k with hddef
      have hd4 : 4 ≤ d := by
        rw [hddef, walshWindowDegree]
        have : 1 ≤ walshWindowRadius k := by unfold walshWindowRadius; omega
        omega
      have h1 : (5 : ℚ) ≤ ((d + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 5 ≤ d + 1)
      have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ d := one_le_pow₀ (by norm_num)
      have h3 : (1 : ℚ) ≤ ((d.factorial : ℕ) : ℚ) := by
        exact_mod_cast Nat.factorial_pos d
      have h4 : (1 : ℚ) ≤ (1 + |(walshWindowStart k : ℚ)| + (d : ℚ)) ^ d := by
        refine one_le_pow₀ ?_
        have : (0 : ℚ) ≤ |(walshWindowStart k : ℚ)| := abs_nonneg _
        have hd0 : (0 : ℚ) ≤ d := by positivity
        linarith
      have hprod : (5 : ℚ) ≤ ((d + 1 : ℕ) : ℚ) * (2 : ℚ) ^ d * ((d.factorial : ℕ) : ℚ) *
          (1 + |(walshWindowStart k : ℚ)| + (d : ℚ)) ^ d := by
        calc
          (5 : ℚ) = 5 * 1 * 1 * 1 := by norm_num
          _ ≤ ((d + 1 : ℕ) : ℚ) * (2 : ℚ) ^ d * ((d.factorial : ℕ) : ℚ) *
              (1 + |(walshWindowStart k : ℚ)| + (d : ℚ)) ^ d := by
            apply mul_le_mul _ h4 (by norm_num) (by positivity)
            apply mul_le_mul _ h3 (by norm_num) (by positivity)
            exact mul_le_mul h1 h2 (by norm_num) (by positivity)
      unfold SharedExecution.walshNumeratorCoeffBound
      rw [← hddef]
      have hprodR : (5 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * ((d.factorial : ℕ) : ℝ) *
          (1 + |(walshWindowStart k : ℝ)| + (d : ℝ)) ^ d := by
        exact_mod_cast hprod
      refine (by norm_num : (2 : ℝ) ≤ 5).trans ?_
      refine hprodR.trans_eq ?_
      push_cast
      ring_nf

    #print axioms walshNumeratorCoeffBound_le_eventual
    #print axioms walshNumeratorCoeffBound_ge_two

    /-! ## §4 Theorem B: strengthened payload bound implies the fence -/

    /-- Eventually `C * G ≤ 2^(3k/4)` whenever the gain satisfies the named
    regime bound `G ≤ 2^(k/2)`: from the strong scalar bound
    `C ≤ 2^(14·batch^6)` and `14·batch^6 ≤ k/4` eventually (via
    `walshBatchWidth_pow_fits 7` with `Nat.log 2 k ≥ 27`). -/
    theorem eventually_C_mul_G_le :
        ∀ᶠ k : ℕ in atTop, ∀ G : ℝ, 0 ≤ G → G ≤ (2 : ℝ) ^ (k / 2) →
          SharedExecution.walshNumeratorCoeffBound k * G ≤ (2 : ℝ) ^ (3 * k / 4) := by
      have h14 : ∀ᶠ k : ℕ in atTop, 14 * walshBatchWidth k ^ 6 ≤ k / 4 := by
        filter_upwards [walshBatchWidth_pow_fits 7, eventually_ge_atTop (2 ^ 27)] with k hk hkbig
        have hlog : 27 ≤ Nat.log 2 k := by
          have h1 : Nat.log 2 (2 ^ 27) = 27 := by rw [Nat.log_pow (by decide : 1 < 2)]
          have h2 : Nat.log 2 (2 ^ 27) ≤ Nat.log 2 k := Nat.log_mono_right hkbig
          omega
        have hB1 : 1 ≤ walshBatchWidth k := walshBatchWidth_pos k
        have hpow : walshBatchWidth k ^ 6 ≤ walshBatchWidth k ^ 7 :=
          Nat.pow_le_pow_right hB1 (by decide)
        have h28 : 28 ≤ Nat.log 2 k + 1 := by omega
        have h1 : 28 * walshBatchWidth k ^ 6 ≤ (Nat.log 2 k + 1) * walshBatchWidth k ^ 7 :=
          Nat.mul_le_mul h28 hpow
        have h2 : (Nat.log 2 k + 1) * walshBatchWidth k ^ 7 ≤ k / 2 := hk
        have h3 : 28 * walshBatchWidth k ^ 6 ≤ k / 2 := h1.trans h2
        omega
      filter_upwards [walshNumeratorCoeffBound_le_eventual, h14] with k hkC hk14 G hG0 hG
      obtain ⟨hCstrong, -⟩ := hkC
      have hC0 : 0 ≤ SharedExecution.walshNumeratorCoeffBound k := by
        unfold SharedExecution.walshNumeratorCoeffBound; positivity
      calc
        SharedExecution.walshNumeratorCoeffBound k * G
            ≤ (2 : ℝ) ^ (14 * walshBatchWidth k ^ 6) * (2 : ℝ) ^ (k / 2) :=
          mul_le_mul hCstrong hG hG0 (by positivity)
        _ = (2 : ℝ) ^ (14 * walshBatchWidth k ^ 6 + k / 2) := by rw [← pow_add]
        _ ≤ (2 : ℝ) ^ (3 * k / 4) := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          omega

    /-- **Strengthened fence.**  In the Theorem A regime, with the named scalar
    hypotheses `C*G ≤ 2^(3k/4)` (eventually discharged by
    `eventually_C_mul_G_le` under the regime gain bound `G ≤ 2^(k/2)`) and
    `C ≤ 2^(k/2)`, the payload bound `‖recordArray initial‖ ≤ 2^(12k)` implies
    `C * ‖recordArray (state t)‖ ≤ 2^(13k)` for every prefix `t ≤ N` — in
    particular at every saved slice (Theorem E).  Both summands of
    `C*(G·X + 1) ≤ C·G·X + C` are `≤ 2^(13k)/2` for `k ≥ 4`. -/
    theorem fence_of_strengthened {m k N B d : ℕ} {A : ℝ}
        (hk : 4 ≤ k) (hA : 1 ≤ A) (hB : 1 ≤ B)
        (plan : ℕ → Fin m → WalshArrayEntry (Fin m))
        (initial : Fin m → Record k)
        (hsched : WalshArraySchedule plan A B d 0 N)
        (countBound : ((B ^ (d + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k)
        (gainBound : (((A ^ B) ^ (d + 1)) ^ 2 : ℝ) ≤ (2 : ℝ) ^ k)
        (volume : (m : ℝ) ≤ (2 : ℝ) ^ (2 * k))
        (hinit : ‖recordArray initial‖ ≤ (2 : ℝ) ^ (12 * k))
        (valid : ∀ i < N, ∀ r, (plan i r).Valid)
        (hCG : SharedExecution.walshNumeratorCoeffBound k * (A ^ B) ^ (d + 1) ≤
          (2 : ℝ) ^ (3 * k / 4))
        (hC : SharedExecution.walshNumeratorCoeffBound k ≤ (2 : ℝ) ^ (k / 2)) :
        ∀ t ≤ N, SharedExecution.walshNumeratorCoeffBound k *
          ‖recordArray (walshArrayRecords plan initial t)‖ ≤ (2 : ℝ) ^ (13 * k) := by
      have hC0 : 0 ≤ SharedExecution.walshNumeratorCoeffBound k := by
        unfold SharedExecution.walshNumeratorCoeffBound; positivity
      have hinit13 : ‖recordArray initial‖ ≤ (2 : ℝ) ^ (13 * k) :=
        hinit.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      have hpre := (prefix_norm_le_gain (by omega) hA hB plan initial hsched
        countBound gainBound volume hinit13 valid).1
      have hhalf : (2 : ℝ) ^ (13 * k) / 2 ≤ (2 : ℝ) ^ (13 * k) / 2 := le_rfl
      have hCGX : SharedExecution.walshNumeratorCoeffBound k * (A ^ B) ^ (d + 1) *
          ‖recordArray initial‖ ≤ (2 : ℝ) ^ (13 * k) / 2 := by
        have hnn : (0 : ℝ) ≤ ‖recordArray initial‖ := norm_nonneg _
        calc
          SharedExecution.walshNumeratorCoeffBound k * (A ^ B) ^ (d + 1) *
              ‖recordArray initial‖
              ≤ (2 : ℝ) ^ (3 * k / 4) * ‖recordArray initial‖ :=
            mul_le_mul_of_nonneg_right hCG hnn
          _ ≤ (2 : ℝ) ^ (3 * k / 4) * (2 : ℝ) ^ (12 * k) :=
            mul_le_mul_of_nonneg_left hinit (by positivity)
          _ = (2 : ℝ) ^ (3 * k / 4 + 12 * k) := by rw [← pow_add]
          _ ≤ (2 : ℝ) ^ (13 * k) / 2 := by
            have heq : (2 : ℝ) ^ (13 * k) / 2 = (2 : ℝ) ^ (13 * k - 1) := by
              conv_lhs => rw [show (13 * k) = (13 * k - 1) + 1 by omega, pow_succ]
              ring
            rw [heq]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hCsmall : SharedExecution.walshNumeratorCoeffBound k ≤ (2 : ℝ) ^ (13 * k) / 2 := by
        have heq : (2 : ℝ) ^ (13 * k) / 2 = (2 : ℝ) ^ (13 * k - 1) := by
          conv_lhs => rw [show (13 * k) = (13 * k - 1) + 1 by omega, pow_succ]
          ring
        refine hC.trans ?_
        rw [heq]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      intro t ht
      have hG0 : (0 : ℝ) ≤ (A ^ B) ^ (d + 1) := by positivity
      calc
        SharedExecution.walshNumeratorCoeffBound k *
            ‖recordArray (walshArrayRecords plan initial t)‖
            ≤ SharedExecution.walshNumeratorCoeffBound k *
              ((A ^ B) ^ (d + 1) * ‖recordArray initial‖ + 1) :=
          mul_le_mul_of_nonneg_left (hpre t ht) hC0
        _ = SharedExecution.walshNumeratorCoeffBound k * (A ^ B) ^ (d + 1) *
              ‖recordArray initial‖ + SharedExecution.walshNumeratorCoeffBound k := by ring
        _ ≤ (2 : ℝ) ^ (13 * k) / 2 + (2 : ℝ) ^ (13 * k) / 2 := add_le_add hCGX hCsmall
        _ = (2 : ℝ) ^ (13 * k) := by ring

    /-- Eventual form of the strengthened fence: there is a cutoff above which
    the regime gain bound `G ≤ 2^(k/2)` (named) gives `C*G ≤ 2^(3k/4)` and
    `C ≤ 2^(k/2)`, so `‖payload‖ ≤ 2^(12k)` implies the fence at every prefix. -/
    theorem fence_of_strengthened_eventual :
        ∃ cutoff : ℕ, ∀ k ≥ cutoff, ∀ {m N B d : ℕ} {A : ℝ},
          1 ≤ A → 1 ≤ B →
          ∀ (plan : ℕ → Fin m → WalshArrayEntry (Fin m)) (initial : Fin m → Record k),
          WalshArraySchedule plan A B d 0 N →
          ((B ^ (d + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k →
          (((A ^ B) ^ (d + 1)) ^ 2 : ℝ) ≤ (2 : ℝ) ^ k →
          (A ^ B) ^ (d + 1) ≤ (2 : ℝ) ^ (k / 2) →
          (m : ℝ) ≤ (2 : ℝ) ^ (2 * k) →
          ‖recordArray initial‖ ≤ (2 : ℝ) ^ (12 * k) →
          (∀ i < N, ∀ r, (plan i r).Valid) →
          ∀ t ≤ N, SharedExecution.walshNumeratorCoeffBound k *
            ‖recordArray (walshArrayRecords plan initial t)‖ ≤ (2 : ℝ) ^ (13 * k) := by
      obtain ⟨cut1, hcut1⟩ := Filter.eventually_atTop.mp eventually_C_mul_G_le
      obtain ⟨cut2, hcut2⟩ := Filter.eventually_atTop.mp walshNumeratorCoeffBound_le_eventual
      refine ⟨max (max cut1 cut2) 4, ?_⟩
      intro k hk m N B d A hA hB plan initial hsched countBound gainBound hGle volume hinit valid t ht
      have hk4 : 4 ≤ k := (le_max_right _ _).trans hk
      have hk1 : k ≥ cut1 := (le_max_of_le_left (le_max_left _ _)).trans hk
      have hk2 : k ≥ cut2 := (le_max_of_le_left (le_max_right _ _)).trans hk
      have hCG := hcut1 k hk1 ((A ^ B) ^ (d + 1)) (by positivity) hGle
      exact fence_of_strengthened hk4 hA hB plan initial hsched countBound gainBound
        volume hinit valid hCG (hcut2 k hk2).2 t ht

    #print axioms fence_of_strengthened
    #print axioms fence_of_strengthened_eventual

    /-! ## §5 Theorem D: boundary obstruction at `t = 0` -/

    /-! ### §5.0 Labelled copy of `digitRecord`/`value_digit`

    Verbatim from pinned upstream `PrecisionGridDigits.lean:14-38` (no olean in
    the root cache; `PrecisionGrid` IS available). -/

    /-- Nonnegative radix digit with the binary point shifted by the fractional width. -/
    def digitRecord_local (k n : ℕ) : Record k :=
      Grid.wrapMap (componentBits k) ⟨(n * 2 ^ fractionBits k : ℕ), 0⟩

    private theorem scaled_digit_lt_local {k n : ℕ} (h : n ≤ 2 ^ (13 * k)) :
        n * 2 ^ fractionBits k < 2 ^ componentBits k := by
      calc
        _ ≤ 2 ^ (13 * k) * 2 ^ fractionBits k := Nat.mul_le_mul_right _ h
        _ < _ := by
          rw [← pow_add]
          apply Nat.pow_lt_pow_right (by decide)
          unfold fractionBits componentBits
          omega

    theorem value_digit_local {k n : ℕ} (h : n ≤ 2 ^ (13 * k)) :
        value k (digitRecord_local k n) = (n : ℂ) := by
      let a : Grid.Cell := ⟨(n * 2 ^ fractionBits k : ℕ), 0⟩
      have ha : Grid.focus (componentBits k) a := by
        change |((n * 2 ^ fractionBits k : ℕ) : ℤ)| < (2 : ℤ) ^ _ ∧ |(0 : ℤ)| < 2 ^ _
        rw [Int.abs_natCast, abs_zero]
        exact ⟨by exact_mod_cast scaled_digit_lt_local h, by positivity⟩
      change Grid.toC (Grid.aspect (Grid.wrapMap _ a)) / _ = _
      rw [Grid.recovers _ ha]
      simp [a, Grid.toC]

/-- The payload concentrated on coordinate `0` with value `2^(13k)`: its
`recordArray` norm is exactly `2^(13k)`. -/
theorem obstruction_payload_norm (k : ℕ) :
    ‖recordArray (ι := Fin (2 ^ k))
      (fun j => if j = ⟨0, Nat.two_pow_pos k⟩ then digitRecord_local k (2 ^ (13 * k)) else 0)‖ =
      (2 : ℝ) ^ (13 * k) := by
  have hcoord : ∀ j : Fin (2 ^ k),
      (recordArray (ι := Fin (2 ^ k))
        (fun j => if j = ⟨0, Nat.two_pow_pos k⟩ then digitRecord_local k (2 ^ (13 * k)) else 0)) j =
      if j = ⟨0, Nat.two_pow_pos k⟩ then ((2 ^ (13 * k) : ℕ) : ℂ) else 0 := by
    intro j
    by_cases hj : j = ⟨0, Nat.two_pow_pos k⟩
    · subst hj
      show value k (digitRecord_local k (2 ^ (13 * k))) = _
      rw [value_digit_local le_rfl]
      simp
    · show value k (if j = ⟨0, Nat.two_pow_pos k⟩ then digitRecord_local k (2 ^ (13 * k)) else 0) = _
      rw [if_neg hj, value_zero_local, if_neg hj]
  have hsq : ‖recordArray (ι := Fin (2 ^ k))
      (fun j => if j = ⟨0, Nat.two_pow_pos k⟩ then digitRecord_local k (2 ^ (13 * k)) else 0)‖ ^ 2 =
      ((2 : ℝ) ^ (13 * k)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hval : ∀ j : Fin (2 ^ k),
        ‖(recordArray (ι := Fin (2 ^ k))
          (fun j => if j = ⟨0, Nat.two_pow_pos k⟩ then digitRecord_local k (2 ^ (13 * k)) else 0)) j‖ ^ 2 =
        if j = ⟨0, Nat.two_pow_pos k⟩ then ((2 : ℝ) ^ (13 * k)) ^ 2 else 0 := by
      intro j
      rw [hcoord j]
      by_cases hj : j = ⟨0, Nat.two_pow_pos k⟩
      · rw [if_pos hj, if_pos hj]
        simp
      · rw [if_neg hj, if_neg hj]
        simp
    simp_rw [hval]
    rw [Finset.sum_eq_single ⟨0, Nat.two_pow_pos k⟩]
    · simp
    · intro j _ hj
      rw [if_neg hj]
    · simp
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Boundary obstruction.**  The unstrengthened payload bound
`‖recordArray payload‖ ≤ 2^(13k)` does NOT imply the fence: at prefix
`t = 0` the saved state is the initial bank itself, and for the
concentrated payload above (norm exactly `2^(13k)`),
`C * ‖recordArray (state 0)‖ = C·2^(13k) > 2^(13k)` for every plan,
since `C ≥ 2` (`walshNumeratorCoeffBound_ge_two`). -/
theorem fence_obstruction_at_zero (k : ℕ)
    (plan : ℕ → Fin (2 ^ k) → WalshArrayEntry (Fin (2 ^ k))) :
    ¬ SharedExecution.walshNumeratorCoeffBound k *
      ‖recordArray (walshArrayRecords plan
        (fun j => if j = ⟨0, Nat.two_pow_pos k⟩ then digitRecord_local k (2 ^ (13 * k)) else 0) 0)‖ ≤
      (2 : ℝ) ^ (13 * k) := by
  have hnorm := obstruction_payload_norm k
  have hC2 := walshNumeratorCoeffBound_ge_two k
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (13 * k) := by positivity
  intro hle
  change SharedExecution.walshNumeratorCoeffBound k * _ ≤ _ at hle
  rw [show walshArrayRecords plan
      (fun j => if j = ⟨0, Nat.two_pow_pos k⟩ then digitRecord_local k (2 ^ (13 * k)) else 0) 0 =
      (fun j => if j = ⟨0, Nat.two_pow_pos k⟩ then digitRecord_local k (2 ^ (13 * k)) else 0) from rfl,
    hnorm] at hle
  have h2 : (2 : ℝ) * (2 : ℝ) ^ (13 * k) ≤
      SharedExecution.walshNumeratorCoeffBound k * (2 : ℝ) ^ (13 * k) :=
    mul_le_mul_of_nonneg_right hC2 hpos.le
  linarith

#print axioms fence_obstruction_at_zero

end

end AdaptiveTape.FenceBound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

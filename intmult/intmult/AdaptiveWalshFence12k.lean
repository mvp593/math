/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFenceBound

/-! # Walsh fence, Route A: strengthened `2^(12k)` antecedent seams

Implementation of Route A from `lanes/walsh/build/w2-fence-design.md`
(§2.2, §3.1, §3.2, §3.4), against the already-proved fence calculus in
`AdaptiveWalshFenceBound` (namespace `AdaptiveTape.FenceBound`):
`prefix_norm_le_gain`, `fence_of_strengthened`,
`fence_of_strengthened_eventual`, `norm_recordArray_slice_le`.

## What this file does

1. **Three strengthened root seams (§2 of the design).** The `2^(13k)`
   payload antecedent is replaced by `2^(12k)` at exactly the three root
   seams named in design §2.2 step 1 / §4.2:
   `WalshPieceEmission.error`
   (`AdaptiveMultiplierWorkDraft.lean`, the `error` field),
   `walshPieceNode_trajectory_error_eventual`, and
   `walshPieceNode_oddFinish_error_eventual`
   (`AdaptiveWalshPieceNode.lean`).  The three seam statements are carried
   here as the named hypothesis structure `RouteARootSeams12k`, with the
   result bank and comparison vector abstracted as parameters (the draft
   structure is `private` and `AdaptiveWalshPieceNode` is outside the
   `AdaptiveWalshFenceBound` import closure, so the seams are stated, not
   imported).  Everywhere downstream the old antecedent was only used as
   an upper bound, so `payload12k_imp_13k` below is the one extra
   monotonicity step each root proof gains.
2. **Initial-norm transport (§2.2 step 2).** Stated as the named
   hypothesis structure `InitialNormTransport`
   (`‖recordArray initial‖ ≤ ‖recordArray payload‖`), to be discharged by
   the existing `norm_recordArray_zeroAfter` + `norm_recordArray_gatherInput`
   chain; `initial_norm_le_of_payload12k` then gives the `12k` bound on the
   trajectory initial bank.
3. **Regime discharge (§2.2 step 3).** `gain_le_two_pow_half_of_sq_le`:
   the regime gain bound `(((A^B)^(d+1))^2 : ℝ) ≤ 2^k` yields
   `(A^B)^(d+1) ≤ 2^((k+1)/2)` (ceiling half-exponent: `2^(k/2)` with
   natural division is false for odd `k`), the `hGle` input of the
   eventual fence.  The eventual fence re-derives `C * G ≤ 2^(3k/4)`
   for this ceiling bound (see `eventually_C_mul_G_le_ceil`), so the
   final `2^(13k)` conclusion is unchanged.
4. **Fence capstones (§3.2).** `fence_saved_of_payload12k_eventual` is the
   eventual repackaging of `FenceBound.fence_of_strengthened_eventual`
   (which internally reuses `prefix_norm_le_gain` via
   `fence_of_strengthened`); `fence_saved_of_payload12k` is its
   non-eventual form with the scalar hypotheses `hCG`, `hC` and `4 ≤ k`
   explicit.  (Deviation from the design §3.2 sketch, noted there: as
   sketched, without a cutoff or the scalar hypotheses, the statement
   would be false for small `k`; the eventual form is the true one.)
   `prefix_norm_le_gain_of_12k` reuses `prefix_norm_le_gain` directly with
   the `12k` hypothesis.
5. **Identification (§3.1).** The missing transport
   `saved i = walshArrayRecords plan initial t` is stated as the named
   hypothesis structures `SavedIdentification` (whole-bank form, index
   set `Fin m'` cast into `Fin m` by `Fin.castLEEmb`) and
   `SavedSliceIdentification` (joint-bank form `saved i = fun a => full (i, a)`).
   No proof of either identification is claimed here: discharging them by
   the `stage` recursion against `walshArrayRecords_concatSegments` is the
   main remaining proof work (design §3.1).  `fence_saved_i` and
   `fence_saved_i_of_slice` are the conditional norm conclusions: they take
   the identification as a hypothesis and produce exactly the `_hfence`
   antecedent shape `C * ‖recordArray (saved i)‖ ≤ 2^(13k)` consumed by
   `scheduledRoundedPredictor_propagation_walsh_of_recordArray_fence`
   (`AdaptiveWalshHornerProduction.lean`).
6. **Corrected fence hypothesis (§3.4).** `FenceHypothesis` here replaces
   the wrong-shape `NodeInputConstruction.FenceHypothesis`
   (`AdaptiveWalshNodeInputConstruction.lean`: index set `Fin (2^k)`, no
   factor `C`, `2^(13k)` on the output side) with the consumer shape
   `∀ i j, C * ‖recordArray (saved i j)‖ ≤ 2^(13k)`.

## Residual hypotheses (not proved here, by design)

- `RouteARootSeams12k`: the three root seams with `12k` antecedents;
  discharging `12k` at `FixedLayerSweep.working` / `RowInputAt.inRange`
  for real inputs is the upstream cost flagged in design §2.2.
- `InitialNormTransport`: the zero-padding/gather norm chain.
- `SavedIdentification` / `SavedSliceIdentification`: the `stage` =
  `walshArrayRecords` prefix identification.
- The regime hypotheses (`WalshArraySchedule`, `countBound`, `gainBound`,
  `volume`, `valid`) and, in the non-eventual capstone, `hCG`, `hC`,
  `4 ≤ k`, are explicit hypotheses, discharged at production parameters by
  `walshEmitted_parameterRegime` and the eventual scalar lemmas in
  `AdaptiveWalshFenceBound` (design §2.2 step 3).

No declaration in this file is unconditional beyond those hypotheses and
the imported `AdaptiveWalshFenceBound` results.
-/

namespace AdaptiveTape.Fence12k

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.IntegerMultiplication
open Filter

noncomputable section

set_option maxHeartbeats 4000000

/-! ## §1 Corrected fence hypothesis (design §3.4)

Replaces `NodeInputConstruction.FenceHypothesis`: factor `C` present,
index set the saved bank's own `Fin m` (not `Fin (2^k)`), and `2^(13k)`
on the consumer side. -/

/-- **Corrected fence hypothesis.**  The saved banks satisfy the fence in
exactly the shape consumed by
`scheduledRoundedPredictor_propagation_walsh_of_recordArray_fence`:
`C * ‖recordArray (saved i j)‖ ≤ 2^(13k)` with
`C = SharedExecution.walshNumeratorCoeffBound k`. -/
def FenceHypothesis {I J : Type*} {k m : ℕ} (saved : I → J → Fin m → Record k) : Prop :=
  ∀ i j, SharedExecution.walshNumeratorCoeffBound k *
    ‖recordArray (saved i j)‖ ≤ (2 : ℝ) ^ (13 * k)

/-- Building the corrected fence hypothesis from pointwise fences is
definitional unfolding. -/
theorem fenceHypothesis_of_forall {I J : Type*} {k m : ℕ}
    {saved : I → J → Fin m → Record k}
    (h : ∀ i j, SharedExecution.walshNumeratorCoeffBound k *
      ‖recordArray (saved i j)‖ ≤ (2 : ℝ) ^ (13 * k)) :
    FenceHypothesis saved :=
  h

/-! ## §2 The three strengthened root seams (design §2.2 step 1)

Each field is the corresponding root statement with the antecedent
`‖recordArray payload‖ ≤ 2^(13k)` strengthened to `2^(12k)`; the result
bank and the comparison vector `w` (the `BoxFin.flatWalsh … *ᵥ …` vector
at the root seams) are abstracted as parameters. -/

/-- **Route A root seams.**  The three root antecedents of design §2.2
step 1, strengthened from `2^(13k)` to `2^(12k)`:

- `emission_error_12k`: `WalshPieceEmission.error`
  (`AdaptiveMultiplierWorkDraft.lean`).
- `trajectory_error_12k`: `walshPieceNode_trajectory_error_eventual`
  (`AdaptiveWalshPieceNode.lean`).
- `oddFinish_error_12k`: `walshPieceNode_oddFinish_error_eventual`
  (`AdaptiveWalshPieceNode.lean`).

Stated as a named hypothesis structure: the substantive content to be
supplied at the root seams is exactly that each root proof goes through
with the `12k` antecedent (downstream only monotonicity is used; see
`payload12k_imp_13k`), together with the upstream discharge of `12k` at
`FixedLayerSweep.working` flagged in design §2.2. -/
structure RouteARootSeams12k {k : ℕ} (payload result : Fin (2 ^ k) → Record k)
    (w : EuclideanSpace ℂ (Fin (2 ^ k))) : Prop where
  emission_error_12k :
    ‖recordArray (ι := Fin (2 ^ k)) payload‖ ≤ (2 : ℝ) ^ (12 * k) →
    ‖recordArray (ι := Fin (2 ^ k)) result - w‖ ≤ 1 / (2 : ℝ) ^ (50 * k)
  trajectory_error_12k :
    ‖recordArray (ι := Fin (2 ^ k)) payload‖ ≤ (2 : ℝ) ^ (12 * k) →
    ‖recordArray (ι := Fin (2 ^ k)) result - w‖ ≤ 1 / (2 : ℝ) ^ (50 * k)
  oddFinish_error_12k :
    ‖recordArray (ι := Fin (2 ^ k)) payload‖ ≤ (2 : ℝ) ^ (12 * k) →
    ‖recordArray (ι := Fin (2 ^ k)) result - w‖ ≤ 1 / (2 : ℝ) ^ (50 * k)

/-- The `12k` antecedent implies the old `13k` one by monotonicity of
`2^(·)`: this is the single extra step each strengthened root proof
gains at its point of use (design §2.2 step 1). -/
theorem payload12k_imp_13k {k : ℕ} {payload : Fin (2 ^ k) → Record k}
    (h12 : ‖recordArray (ι := Fin (2 ^ k)) payload‖ ≤ (2 : ℝ) ^ (12 * k)) :
    ‖recordArray (ι := Fin (2 ^ k)) payload‖ ≤ (2 : ℝ) ^ (13 * k) :=
  h12.trans (pow_le_pow_right₀ (by norm_num) (by omega))

/-! ## §3 Initial-norm transport (design §2.2 step 2) -/

/-- **Initial-norm transport.**  `‖recordArray initial‖ ≤
‖recordArray payload‖`.  To be discharged by the existing root chain
(restated here as the named hypothesis, since `AdaptiveWalshPieceNode` is
outside this file's import closure): `norm_recordArray_zeroAfter`
(zero-padding preserves the norm bound) followed by
`norm_recordArray_gatherInput` (gathering is a reindexing, norm-preserving). -/
structure InitialNormTransport {k m : ℕ} (initial : Fin m → Record k)
    (payload : Fin (2 ^ k) → Record k) : Prop where
  le_payload : ‖recordArray initial‖ ≤ ‖recordArray (ι := Fin (2 ^ k)) payload‖

/-- Transport plus the strengthened payload bound gives the `12k` bound
on the trajectory initial bank required by the fence capstones. -/
theorem initial_norm_le_of_payload12k {k m : ℕ}
    {initial : Fin m → Record k} {payload : Fin (2 ^ k) → Record k}
    (htrans : InitialNormTransport initial payload)
    (h12 : ‖recordArray (ι := Fin (2 ^ k)) payload‖ ≤ (2 : ℝ) ^ (12 * k)) :
    ‖recordArray initial‖ ≤ (2 : ℝ) ^ (12 * k) :=
  htrans.le_payload.trans h12

/-! ## §4 Regime discharge and scalar facts (design §2.2 step 3) -/

/-- `C ≥ 0`, by positivity from the definition (pattern as in
`AdaptiveWalshFenceBound`). -/
theorem walshNumeratorCoeffBound_nonneg (k : ℕ) :
    0 ≤ SharedExecution.walshNumeratorCoeffBound k := by
  unfold SharedExecution.walshNumeratorCoeffBound
  positivity

/-- **Gain bound from its square** (design §2.2 step 3): the regime bound
`G^2 ≤ 2^k` yields `G ≤ 2^((k+1)/2)`, the ceiling-half-exponent form,
the `hGle` hypothesis of `fence_saved_of_payload12k_eventual` below.
(The floor form `G ≤ 2^(k/2)` is false for odd `k`: e.g. `k = 1`,
`G = 2` satisfies `G^2 ≤ 2^1` but `2 ≰ 2^(1/2) = 2^0 = 1`.) -/
theorem gain_le_two_pow_half_of_sq_le {k : ℕ} {G : ℝ}
    (hgain : G ^ 2 ≤ (2 : ℝ) ^ k) :
    G ≤ (2 : ℝ) ^ ((k + 1) / 2) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    G ^ 2 ≤ (2 : ℝ) ^ k := hgain
    _ ≤ ((2 : ℝ) ^ ((k + 1) / 2)) ^ 2 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- **Ceiling gain bound gives `C * G ≤ 2^(3k/4)`, eventually.**
The ceiling analogue of `FenceBound.eventually_C_mul_G_le`: since
`(k+1)/2` exceeds `k/2` by at most one, the same strong scalar bound
`C ≤ 2^(14·batch^6)` gives the conclusion once
`14·batch^6 + 1 ≤ k/4`, which holds eventually by the same
`walshBatchWidth_pow_fits 7` estimate (with a spare factor of
`batch ≥ 64`). -/
theorem eventually_C_mul_G_le_ceil :
    ∀ᶠ k : ℕ in atTop, ∀ G : ℝ, 0 ≤ G → G ≤ (2 : ℝ) ^ ((k + 1) / 2) →
      SharedExecution.walshNumeratorCoeffBound k * G ≤ (2 : ℝ) ^ (3 * k / 4) := by
  have h14 : ∀ᶠ k : ℕ in atTop, 14 * walshBatchWidth k ^ 6 + 1 ≤ k / 4 := by
    filter_upwards [walshBatchWidth_pow_fits 7, eventually_ge_atTop (2 ^ 27)] with k hk hkbig
    have hlog : 27 ≤ Nat.log 2 k := by
      have h1 : Nat.log 2 (2 ^ 27) = 27 := by rw [Nat.log_pow (by decide : 1 < 2)]
      have h2 : Nat.log 2 (2 ^ 27) ≤ Nat.log 2 k := Nat.log_mono_right hkbig
      omega
    have hB1 : 1 ≤ walshBatchWidth k := walshBatchWidth_pos k
    have hB64 : 64 ≤ walshBatchWidth k := FenceBound.batch_ge_64 k
    have hpow : walshBatchWidth k ^ 6 ≤ walshBatchWidth k ^ 7 :=
      Nat.pow_le_pow_right hB1 (by decide)
    have h28 : 28 ≤ Nat.log 2 k + 1 := by omega
    have h1 : 28 * walshBatchWidth k ^ 6 ≤ (Nat.log 2 k + 1) * walshBatchWidth k ^ 7 :=
      Nat.mul_le_mul h28 hpow
    have h2 : (Nat.log 2 k + 1) * walshBatchWidth k ^ 7 ≤ k / 2 := hk
    have hpos : 1 ≤ walshBatchWidth k ^ 6 := Nat.one_le_pow 6 _ (by omega)
    have h7 : walshBatchWidth k ^ 6 + 1 ≤ walshBatchWidth k ^ 7 := by
      have hge : 2 * walshBatchWidth k ^ 6 ≤ walshBatchWidth k ^ 7 := by
        calc
          2 * walshBatchWidth k ^ 6 ≤ walshBatchWidth k * walshBatchWidth k ^ 6 :=
            Nat.mul_le_mul_right _ (by omega)
          _ = walshBatchWidth k ^ 7 := by rw [← pow_succ']
      omega
    have h28' : 28 * walshBatchWidth k ^ 6 + 28 ≤ k / 2 := by
      have hstep : 28 * walshBatchWidth k ^ 6 + 28 ≤
          28 * (walshBatchWidth k ^ 6 + 1) := by nlinarith [hpos]
      have hstep2 : 28 * (walshBatchWidth k ^ 6 + 1) ≤ 28 * walshBatchWidth k ^ 7 :=
        Nat.mul_le_mul_left 28 h7
      have hstep3 : 28 * walshBatchWidth k ^ 7 ≤
          (Nat.log 2 k + 1) * walshBatchWidth k ^ 7 :=
        Nat.mul_le_mul_right _ h28
      omega
    omega
  filter_upwards [FenceBound.walshNumeratorCoeffBound_le_eventual, h14] with k hkC hk14 G hG0 hG
  obtain ⟨hCstrong, -⟩ := hkC
  have hC0 : 0 ≤ SharedExecution.walshNumeratorCoeffBound k :=
    walshNumeratorCoeffBound_nonneg k
  calc
    SharedExecution.walshNumeratorCoeffBound k * G
        ≤ (2 : ℝ) ^ (14 * walshBatchWidth k ^ 6) * (2 : ℝ) ^ ((k + 1) / 2) :=
      mul_le_mul hCstrong hG hG0 (by positivity)
    _ = (2 : ℝ) ^ (14 * walshBatchWidth k ^ 6 + (k + 1) / 2) := by rw [← pow_add]
    _ ≤ (2 : ℝ) ^ (3 * k / 4) := by
      refine pow_le_pow_right₀ (by norm_num) ?_
      omega

/-- **Prefix bound under the `12k` hypothesis**, direct reuse of
`FenceBound.prefix_norm_le_gain`: the `13k` initial bound it needs
follows from `12k` by monotonicity. -/
theorem prefix_norm_le_gain_of_12k {m k N B d : ℕ} {A : ℝ}
    (hk : 1 ≤ k) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (plan : ℕ → Fin m → WalshArrayEntry (Fin m))
    (initial : Fin m → Record k)
    (hsched : WalshArraySchedule plan A B d 0 N)
    (countBound : ((B ^ (d + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k)
    (gainBound : (((A ^ B) ^ (d + 1)) ^ 2 : ℝ) ≤ (2 : ℝ) ^ k)
    (volume : (m : ℝ) ≤ (2 : ℝ) ^ (2 * k))
    (h12 : ‖recordArray initial‖ ≤ (2 : ℝ) ^ (12 * k))
    (valid : ∀ i < N, ∀ r, (plan i r).Valid) :
    ∀ t ≤ N, ‖recordArray (walshArrayRecords plan initial t)‖ ≤
      (A ^ B) ^ (d + 1) * ‖recordArray initial‖ + 1 := by
  have hinit13 : ‖recordArray initial‖ ≤ (2 : ℝ) ^ (13 * k) :=
    h12.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  exact (FenceBound.prefix_norm_le_gain hk hA hB plan initial hsched
    countBound gainBound volume hinit13 valid).1

/-! ## §5 Fence capstones (design §3.2) -/

/-- **Non-eventual Route A fence** (design §3.2, first capstone): the
`12k` initial bound implies `C * ‖prefix‖ ≤ 2^(13k)` at every prefix.
Direct delegation to `FenceBound.fence_of_strengthened`; the scalar
hypotheses `hCG`, `hC` and `4 ≤ k` are explicit here because without
them (or an eventual cutoff) the statement fails for small `k` — see
`fence_saved_of_payload12k_eventual` for the cutoff form. -/
theorem fence_saved_of_payload12k {m k N B d : ℕ} {A : ℝ}
    (hk : 4 ≤ k) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (plan : ℕ → Fin m → WalshArrayEntry (Fin m))
    (initial : Fin m → Record k)
    (hsched : WalshArraySchedule plan A B d 0 N)
    (countBound : ((B ^ (d + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k)
    (gainBound : (((A ^ B) ^ (d + 1)) ^ 2 : ℝ) ≤ (2 : ℝ) ^ k)
    (volume : (m : ℝ) ≤ (2 : ℝ) ^ (2 * k))
    (h12 : ‖recordArray initial‖ ≤ (2 : ℝ) ^ (12 * k))
    (valid : ∀ i < N, ∀ r, (plan i r).Valid)
    (hCG : SharedExecution.walshNumeratorCoeffBound k * (A ^ B) ^ (d + 1) ≤
      (2 : ℝ) ^ (3 * k / 4))
    (hC : SharedExecution.walshNumeratorCoeffBound k ≤ (2 : ℝ) ^ (k / 2)) :
    ∀ t ≤ N, SharedExecution.walshNumeratorCoeffBound k *
      ‖recordArray (walshArrayRecords plan initial t)‖ ≤ (2 : ℝ) ^ (13 * k) :=
  FenceBound.fence_of_strengthened hk hA hB plan initial hsched
    countBound gainBound volume h12 valid hCG hC

/-- **Eventual Route A fence** (design §3.2, first capstone in its true
form): there is a cutoff above which the regime gain bound
`G ≤ 2^((k+1)/2)` (ceiling half-exponent; from
`gain_le_two_pow_half_of_sq_le` applied to `gainBound`) together with
`‖recordArray initial‖ ≤ 2^(12k)` implies
`C * ‖recordArray (prefix t)‖ ≤ 2^(13k)`.  The conclusion is the same
`2^(13k)` as upstream: the ceiling slack of at most one factor of `2`
in `G` is absorbed by `eventually_C_mul_G_le_ceil` (instead of
`FenceBound.eventually_C_mul_G_le`, whose floor bound `G ≤ 2^(k/2)`
does not follow from `gainBound` for odd `k`).  A caller holding the
weaker floor bound `G ≤ 2^(k/2)` may still use this form, since
`2^(k/2) ≤ 2^((k+1)/2)`. -/
theorem fence_saved_of_payload12k_eventual :
    ∃ cutoff : ℕ, ∀ k ≥ cutoff, ∀ {m N B d : ℕ} {A : ℝ},
      1 ≤ A → 1 ≤ B →
      ∀ (plan : ℕ → Fin m → WalshArrayEntry (Fin m)) (initial : Fin m → Record k),
      WalshArraySchedule plan A B d 0 N →
      ((B ^ (d + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k →
      (((A ^ B) ^ (d + 1)) ^ 2 : ℝ) ≤ (2 : ℝ) ^ k →
      (A ^ B) ^ (d + 1) ≤ (2 : ℝ) ^ ((k + 1) / 2) →
      (m : ℝ) ≤ (2 : ℝ) ^ (2 * k) →
      ‖recordArray initial‖ ≤ (2 : ℝ) ^ (12 * k) →
      (∀ i < N, ∀ r, (plan i r).Valid) →
      ∀ t ≤ N, SharedExecution.walshNumeratorCoeffBound k *
        ‖recordArray (walshArrayRecords plan initial t)‖ ≤ (2 : ℝ) ^ (13 * k) := by
  obtain ⟨cut1, hcut1⟩ := Filter.eventually_atTop.mp eventually_C_mul_G_le_ceil
  obtain ⟨cut2, hcut2⟩ := Filter.eventually_atTop.mp
    FenceBound.walshNumeratorCoeffBound_le_eventual
  refine ⟨max (max cut1 cut2) 4, ?_⟩
  intro k hk m N B d A hA hB plan initial hsched countBound gainBound hGle volume hinit valid t ht
  have hk4 : 4 ≤ k := (le_max_right _ _).trans hk
  have hk1 : k ≥ cut1 := (le_max_of_le_left (le_max_left _ _)).trans hk
  have hk2 : k ≥ cut2 := (le_max_of_le_left (le_max_right _ _)).trans hk
  have hCG := hcut1 k hk1 ((A ^ B) ^ (d + 1)) (by positivity) hGle
  exact fence_saved_of_payload12k hk4 hA hB plan initial hsched countBound gainBound
    volume hinit valid hCG (hcut2 k hk2).2 t ht

/-! ## §6 Identification hypotheses and the saved-bank fence (design §3.1, §3.2)

The genuinely missing transport of design §3.1 — `saved i` is a
`walshArrayRecords` prefix state — is stated as a named hypothesis
structure in both assembly shapes.  No identification is proved here;
the theorems below are the conditional norm conclusions. -/

/-- **Saved = prefix identification, whole-bank form** (design §3.1):
`saved` is the time-`t` prefix state of the piece-`i` trajectory,
restricted along `Fin.castLEEmb hcast : Fin m' ↪ Fin m` (the design's
`⟨r.val, lt_of_lt_of_le r.isLt (N_le_extent bits j)⟩` form; `m'` is the
consumer's `N mask j`, `m` the trajectory extent).  To be discharged by
the `stage` recursion matched against
`walshArrayRecords_concatSegments`/`walshArrayRecords_concatPlan`. -/
structure SavedIdentification {k m' m : ℕ} (hcast : m' ≤ m)
    (plan : ℕ → Fin m → WalshArrayEntry (Fin m))
    (initial : Fin m → Record k) (t : ℕ) (saved : Fin m' → Record k) : Prop where
  eq_prefix : saved =
    fun r : Fin m' => walshArrayRecords plan initial t (Fin.castLEEmb hcast r)

/-- **Saved = slice identification, joint-bank form** (design §3.1
alternative): the assembly builds one bank `full : I × Fin m → Record k`
and `saved i` is its `i`-slice. -/
structure SavedSliceIdentification {k m : ℕ} {I : Type*} (full : I × Fin m → Record k)
    (saved : I → Fin m → Record k) : Prop where
  eq_slice : ∀ i, saved i = fun a => full (i, a)

/-- **Saved-bank fence from the whole-bank identification** (design
§3.2, second capstone): under `SavedIdentification`, the payload `12k`
bound transported to the initial bank, and the regime + scalar
hypotheses of `fence_saved_of_payload12k`, the conclusion is exactly the
`_hfence` antecedent of
`scheduledRoundedPredictor_propagation_walsh_of_recordArray_fence`.
The cast restriction is absorbed by
`FenceBound.norm_recordArray_comp_embedding_le`. -/
theorem fence_saved_i {k m' m N B d t : ℕ} {A : ℝ}
    {payload : Fin (2 ^ k) → Record k}
    {plan : ℕ → Fin m → WalshArrayEntry (Fin m)}
    {initial : Fin m → Record k} {saved : Fin m' → Record k}
    (hcast : m' ≤ m) (hid : SavedIdentification hcast plan initial t saved)
    (htrans : InitialNormTransport initial payload)
    (hpayload12k : ‖recordArray (ι := Fin (2 ^ k)) payload‖ ≤ (2 : ℝ) ^ (12 * k))
    (hk : 4 ≤ k) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hsched : WalshArraySchedule plan A B d 0 N)
    (countBound : ((B ^ (d + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k)
    (gainBound : (((A ^ B) ^ (d + 1)) ^ 2 : ℝ) ≤ (2 : ℝ) ^ k)
    (volume : (m : ℝ) ≤ (2 : ℝ) ^ (2 * k))
    (valid : ∀ i < N, ∀ r, (plan i r).Valid)
    (hCG : SharedExecution.walshNumeratorCoeffBound k * (A ^ B) ^ (d + 1) ≤
      (2 : ℝ) ^ (3 * k / 4))
    (hC : SharedExecution.walshNumeratorCoeffBound k ≤ (2 : ℝ) ^ (k / 2))
    (ht : t ≤ N) :
    SharedExecution.walshNumeratorCoeffBound k *
      ‖recordArray saved‖ ≤ (2 : ℝ) ^ (13 * k) := by
  have h12 : ‖recordArray initial‖ ≤ (2 : ℝ) ^ (12 * k) :=
    initial_norm_le_of_payload12k htrans hpayload12k
  have hfence := fence_saved_of_payload12k hk hA hB plan initial hsched
    countBound gainBound volume h12 valid hCG hC t ht
  have hslice : ‖recordArray saved‖ ≤
      ‖recordArray (walshArrayRecords plan initial t)‖ := by
    rw [hid.eq_prefix]
    exact FenceBound.norm_recordArray_comp_embedding_le
      (Fin.castLEEmb hcast) (walshArrayRecords plan initial t)
  exact (mul_le_mul_of_nonneg_left hslice
    (walshNumeratorCoeffBound_nonneg k)).trans hfence

/-- **Saved-bank fence from the joint-bank identification** (design
§3.1 alternative): if one joint bank `full` satisfies the fence, every
slice `saved i = fun a => full (i, a)` does, by
`FenceBound.norm_recordArray_slice_le`. -/
theorem fence_saved_i_of_slice {k m : ℕ} {I : Type*} [Fintype I]
    {full : I × Fin m → Record k} {saved : I → Fin m → Record k}
    (hid : SavedSliceIdentification full saved) (i : I)
    (hfence_full : SharedExecution.walshNumeratorCoeffBound k *
      ‖recordArray full‖ ≤ (2 : ℝ) ^ (13 * k)) :
    SharedExecution.walshNumeratorCoeffBound k *
      ‖recordArray (saved i)‖ ≤ (2 : ℝ) ^ (13 * k) := by
  rw [hid.eq_slice i]
  exact (mul_le_mul_of_nonneg_left (FenceBound.norm_recordArray_slice_le full i)
    (walshNumeratorCoeffBound_nonneg k)).trans hfence_full

end

end AdaptiveTape.Fence12k
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

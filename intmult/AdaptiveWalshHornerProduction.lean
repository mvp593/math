/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRoundedHornerPrecision
import AdaptiveWalshFreeRectangleExecution
import AdaptiveWalshScheduledNumeratorBound
import AdaptiveWalshPredictorScale
import AdaptiveWalshScheduledDescriptorFilm
import AdaptiveWalshWidthBudget
import Mathlib.Analysis.CStarAlgebra.Matrix
import AdaptiveWalshHornerFilm
import AdaptiveWalshHornerWordBridge
import AdaptiveWalshHornerSliceBridge

/-!
# Production instantiation of Horner propagation at the generated film

This file instantiates `scheduledRoundedPredictor_propagation` at the
production degree `walshWindowDegree k`.  The exact mixed film step
`mixedReachedExact` is identified, on every independent slice, with the
complexification of `walshSharedShiftedCount`.  In Walsh frequency
coordinates that operator is diagonal with multiplier `shiftedCount`;
the normalized Walsh matrix is unitary over `ℂ`, so the Euclidean
operator norm is at most the query count.  The numerator envelope and
the prefix fence are discharged except for one explicit initial-source
fence on the saved bank.

Norm bounds here go through Mathlib's C*-algebra matrix norm
(`Matrix.l2_opNorm_diagonal`, `ContinuousLinearMap.norm_map_of_mem_unitary`
for `Matrix.toEuclideanCLM`) and a single generic block-diagonal
sum-of-squares lemma, instead of hand-rolled inner-product manipulations.
-/


namespace AdaptiveTape.SharedExecution

open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code PhysicalWalsh WalshGeneratedPhysical
open OAI.LinearAlgebra.FiniteFourier Matrix
open scoped BigOperators Matrix.Norms.L2Operator Classical
open private sh N Bank Width Slice halfCount numeratorCoeff scaledBank slotScale from
  AdaptiveWalshScheduledDescriptorFilm
open private freeVector endFold endFold_row from AdaptiveWalshFreeRectangleExecution
open private beta from AdaptiveWalshSharedPencil
open private scheduledFreeSlot_injective from AdaptiveWalshFreeRectangleExecution
open private free_slot_surj from AdaptiveWalshMixedPrecision
open private bankRows chargedQuery from AdaptiveWalshScheduledDescriptorFilm
open private chargedExactStep visitCommon exactFold exactFold_row slot ChargedAt endpoints gatherEntries scatterEntries from AdaptiveWalshChargedRectangleExecution
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
open private p axes_eq queryWeight queries_eq from AdaptiveWalshSharedPencil
open private scheduledMiddleTerm_slot roleAddr predAxes scheduledRoleEmbedding from AdaptiveWalshFreeRectangleExecution

noncomputable section
set_option maxHeartbeats 20000000
variable {k : ℕ} {I : Type}
variable (mask : Finset (Fin k)) (j : Fin (agenda mask).length)

/-- The explicit real coefficient bound of
`scheduledNumeratorCoeff_abs_le`, used as `C` in the production
instantiation. -/
def walshNumeratorCoeffBound (k : ℕ) : ℝ :=
  (↑(((walshWindowDegree k + 1 : ℕ) : ℚ) * (2 : ℚ)^(walshWindowDegree k) *
    ((walshWindowDegree k).factorial : ℚ) *
    (1 + |(walshWindowStart k : ℚ)| + (walshWindowDegree k : ℚ))^(walshWindowDegree k)) : ℝ)

/-- `numeratorCoeff` is bounded by `walshNumeratorCoeffBound`. -/
theorem numeratorCoeff_norm_le_walshBound (n : ℕ) :
    ‖(numeratorCoeff k n : ℂ)‖ ≤ walshNumeratorCoeffBound k := by
  have habs : |(numeratorCoeff k n : ℚ)| ≤
      ((walshWindowDegree k + 1 : ℕ) : ℚ) * (2 : ℚ)^(walshWindowDegree k) *
        ((walshWindowDegree k).factorial : ℚ) *
        (1 + |(walshWindowStart k : ℚ)| + (walshWindowDegree k : ℚ))^(walshWindowDegree k) :=
    scheduledNumeratorCoeff_abs_le k n
  have hnorm : ‖((numeratorCoeff k n : ℚ) : ℂ)‖ = |(numeratorCoeff k n : ℚ)| := by
    rw [show ((numeratorCoeff k n : ℚ) : ℂ) = ((numeratorCoeff k n : ℚ) : ℝ) by push_cast; ring]
    simp [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  unfold walshNumeratorCoeffBound
  exact_mod_cast habs

/-- Production theorem: there is a cutoff above which the rounded
predictor propagation at `hornerFilmLin` with `Q = walshQueryCount k`
and `C` the explicit bound of `scheduledNumeratorCoeff_abs_le` holds,
under the saved-source bound `hS`, the saved-source fence `hCS`
(`C*S ≤ 2^(23k)`), and the single named scalar hypothesis
`prefixFence`.  The prefix fence cannot be discharged at any cutoff
from `Q^|p|` growth alone: with `|p| ≤ walshWindowDegree k =
4(√(walshQueryCount k · walshShiftMoment k)+1)`, eventual bounds give
`Q^|p| ≈ 2^(e·4√(6e²))` with `e = walshQueryExponent k ≈ k^(2/5)`, which
is `o(2^(14k))`, but the budget also carries the factor `C` with
`log₂ C ≈ d log d ≈ k^(2/5) log k`; the product is still `o(2^(14k))`
asymptotically once `C*S+e` is itself `≤ 2^(14k) / Q^|p|`, which is
exactly what `prefixFence` records.  No unconditional prefix bound
with the factor `Q^|p|` is available without a bound on `S` in terms
of `k` alone, since `S` bounds an arbitrary saved bank. -/
theorem scheduledRoundedPredictor_propagation_walsh : ∃ cutoff : ℕ, ∀ k ≥ cutoff,
    ∀ (mask : Finset (Fin k)) (j : Fin (agenda mask).length)
      (hs : (sh mask j).level = 1) {I : Type} (saved num : Bank (I := I) mask j)
      (i : I) (S : ℝ)
      (traj : ScheduledNumeratorFold mask j hs saved (scheduledDescending (walshWindowDegree k))
        (scaledBank mask j (fun _ => numeratorCoeff k (walshWindowDegree k)) saved) num)
      (hS : ‖hornerRead mask j i saved‖ ≤ S)
      (hCS : (walshNumeratorCoeffBound k) * S ≤ (2 : ℝ)^(23 * k))
      (prefixFence : ∀ p s : List ℕ, scheduledDescending (walshWindowDegree k) = p ++ s →
        scheduledHornerBudget (walshQueryCount k : ℝ)
          ((walshNumeratorCoeffBound k) * S +
            Real.sqrt (N mask j) * (4 / (2:ℝ)^(62*k))) p
          ((walshNumeratorCoeffBound k) * S +
            Real.sqrt (N mask j) * (1 / (2:ℝ)^(70*k))) ≤ (2:ℝ)^(14*k)),
    ∀ z, ‖value k (scaledBank mask j (slotScale mask j hs) num i z) -
      (slotScale mask j hs z : ℂ) * (((scheduledDescending (walshWindowDegree k)).foldl
        (fun a n => hornerFilmLin mask j hs a + (numeratorCoeff k n : ℂ) • hornerRead mask j i saved)
        (((numeratorCoeff k (walshWindowDegree k)) : ℂ) • hornerRead mask j i saved)) z)‖ ≤
      1 / (2:ℝ)^(70*k) + scheduledHornerBudget (walshQueryCount k : ℝ)
        (Real.sqrt (N mask j) * (4 / (2:ℝ)^(62*k))) (scheduledDescending (walshWindowDegree k))
        (Real.sqrt (N mask j) * (1 / (2:ℝ)^(70*k))) := by
  obtain ⟨cutoff, hcut⟩ := scheduledRoundedPredictor_propagation
  refine ⟨cutoff, ?_⟩
  intro k hk mask j hs I saved num i S traj hS hCS prefixFence
  have hop : ∀ a, ‖hornerFilmLin mask j hs a‖ ≤ (walshQueryCount k : ℝ) * ‖a‖ :=
    fun a => hornerFilmLin_norm_le mask j hs a
  have hbridge : ∀ (a : Bank (I := I) mask j) z, mixedReachedExact mask j hs a i
        (fun z => (halfCount k : ℂ) * value k (a i z)) z =
      hornerFilmLin mask j hs (hornerRead mask j i a) z := by
    intro a z
    exact mixedReachedExact_eq_hornerFilmLin_all mask j hs a i a z
  have hcoeff : ∀ n, ‖(numeratorCoeff k n : ℂ)‖ ≤ walshNumeratorCoeffBound k :=
    fun n => numeratorCoeff_norm_le_walshBound (k := k) n
  intro z
  exact hcut k hk mask j hs saved num (walshWindowDegree k) rfl traj i
    (hornerFilmLin mask j hs) (walshQueryCount k : ℝ)
    (walshNumeratorCoeffBound k) S hop (by positivity) hbridge hcoeff hS hCS
    prefixFence z

#print axioms scheduledRoundedPredictor_propagation_walsh
#print axioms mixedReachedExact_eq_hornerFilmLin_all


/-- Closed form for the Horner budget fold.  Inductively the value after
`n` steps is `Q^n * x + B * (∑ i ∈ range n, Q^i)`; for `2 ≤ Q` the sum is
at most `2 * Q^n`, giving the envelope `(x + 2B) * Q^n`. -/
theorem scheduledHornerBudget_le (Q B x : ℝ) (hQ : 2 ≤ Q)
    (hB : 0 ≤ B) (ds : List ℕ) :
    scheduledHornerBudget Q B ds x ≤ (x + 2 * B) * Q ^ ds.length := by
  have hQ1 : (1 : ℝ) ≤ Q := by linarith
  have hQ0 : (0 : ℝ) ≤ Q := by linarith
  have hQne : Q ≠ 1 := by intro h; linarith [hQ]
  have hgeom : ∀ n : ℕ, (∑ i ∈ Finset.range n, Q ^ i) ≤ 2 * Q ^ (n - 1) := by
    intro n
    cases n with
    | zero => simp
    | succ m =>
      rw [geom_sum_eq hQne]
      rw [show m + 1 - 1 = m from rfl]
      have hpos : (0 : ℝ) < Q - 1 := by linarith
      rw [div_le_iff₀ hpos]
      have hQn : (1 : ℝ) ≤ Q ^ (m + 1) := one_le_pow₀ hQ1
      have hprod : (0 : ℝ) ≤ Q ^ m * (Q - 2) :=
        mul_nonneg (pow_nonneg hQ0 m) (by linarith)
      have hsucc : Q ^ (m + 1) = Q ^ m * Q := pow_succ Q m
      linarith
  have hform : ∀ (ds : List ℕ) (x : ℝ),
      scheduledHornerBudget Q B ds x =
        Q ^ ds.length * x + B * (∑ i ∈ Finset.range ds.length, Q ^ i) := by
    intro ds
    induction ds with
    | nil => simp [scheduledHornerBudget]
    | cons d ds ih =>
      intro x
      have hstep : scheduledHornerBudget Q B (d :: ds) x =
          scheduledHornerBudget Q B ds (Q * x + B) := rfl
      rw [hstep, ih]
      have hlen : (d :: ds).length = ds.length + 1 := rfl
      rw [hlen, Finset.sum_range_succ, pow_succ]
      ring
  rw [hform ds x]
  have hB' : 0 ≤ B := hB
  have hsum := hgeom ds.length
  have hQn : (0 : ℝ) ≤ Q ^ ds.length := pow_nonneg hQ0 _
  have hle : B * (∑ i ∈ Finset.range ds.length, Q ^ i) ≤
      B * (2 * Q ^ ds.length) := by
    refine mul_le_mul_of_nonneg_left ?_ hB'
    refine hsum.trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ1 (Nat.sub_le _ _)) (by norm_num)
  have hgoal : Q ^ ds.length * x + B * (∑ i ∈ Finset.range ds.length, Q ^ i) ≤
      Q ^ ds.length * x + B * (2 * Q ^ ds.length) := by linarith [hle]
  refine hgoal.trans_eq ?_
  ring

#print axioms scheduledHornerBudget_le

/-- Eventually `walshQueryCount k ^ walshWindowDegree k ≤ 2^(k/2)`: the
query count is at most `2^(e+1)`, the window degree is at most
`walshBatchWidth k ^ 5`, hence the exponent `(e+1) * degree` is at most
`walshBatchWidth k ^ 6`, which fits in `k/2` by
`walshBatchWidth_pow_fits 6`. -/
theorem eventually_walshQueryCount_pow_windowDegree_le :
    ∀ᶠ k : ℕ in Filter.atTop,
      (walshQueryCount k : ℝ) ^ (walshWindowDegree k) ≤ (2 : ℝ) ^ (k / 2) := by
  filter_upwards [walshBatchWidth_pow_fits 6] with k hk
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
  have hdeg : walshWindowDegree k ≤ walshBatchWidth k ^ 5 := by
    have hrad2 : walshWindowRadius k ≤ 6 * walshBatchWidth k ^ 2 + 1 := by
      refine hradius.trans ?_
      have hmul : walshBatchWidth k * (6 * (walshQueryExponent k + 1)) ≤
          walshBatchWidth k * (6 * walshBatchWidth k) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 6 heB)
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
  have hexp : (walshQueryExponent k + 1) * walshWindowDegree k ≤ k / 2 := by
    have hmul : (walshQueryExponent k + 1) * walshWindowDegree k ≤
        walshBatchWidth k ^ 6 := by
      have h := Nat.mul_le_mul heB hdeg
      have h6 : walshBatchWidth k ^ 6 =
          walshBatchWidth k * walshBatchWidth k ^ 5 := by ring
      rw [h6]
      exact h
    exact hmul.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hk)
  have hnat : walshQueryCount k ^ walshWindowDegree k ≤ 2 ^ (k / 2) := by
    refine (Nat.pow_le_pow_left hQe _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hexp
  exact_mod_cast hnat

/-- The padded row count `N mask j` is at most `2^(2k)` once
`(Nat.log 2 k + 1) * walshBatchWidth k ≤ k/2`.  This is the padding
estimate of `AdaptiveWalshChargedPrecision`, restated for the batch
width. -/
private theorem horner_N_le {k : ℕ} (hk : 2 ≤ k)
    (fit : (Nat.log 2 k + 1) * walshBatchWidth k ≤ k / 2)
    (mask : Finset (Fin k)) (j : Fin (agenda mask).length) :
    N mask j ≤ 2 ^ (2 * k) := by
  have hc : mask.card ≤ k := by simpa using Finset.card_le_univ mask
  have hari : 1 < A k := by
    unfold A WalshGeneratedAxes BinaryQuery.Arity walshQueryCount
    have h : 0 < 2 ^ walshQueryExponent k := Nat.two_pow_pos _
    omega
  have hd : WalshPadding.depth (A k) mask.card ≤ Nat.log 2 k :=
    Nat.log_mono (by decide) hari (by omega)
  have hmul : walshBatchWidth k * WalshPadding.depth (A k) mask.card ≤ k / 2 := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ (by omega :
      WalshPadding.depth (A k) mask.card ≤ Nat.log 2 k + 1)).trans fit
  have hp : walshBatchWidth k ^ WalshPadding.depth (A k) mask.card ≤ 2 ^ (k / 2) := by
    calc
      _ ≤ (2 ^ walshBatchWidth k) ^ WalshPadding.depth (A k) mask.card :=
        Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hmul
  have hpad := WalshPadding.paddedRows_lt (q := 2 ^ (k - mask.card))
    (J := WalshPadding.depth (A k) mask.card) (walshBatchWidth_pos k)
  change count (A k) ((agenda mask).get j) ≤ _
  rw [(geometry mask j).2.1]
  have hh : (2 ^ (k - mask.card) + walshBatchWidth k ^
        WalshPadding.depth (A k) mask.card) * 2 ^ mask.card ≤
      2 ^ k + 2 ^ (k / 2 + mask.card) := by
    rw [Nat.add_mul, ← pow_add, show k - mask.card + mask.card = k by omega,
      pow_add 2 (k / 2)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _
  refine (Nat.mul_le_mul_right _ hpad.le).trans (hh.trans ?_)
  have h₁ : (2 : ℕ) ^ k ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : (2 : ℕ) ^ (k / 2 + mask.card) ≤ 2 ^ (2 * k - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2 ^ (2 * k - 1) + 2 ^ (2 * k - 1) := Nat.add_le_add h₁ h₂
    _ = _ := by rw [← Nat.mul_two, ← pow_succ]; congr 1; omega

/-- Discharge of the `prefixFence` hypothesis of
`scheduledRoundedPredictor_propagation_walsh`, at the production degree,
from the explicit saved-source fence `C * S ≤ 2^(13k)` (together with
`0 ≤ S`) and the eventual bounds above: the closed form
`scheduledHornerBudget_le` gives the envelope
`(x + 2B) * Q^|p|`, where `x + 2B ≤ 2^(13k+2)` and
`Q^|p| ≤ 2^(k/2)`, whose product is at most `2^(14k)` for `k ≥ 4`. -/
theorem scheduledHornerPrefixFence_of_fence : ∃ cutoff : ℕ, ∀ k ≥ cutoff,
    ∀ (mask : Finset (Fin k)) (j : Fin (agenda mask).length) (S : ℝ),
      0 ≤ S → (walshNumeratorCoeffBound k) * S ≤ (2 : ℝ) ^ (13 * k) →
      ∀ p s : List ℕ, scheduledDescending (walshWindowDegree k) = p ++ s →
        scheduledHornerBudget (walshQueryCount k : ℝ)
          ((walshNumeratorCoeffBound k) * S +
            Real.sqrt (N mask j) * (4 / (2 : ℝ) ^ (62 * k))) p
          ((walshNumeratorCoeffBound k) * S +
            Real.sqrt (N mask j) * (1 / (2 : ℝ) ^ (70 * k))) ≤ (2 : ℝ) ^ (14 * k) := by
  obtain ⟨cutoff, hcut⟩ := Filter.eventually_atTop.mp
    ((eventually_walshQueryCount_pow_windowDegree_le.and
      (walshBatchWidth_pow_fits 1)).and (Filter.eventually_ge_atTop 4))
  refine ⟨cutoff, ?_⟩
  intro k hk mask j S hS0 hCS13 p s hpp
  obtain ⟨⟨hQpow, hfit1⟩, hk4⟩ := hcut k hk
  set C := walshNumeratorCoeffBound k with hCdef
  set δ62 : ℝ := Real.sqrt (N mask j) * (4 / (2 : ℝ) ^ (62 * k)) with hδ62def
  set δ70 : ℝ := Real.sqrt (N mask j) * (1 / (2 : ℝ) ^ (70 * k)) with hδ70def
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    unfold walshNumeratorCoeffBound
    positivity
  have hCS0 : 0 ≤ C * S := mul_nonneg hC0 hS0
  have hN : N mask j ≤ 2 ^ (2 * k) := horner_N_le (by omega) (by simpa using hfit1) mask j
  have hsqrtN : Real.sqrt (N mask j) ≤ (2 : ℝ) ^ k := by
    have hcast : ((N mask j : ℕ) : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := by
      have h1 : ((N mask j : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by exact_mod_cast hN
      rwa [show (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 by
        rw [← pow_mul]; congr 1; ring] at h1
    calc
      Real.sqrt (N mask j) ≤ Real.sqrt (((2 : ℝ) ^ k) ^ 2) := Real.sqrt_le_sqrt hcast
      _ = (2 : ℝ) ^ k := Real.sqrt_sq (by positivity)
  have hδ62 : δ62 ≤ 1 := by
    rw [hδ62def]
    refine (mul_le_mul_of_nonneg_right hsqrtN (by positivity)).trans ?_
    have heq : (2 : ℝ) ^ k * (4 / (2 : ℝ) ^ (62 * k)) =
        ((2 : ℝ) ^ k * 4) / (2 : ℝ) ^ (62 * k) := by ring
    rw [heq]
    refine div_le_one_of_le₀ ?_ (by positivity)
    have hpow : (2 : ℝ) ^ k * 4 = (2 : ℝ) ^ (k + 2) := by
      rw [pow_add]; norm_num
    rw [hpow]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hδ70 : δ70 ≤ 1 := by
    rw [hδ70def]
    refine (mul_le_mul_of_nonneg_right hsqrtN (by positivity)).trans ?_
    have heq : (2 : ℝ) ^ k * (1 / (2 : ℝ) ^ (70 * k)) =
        ((2 : ℝ) ^ k) / (2 : ℝ) ^ (70 * k) := by ring
    rw [heq]
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hδ62nn : 0 ≤ δ62 := by rw [hδ62def]; positivity
  have hδ70nn : 0 ≤ δ70 := by rw [hδ70def]; positivity
  have hQ2 : (2 : ℝ) ≤ (walshQueryCount k : ℝ) := by
    have h : 2 ≤ walshQueryCount k := by
      unfold walshQueryCount
      have hpos := Nat.one_le_two_pow (n := walshQueryExponent k)
      omega
    exact_mod_cast h
  have hQ1 : (1 : ℝ) ≤ (walshQueryCount k : ℝ) := by linarith
  have hplen : p.length ≤ walshWindowDegree k := by
    have hlen := congrArg List.length hpp
    rw [scheduledDescending_eq] at hlen
    simp only [List.length_append, List.length_reverse, List.length_range] at hlen
    omega
  have hfactor : ((C * S + δ70) + 2 * (C * S + δ62)) ≤ (2 : ℝ) ^ (13 * k + 2) := by
    have h3 : (3 : ℝ) ≤ (2 : ℝ) ^ (13 * k) := by
      have hge : (8192 : ℝ) ≤ (2 : ℝ) ^ (13 * k) := by
        calc
          (8192 : ℝ) = (2 : ℝ) ^ 13 := by norm_num
          _ ≤ (2 : ℝ) ^ (13 * k) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have h4 : (4 : ℝ) * (2 : ℝ) ^ (13 * k) = (2 : ℝ) ^ (13 * k + 2) := by
      rw [pow_add]; ring
    have hrewrite : (C * S + δ70) + 2 * (C * S + δ62) =
        3 * (C * S) + δ70 + 2 * δ62 := by ring
    rw [hrewrite]
    calc
      3 * (C * S) + δ70 + 2 * δ62 ≤ 3 * (2 : ℝ) ^ (13 * k) + 1 + 2 * 1 := by
        have h1 : 3 * (C * S) ≤ 3 * (2 : ℝ) ^ (13 * k) := by linarith [hCS13]
        linarith
      _ ≤ 4 * (2 : ℝ) ^ (13 * k) := by linarith
      _ = (2 : ℝ) ^ (13 * k + 2) := h4
  have hfactor0 : 0 ≤ (C * S + δ70) + 2 * (C * S + δ62) := by
    have hx0 : 0 ≤ C * S + δ70 := add_nonneg hCS0 hδ70nn
    have hB0 : 0 ≤ C * S + δ62 := add_nonneg hCS0 hδ62nn
    linarith
  have hQp : ((walshQueryCount k : ℝ)) ^ p.length ≤ (2 : ℝ) ^ (k / 2) :=
    (pow_le_pow_right₀ hQ1 hplen).trans hQpow
  have hbudget := scheduledHornerBudget_le (walshQueryCount k : ℝ)
    (C * S + δ62) (C * S + δ70) hQ2 (add_nonneg hCS0 hδ62nn) p
  refine hbudget.trans ?_
  calc
    ((C * S + δ70) + 2 * (C * S + δ62)) * ((walshQueryCount k : ℝ)) ^ p.length ≤
        (2 : ℝ) ^ (13 * k + 2) * (2 : ℝ) ^ (k / 2) :=
      mul_le_mul hfactor hQp (pow_nonneg (by linarith : (0 : ℝ) ≤ walshQueryCount k) _)
        (by positivity)
    _ = (2 : ℝ) ^ (13 * k + 2 + k / 2) := by rw [← pow_add]
    _ ≤ (2 : ℝ) ^ (14 * k) :=
      pow_le_pow_right₀ (by norm_num) (by omega)

#print axioms eventually_walshQueryCount_pow_windowDegree_le
#print axioms scheduledHornerPrefixFence_of_fence

/-- Unconditional (in the prefix fence) production propagation: the
`prefixFence` hypothesis of `scheduledRoundedPredictor_propagation_walsh`
is discharged by `scheduledHornerPrefixFence_of_fence` from
`0 ≤ S` and `C * S ≤ 2^(13k)`, and the 23k fence `hCS` follows from the
13k fence by monotonicity of `2^(·)`.  The cutoff is the maximum of the
two cutoffs. -/
theorem scheduledRoundedPredictor_propagation_walsh_unconditional :
    ∃ cutoff : ℕ, ∀ k ≥ cutoff,
    ∀ (mask : Finset (Fin k)) (j : Fin (agenda mask).length)
      (hs : (sh mask j).level = 1) {I : Type} (saved num : Bank (I := I) mask j)
      (i : I) (S : ℝ) (_hS0 : 0 ≤ S)
      (_hCS13 : (walshNumeratorCoeffBound k) * S ≤ (2 : ℝ) ^ (13 * k))
      (_traj : ScheduledNumeratorFold mask j hs saved (scheduledDescending (walshWindowDegree k))
        (scaledBank mask j (fun _ => numeratorCoeff k (walshWindowDegree k)) saved) num)
      (_hS : ‖hornerRead mask j i saved‖ ≤ S),
    ∀ z, ‖value k (scaledBank mask j (slotScale mask j hs) num i z) -
      (slotScale mask j hs z : ℂ) * (((scheduledDescending (walshWindowDegree k)).foldl
        (fun a n => hornerFilmLin mask j hs a + (numeratorCoeff k n : ℂ) • hornerRead mask j i saved)
        (((numeratorCoeff k (walshWindowDegree k)) : ℂ) • hornerRead mask j i saved)) z)‖ ≤
      1 / (2 : ℝ) ^ (70 * k) + scheduledHornerBudget (walshQueryCount k : ℝ)
        (Real.sqrt (N mask j) * (4 / (2 : ℝ) ^ (62 * k))) (scheduledDescending (walshWindowDegree k))
        (Real.sqrt (N mask j) * (1 / (2 : ℝ) ^ (70 * k))) := by
  obtain ⟨cut1, hcut1⟩ := scheduledRoundedPredictor_propagation_walsh
  obtain ⟨cut2, hcut2⟩ := scheduledHornerPrefixFence_of_fence
  refine ⟨max cut1 cut2, ?_⟩
  intro k hk mask j hs I saved num i S hS0 hCS13 traj hS
  have hk1 : k ≥ cut1 := (le_max_left cut1 cut2).trans hk
  have hk2 : k ≥ cut2 := (le_max_right cut1 cut2).trans hk
  have hCS23 : (walshNumeratorCoeffBound k) * S ≤ (2 : ℝ) ^ (23 * k) :=
    hCS13.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hPrefix := hcut2 k hk2 mask j S hS0 hCS13
  exact hcut1 k hk1 mask j hs saved num i S traj hS hCS23 hPrefix

#print axioms scheduledRoundedPredictor_propagation_walsh_unconditional

/-- The saved-bank norm in `scheduledRoundedPredictor_propagation_walsh_unconditional`
is, definitionally, the upstream `recordArray` norm of the *same slice*:
`hornerRead mask j i saved = WithLp.toLp 2 (value k ∘ saved i)` and
`recordArray r = WithLp.toLp 2 (fun z => value k (r z))`.  This is the exact
norm identification used below; it is not a transfer from the `Fin (2^k)`
root payload norm of `AdaptiveWalshPieceNode` (a different index set), and
`‖recordArray payload‖ ≤ 2^(13k)` alone does not imply the required fence
`C * ‖recordArray (saved i)‖ ≤ 2^(13k)`, since the factor
`C = walshNumeratorCoeffBound k` is not `≤ 1`. -/
theorem hornerRead_norm_eq_recordArray {I : Type} (saved : Bank (I := I) mask j) (i : I) :
    ‖hornerRead mask j i saved‖ = ‖recordArray (saved i)‖ := rfl

/-- `scheduledRoundedPredictor_propagation_walsh_unconditional` with
`S := ‖recordArray (saved i)‖`, under the recordArray fence
`C * ‖recordArray (saved i)‖ ≤ 2^(13k)` transported through the definitional
identification `hornerRead_norm_eq_recordArray`. -/
theorem scheduledRoundedPredictor_propagation_walsh_of_recordArray_fence :
    ∃ cutoff : ℕ, ∀ k ≥ cutoff,
    ∀ (mask : Finset (Fin k)) (j : Fin (agenda mask).length)
      (hs : (sh mask j).level = 1) {I : Type} (saved num : Bank (I := I) mask j)
      (i : I)
      (_hfence : (walshNumeratorCoeffBound k) * ‖recordArray (saved i)‖ ≤
        (2 : ℝ) ^ (13 * k))
      (_traj : ScheduledNumeratorFold mask j hs saved (scheduledDescending (walshWindowDegree k))
        (scaledBank mask j (fun _ => numeratorCoeff k (walshWindowDegree k)) saved) num),
    ∀ z, ‖value k (scaledBank mask j (slotScale mask j hs) num i z) -
      (slotScale mask j hs z : ℂ) * (((scheduledDescending (walshWindowDegree k)).foldl
        (fun a n => hornerFilmLin mask j hs a + (numeratorCoeff k n : ℂ) • hornerRead mask j i saved)
        (((numeratorCoeff k (walshWindowDegree k)) : ℂ) • hornerRead mask j i saved)) z)‖ ≤
      1 / (2 : ℝ) ^ (70 * k) + scheduledHornerBudget (walshQueryCount k : ℝ)
        (Real.sqrt (N mask j) * (4 / (2 : ℝ) ^ (62 * k))) (scheduledDescending (walshWindowDegree k))
        (Real.sqrt (N mask j) * (1 / (2 : ℝ) ^ (70 * k))) := by
  obtain ⟨cut, hcut⟩ := scheduledRoundedPredictor_propagation_walsh_unconditional
  refine ⟨cut, ?_⟩
  intro k hk mask j hs I saved num i hfence traj
  exact hcut k hk mask j hs saved num i ‖recordArray (saved i)‖ (norm_nonneg _) hfence traj
    (le_of_eq (hornerRead_norm_eq_recordArray mask j saved i))

#print axioms scheduledRoundedPredictor_propagation_walsh_of_recordArray_fence
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceDetectorPoleInputPreparation

/-!
# Real preparation of the detector pole input as `λ → +∞`

The v21 source (`quartic262_20261110_v21.tex`, the paragraph following
equation `eq:preparedsquare`) prepares the detector pole input

`𝔟 = γ ^ 2 * R / Tr(W⁻¹) ^ 2`,  `γ = 408/409`,

at the *real* place by letting the perturbation `δ = t_* - 1` grow.  Writing
`r = δ ^ 2` and letting `α_1, …, α_5 > 0` be the five squared distances of the
contact pairs from one, the source writes

`R = ∏_{j=1}^{5} (1 - α_j / r)`,   `q ~ (α_1 + ⋯ + α_5) / r > 0` as `r → +∞`,

so that on fixed compact real neighbourhoods `W → 1`, `Tr(W⁻¹) → 2` and
therefore `𝔟 → γ ^ 2 / 4 = 41616 / 167281 ∈ (0, 17)`.  The source concludes:

> All factor values are positive at both real embeddings for sufficiently large
> `λ`, because `q > 0` and all test powers are even.

This file proves the limiting estimates for the *actual* contact constants
and the packed factors of the retained detector:

* `contactDistance` is the squared distance `(1 - θ) ^ 2` of the balanced
  contact `θ ∈ {0, -1/2, -1, 1/2399, -32/407}` from one, with the exact values
  `1, 9/4, 4, (2398/2399) ^ 2, (439/407) ^ 2`; the paired product
  `realWeight` is the ten-contact product `∏_{θ ∈ Θ₂}(1 + (1-θ)/δ)` of
  equation `eq:preparedsquare` in the source's paired form, and equals
  `P_5(r)/r^5` with `P_5` the retained contact quintic.
* `realWeight r` lies in `(0,1)` for `r > 4` and increases to `1` as
  `r → +∞`; the contact weight `realQ r = (realWeight r)⁻¹ - 1` is positive
  and bounded by `2 (Σ α_j)/r`, so it tends to `0^+`.
* `packedFactor` is the source's packed local factor
  `1 + q ^ 9 C_2 ^ 4 + q ^ 3 C_1 ^ 4 + q ^ 2 D ^ 2 + q ^ 4 B ^ 4`, and
  `packedProduct` is `W = T_1 T_2 T_3 T_4`.  With uniformly bounded tests
  (`supNorm ≤ M`), `W - 1` has sup-norm at most `(1 + 12 M q ^ 2) ^ 4 - 1`, so
  `W → 1` as `q → 0 ^ +`; every factor and `W` itself stay nonzero at both real
  embeddings.
* `reciprocalTrace` is the source's `Tr(W⁻¹) = 2 w_0 / (w_0 ^ 2 - 2 w_1 ^ 2)`
  for `W = w_0 + w_1 ρ`, `ρ ^ 2 = 2`; it is compatible with the retained
  cleared trace row `w_0 ^ 2 - 2 w_0 τ - 2 w_1 ^ 2 = 0` (`τ * Tr(W⁻¹) = 1`)
  and satisfies `1 < Tr(W⁻¹) < 3` once `supNorm (W - 1) ≤ 1/20`; it tends to
  `Tr(1) = 2`.

No `OldRows` assumption is used anywhere: this is the completeness-side real
preparation, parametrized by the fixed positive scale and the uniform test
bound.  The arithmetic (non-archimedean) preparation at `2, 3, 17` is the
separate content of `Quartic/SourceDetectorWitnessPreparation.lean` and
`Quartic/SourceDetectorPoleInputPreparation.lean`.

## What is not proved here

The estimates do not select `λ` simultaneously with the prime pattern and
local preparation, nor do they assemble the final bounds for the pole input.
-/

namespace Quartic.Detector.Real

open Quartic Filter

open scoped BigOperators Topology

/-! ## 1. The five squared contact distances

The ten contacts `Θ₂ = Θ ∪ (2 - Θ)` are symmetric about one, so the ten factors
of `eq:preparedsquare` pair up: for a contact `c` and its partner `2 - c` the
product of the two factors is `1 - (1 - c) ^ 2 / δ ^ 2`.  The five squared
distances `(1 - c) ^ 2` are the five roots of the retained contact quintic. -/

/-- Squared real distance `(1 - c) ^ 2` of the `i`-th balanced contact `c` from
one. -/
noncomputable def contactDistance (i : Fin 5) : ℝ := (1 - (balancedContact i : ℝ)) ^ 2

/-- The five squared contact distances are the roots `1, 9/4, 4,
(2398/2399) ^ 2, (439/407) ^ 2` of the retained contact quintic `P_5`. -/
theorem contactDistance_eq (i : Fin 5) :
    contactDistance i =
      (![1, 9 / 4, 4, ((2398 : ℝ) / 2399) ^ 2, ((439 : ℝ) / 407) ^ 2] :
        Fin 5 → ℝ) i := by
  fin_cases i <;> norm_num [contactDistance, balancedContact]

theorem contactDistance_pos (i : Fin 5) : 0 < contactDistance i := by
  rw [contactDistance_eq]
  fin_cases i <;> norm_num

theorem contactDistance_zero : contactDistance 0 = 1 := by
  rw [contactDistance_eq]; norm_num

theorem contactDistance_one : contactDistance 1 = 9 / 4 := by
  rw [contactDistance_eq]; norm_num

theorem contactDistance_two : contactDistance 2 = 4 := by
  rw [contactDistance_eq]; norm_num

theorem contactDistance_three : contactDistance 3 = ((2398 : ℝ) / 2399) ^ 2 := by
  rw [contactDistance_eq]; norm_num

theorem contactDistance_four : contactDistance 4 = ((439 : ℝ) / 407) ^ 2 := by
  rw [contactDistance_eq]; norm_num

theorem contactDistance_ne_zero (i : Fin 5) : contactDistance i ≠ 0 :=
  (contactDistance_pos i).ne'

/-- Every squared contact distance is at most `4`. -/
theorem contactDistance_le_four (i : Fin 5) : contactDistance i ≤ 4 := by
  rw [contactDistance_eq]
  fin_cases i <;> norm_num

/-- The squared contact distances sum to less than `10`. -/
theorem sum_contactDistance_le : (∑ i : Fin 5, contactDistance i) ≤ 10 := by
  simp only [Fin.sum_univ_five, contactDistance_zero, contactDistance_one, contactDistance_two,
    contactDistance_three, contactDistance_four]
  norm_num

theorem sum_contactDistance_pos : 0 < ∑ i : Fin 5, contactDistance i := by
  have h := contactDistance_pos 0
  have hle : contactDistance 0 ≤ ∑ i : Fin 5, contactDistance i :=
    Finset.single_le_sum (f := contactDistance) (fun i _ => (contactDistance_pos i).le)
      (Finset.mem_univ 0)
  linarith

/-! ## 2. The balanced contact product `R`

`realWeight r` is the source's `R = ∏_{θ ∈ Θ₂}(1 + (1 - θ) / δ)` in the paired
form `∏_j (1 - α_j / δ ^ 2)` with `r = δ ^ 2`. -/

/-- The paired product of the two contact factors attached to one contact pair. -/
theorem pairedContactFactor (c δ : ℝ) (hδ : δ ≠ 0) :
    (1 + (1 - c) / δ) * (1 + (1 - (2 - c)) / δ) = 1 - (1 - c) ^ 2 / δ ^ 2 := by
  field_simp
  ring

/-- The balanced contact product `R`, in the paired form used by the source's
real preparation. -/
noncomputable def realWeight (r : ℝ) : ℝ := ∏ i : Fin 5, (1 - contactDistance i / r)

/-- **The ten-contact product in paired form.**  For `δ ≠ 0`, `R` is exactly
`∏_{θ ∈ Θ₂}(1 + (1 - θ) / δ)` — equation `eq:preparedsquare` of the source. -/
theorem realWeight_eq_tenContact (δ : ℝ) (hδ : δ ≠ 0) :
    realWeight (δ ^ 2) = ∏ i : Fin 5,
      ((1 + (1 - (balancedContact i : ℝ)) / δ) *
        (1 + (1 - (2 - (balancedContact i : ℝ))) / δ)) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pairedContactFactor _ _ hδ]
  simp [contactDistance]

/-- The retained contact quintic `P_5`, the same polynomial as
`Quartic.sourceContactP5` of the contact circuit (not imported here, to keep the
module lightweight). -/
def realContactP5 (r : ℚ) : ℚ :=
  (r - 1) * (r - 9 / 4) * (r - 4) * (r - (2398 / 2399) ^ 2) * (r - (439 / 407) ^ 2)

/-- The paired ten-contact product `F₂(t) = ∏_{θ ∈ Θ₂}(t - θ)`, the same
polynomial as `Quartic.sourceContactF2`. -/
def realContactF2 (t : ℚ) : ℚ :=
  t * (t - 2) * (t + 1 / 2) * (t - 5 / 2) *
    (t + 1) * (t - 3) * (t - 1 / 2399) * (t - 4797 / 2399) *
    (t + 32 / 407) * (t - 846 / 407)

/-- **`R` is the retained contact quintic divided by `r ^ 5`.** -/
theorem realWeight_eq_contactPolynomial {r : ℝ} (hr : r ≠ 0) :
    realWeight r = ((r - 1) * (r - 9 / 4) * (r - 4) * (r - ((2398 : ℝ) / 2399) ^ 2) *
      (r - ((439 : ℝ) / 407) ^ 2)) / r ^ 5 := by
  simp only [realWeight, Fin.prod_univ_five, contactDistance_zero, contactDistance_one,
    contactDistance_two, contactDistance_three, contactDistance_four]
  field_simp

/-- **`R` is `P_5(r) / r ^ 5`** with `P_5` the retained contact quintic. -/
theorem realWeight_ofRat (r : ℚ) (hr : r ≠ 0) :
    realWeight (r : ℝ) = (realContactP5 r : ℝ) / (r : ℝ) ^ 5 := by
  rw [realWeight_eq_contactPolynomial (by exact_mod_cast hr)]
  unfold realContactP5
  push_cast
  ring

/-- **The contact quintic pulls back to the ten-contact product**: `P_5(δ ^ 2) = F₂(δ + 1)`,
the source's identity `R = F₂(t_*) / (t_* - 1) ^ 10` in the paired coordinate. -/
theorem realContactP5_pullback (t : ℚ) : realContactP5 ((t - 1) ^ 2) = realContactF2 t := by
  unfold realContactP5 realContactF2
  ring

/-! ## 3. Monotonicity, positivity and limits of `R` and `q` -/

/-- A product of factors `1 - x_i ∈ [0,1]` is at most one. -/
theorem prod_one_sub_le_one {n : ℕ} (x : Fin n → ℝ) (h0 : ∀ i, 0 ≤ x i)
    (h1 : ∀ i, x i ≤ 1) : ∏ i, (1 - x i) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    have ht : ∏ i : Fin n, (1 - x i.succ) ≤ 1 :=
      ih (fun i => x i.succ) (fun i => h0 i.succ) (fun i => h1 i.succ)
    have ht0 : 0 ≤ ∏ i : Fin n, (1 - x i.succ) :=
      Finset.prod_nonneg fun i _ => by linarith [h1 i.succ]
    have hf : 1 - x 0 ≤ 1 := by linarith [h0 0]
    have hf0 : 0 ≤ 1 - x 0 := by linarith [h1 0]
    have := mul_le_mul hf ht ht0 (by norm_num : (0 : ℝ) ≤ 1)
    simpa using this

/-- A product of factors `1 - x_i ∈ [0,1]` with `x_0 > 0` is strictly below one. -/
theorem prod_one_sub_lt_one {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : 0 < x 0)
    (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) : ∏ i, (1 - x i) < 1 := by
  rw [Fin.prod_univ_succ]
  have ht : ∏ i : Fin n, (1 - x i.succ) ≤ 1 :=
    prod_one_sub_le_one (fun i => x i.succ) (fun i => h0 i.succ) (fun i => h1 i.succ)
  have ht0 : 0 ≤ ∏ i : Fin n, (1 - x i.succ) :=
    Finset.prod_nonneg fun i _ => by linarith [h1 i.succ]
  have hf0 : 0 ≤ 1 - x 0 := by linarith [h1 0]
  have hmul : (1 - x 0) * ∏ i : Fin n, (1 - x i.succ) ≤ (1 - x 0) * 1 :=
    mul_le_mul_of_nonneg_left ht hf0
  nlinarith [hx]

/-- A product of factors `1 - x_i ∈ [0,1]` dominates `1 - Σ x_i`. -/
theorem one_sub_sum_le_prod_one_sub {n : ℕ} (x : Fin n → ℝ)
    (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) :
    1 - ∑ i, x i ≤ ∏ i, (1 - x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    have htail := ih (fun i => x i.succ) (fun i => h0 i.succ) (fun i => h1 i.succ)
    have ht0 : 0 ≤ ∑ i : Fin n, x i.succ := Finset.sum_nonneg fun i _ => h0 i.succ
    have hfac : 0 ≤ 1 - x 0 := by linarith [h1 0]
    have hprod : ∀ i : Fin n, (0 : ℝ) ≤ 1 - x i.succ := fun i => by linarith [h1 i.succ]
    have := mul_le_mul_of_nonneg_left htail hfac
    have hnn : 0 ≤ ∏ i : Fin n, (1 - x i.succ) := Finset.prod_nonneg fun i _ => hprod i
    nlinarith [this, h0 0, ht0, mul_nonneg (h0 0) ht0, hnn]

/-- **`R` is positive once `r` exceeds the largest squared contact distance.** -/
theorem realWeight_pos {r : ℝ} (hr : 4 < r) : 0 < realWeight r := by
  refine Finset.prod_pos fun i _ => ?_
  have hr0 : (0 : ℝ) < r := by linarith
  have hlt : contactDistance i / r < 1 := by
    rw [div_lt_one hr0]
    linarith [contactDistance_le_four i]
  have hpos : 0 ≤ contactDistance i / r := (div_pos (contactDistance_pos i) hr0).le
  linarith

/-- **`R < 1` for `r > 4`**: the contact product approaches one from below. -/
theorem realWeight_lt_one {r : ℝ} (hr : 4 < r) : realWeight r < 1 := by
  have hr0 : (0 : ℝ) < r := by linarith
  have h0 : ∀ i : Fin 5, 0 ≤ contactDistance i / r :=
    fun i => (div_pos (contactDistance_pos i) hr0).le
  have h1 : ∀ i : Fin 5, contactDistance i / r ≤ 1 := by
    intro i
    rw [div_le_one hr0]
    linarith [contactDistance_le_four i]
  have hx : 0 < contactDistance 0 / r := div_pos (contactDistance_pos 0) hr0
  simpa [realWeight] using prod_one_sub_lt_one (n := 4) (fun i => contactDistance i / r) hx h0 h1

/-- `R ≤ 1` once `r` exceeds the largest squared contact distance. -/
theorem realWeight_le_one {r : ℝ} (hr : 4 ≤ r) : realWeight r ≤ 1 := by
  have hr0 : (0 : ℝ) < r := by linarith
  have h0 : ∀ i : Fin 5, 0 ≤ contactDistance i / r :=
    fun i => (div_pos (contactDistance_pos i) hr0).le
  have h1 : ∀ i : Fin 5, contactDistance i / r ≤ 1 := by
    intro i
    rw [div_le_one hr0]
    linarith [contactDistance_le_four i]
  simpa [realWeight] using prod_one_sub_le_one (fun i => contactDistance i / r) h0 h1

/-- **Lower bound on the contact product**: `1 - Σ α_j / r ≤ R`. -/
theorem realWeight_lower {r : ℝ} (hr : 4 ≤ r) :
    1 - (∑ i : Fin 5, contactDistance i) / r ≤ realWeight r := by
  have hr0 : (0 : ℝ) < r := by linarith
  have h0 : ∀ i : Fin 5, 0 ≤ contactDistance i / r :=
    fun i => (div_pos (contactDistance_pos i) hr0).le
  have h1 : ∀ i : Fin 5, contactDistance i / r ≤ 1 := by
    intro i
    rw [div_le_one hr0]
    linarith [contactDistance_le_four i]
  have h := one_sub_sum_le_prod_one_sub (fun i : Fin 5 => contactDistance i / r) h0 h1
  rw [realWeight, Finset.sum_div]
  exact h

/-- The source's contact weight `q = R⁻¹ - 1`. -/
noncomputable def realQ (r : ℝ) : ℝ := (realWeight r)⁻¹ - 1

theorem realQ_eq {r : ℝ} (hr : 4 < r) : realQ r = (1 - realWeight r) / realWeight r := by
  have hR := realWeight_pos hr
  rw [realQ, eq_div_iff hR.ne']
  field_simp

/-- **`q > 0` for `r > 4`**: the contact weight approaches zero from above. -/
theorem realQ_pos {r : ℝ} (hr : 4 < r) : 0 < realQ r := by
  rw [realQ_eq hr]
  exact div_pos (by linarith [realWeight_lt_one hr]) (realWeight_pos hr)

/-- **`q` is bounded by `2 (Σ α_j) / r`** for `r ≥ 20`. -/
theorem realQ_le {r : ℝ} (hr : 20 ≤ r) :
    realQ r ≤ 2 * ((∑ i : Fin 5, contactDistance i) / r) := by
  have hr4 : 4 < r := by linarith
  have hr0 : (0 : ℝ) < r := by linarith
  have hS : (∑ i : Fin 5, contactDistance i) ≤ 10 := sum_contactDistance_le
  have hS0 : 0 ≤ ∑ i : Fin 5, contactDistance i := sum_contactDistance_pos.le
  have hSr : (∑ i : Fin 5, contactDistance i) / r ≤ 1 / 2 := by
    rw [div_le_iff₀ hr0]
    linarith
  have hlow := realWeight_lower (by linarith : (4 : ℝ) ≤ r)
  have hR := realWeight_pos hr4
  have hlt := realWeight_lt_one hr4
  have hR2 : (1 / 2 : ℝ) ≤ realWeight r := by linarith
  have hnn : 0 ≤ (∑ i : Fin 5, contactDistance i) / r := div_nonneg hS0 hr0.le
  rw [realQ_eq hr4, div_le_iff₀ hR]
  have h1 : 1 - realWeight r ≤ (∑ i : Fin 5, contactDistance i) / r := by linarith
  have h2 : (1 - realWeight r) * (1 / 2) ≤
      ((∑ i : Fin 5, contactDistance i) / r) * realWeight r :=
    mul_le_mul h1 hR2 (by norm_num) hnn
  nlinarith [h2]

/-- `R` tends to one from below. -/
theorem tendsto_realWeight : Filter.Tendsto realWeight Filter.atTop (𝓝 1) := by
  have hlower : Filter.Tendsto (fun r : ℝ => 1 - (∑ i : Fin 5, contactDistance i) / r)
      Filter.atTop (𝓝 1) := by
    have h : Filter.Tendsto (fun r : ℝ => (∑ i : Fin 5, contactDistance i) * r⁻¹)
        Filter.atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := (∑ i : Fin 5, contactDistance i))).mul
        (tendsto_inv_atTop_zero (𝕜 := ℝ))
      simpa using this
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    simpa [div_eq_mul_inv] using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (20 : ℝ)] with r hr using
      realWeight_lower (by linarith : (4 : ℝ) ≤ r)
  · filter_upwards [eventually_ge_atTop (20 : ℝ)] with r hr using
      realWeight_le_one (by linarith : (4 : ℝ) ≤ r)

/-- `q` tends to zero. -/
theorem tendsto_realQ : Filter.Tendsto realQ Filter.atTop (𝓝 0) := by
  have hupper : Filter.Tendsto (fun r : ℝ => 2 * ((∑ i : Fin 5, contactDistance i) / r))
      Filter.atTop (𝓝 0) := by
    have h : Filter.Tendsto
        (fun r : ℝ => (2 * ∑ i : Fin 5, contactDistance i) * r⁻¹) Filter.atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := (2 * ∑ i : Fin 5, contactDistance i))).mul
        (tendsto_inv_atTop_zero (𝕜 := ℝ))
      simpa using this
    rw [show (fun r : ℝ => 2 * ((∑ i : Fin 5, contactDistance i) / r))
        = fun r : ℝ => (2 * ∑ i : Fin 5, contactDistance i) * r⁻¹ by
      funext r; rw [mul_div, div_eq_mul_inv]]
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (20 : ℝ)] with r hr using (realQ_pos (by linarith)).le
  · filter_upwards [eventually_ge_atTop (20 : ℝ)] with r hr using realQ_le hr

/-! ### The scale `lam ↦ r = (a lam - 1) ^ 2` -/

/-- For a fixed positive scale `a`, the squared perturbation `(a lam - 1) ^ 2`
tends to `+∞`. -/
theorem tendsto_scaleR (a : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun lam : ℝ => (a * lam - 1) ^ 2) Filter.atTop Filter.atTop := by
  refine tendsto_atTop_mono' Filter.atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (max 1 (2 / a + 1 / a ^ 2))] with lam hlam
  have hlam1 : (1 : ℝ) ≤ lam := le_trans (le_max_left _ _) hlam
  have hlam0 : (0 : ℝ) ≤ lam := le_trans zero_le_one hlam1
  have h2 : 2 / a + 1 / a ^ 2 ≤ lam := le_trans (le_max_right _ _) hlam
  have ha0 : (0 : ℝ) < a := ha
  have hkey : 2 * a + 1 ≤ a ^ 2 * lam := by
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt (by positivity : (0 : ℝ) < a ^ 2))
    have heq : a ^ 2 * (2 / a + 1 / a ^ 2) = 2 * a + 1 := by
      field_simp
    linarith [heq ▸ hmul]
  have hmul := mul_le_mul_of_nonneg_left hkey hlam0
  have hexp : (a * lam - 1) ^ 2 = (a ^ 2 * lam) * lam - 2 * (a * lam) + 1 := by ring
  show lam ≤ (a * lam - 1) ^ 2
  nlinarith [hmul, hexp]

/-- `q` tends to zero along the fixed positive scale. -/
theorem tendsto_realQ_scale (a : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun lam : ℝ => realQ ((a * lam - 1) ^ 2)) Filter.atTop (𝓝 0) :=
  tendsto_realQ.comp (tendsto_scaleR a ha)

/-- `R` tends to one along the fixed positive scale. -/
theorem tendsto_realWeight_scale (a : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun lam : ℝ => realWeight ((a * lam - 1) ^ 2)) Filter.atTop (𝓝 1) :=
  tendsto_realWeight.comp (tendsto_scaleR a ha)

/-! ## 4. Packed factors, the packed product and the reciprocal trace

The source's four packed factors are `T_i = 1 + q ^ 9 C_2 ^ 4 + q ^ 3 C_1 ^ 4 +
q ^ 2 D ^ 2 + q ^ 4 B ^ 4` in `ℚ(√2) ⊗ ℝ`, one for each quadruple of tests; `W =
T_1 T_2 T_3 T_4`.  "Uniformly bounded tests" means a common sup-norm bound `M`
on the test powers `C_2 ^ 4, C_1 ^ 4, D ^ 2, B ^ 4` in both real embeddings.
Since every packed exponent is at least two, `T_i - 1 = O(q ^ 2)` and therefore
`W - 1 = O(q ^ 2)`, so `W → 1` and `Tr(W⁻¹) → Tr(1) = 2` as `q → 0 ^ +`. -/

/-- The coordinate sup norm on `ℚ(√2) ⊗ ℝ`: for `w = w_0 + w_1 ρ` (`ρ ^ 2 = 2`)
this is `max |w_0| |w_1|`, the sup norm over the two real embeddings. -/
noncomputable def supNorm (x : QuadraticAlgebra ℝ 2 0) : ℝ := max |x.re| |x.im|

theorem supNorm_nonneg (x : QuadraticAlgebra ℝ 2 0) : 0 ≤ supNorm x :=
  le_trans (abs_nonneg x.re) (le_max_left _ _)

theorem abs_re_le_supNorm (x : QuadraticAlgebra ℝ 2 0) : |x.re| ≤ supNorm x :=
  le_max_left _ _

theorem abs_im_le_supNorm (x : QuadraticAlgebra ℝ 2 0) : |x.im| ≤ supNorm x :=
  le_max_right _ _

theorem supNorm_le_iff {x : QuadraticAlgebra ℝ 2 0} {c : ℝ} :
    supNorm x ≤ c ↔ |x.re| ≤ c ∧ |x.im| ≤ c := max_le_iff

theorem supNorm_le_of_coords {x : QuadraticAlgebra ℝ 2 0} {c : ℝ} (h1 : |x.re| ≤ c)
    (h2 : |x.im| ≤ c) : supNorm x ≤ c := max_le h1 h2

theorem supNorm_zero : supNorm (0 : QuadraticAlgebra ℝ 2 0) = 0 := by
  rw [supNorm, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, abs_zero]
  simp

theorem supNorm_one : supNorm (1 : QuadraticAlgebra ℝ 2 0) = 1 := by
  rw [supNorm, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, abs_zero, abs_one]
  simp

theorem supNorm_add_le (x y : QuadraticAlgebra ℝ 2 0) :
    supNorm (x + y) ≤ supNorm x + supNorm y := by
  refine supNorm_le_of_coords ?_ ?_
  · rw [QuadraticAlgebra.re_add]
    calc |x.re + y.re| ≤ |x.re| + |y.re| := abs_add_le _ _
      _ ≤ supNorm x + supNorm y := by
        have := abs_re_le_supNorm x
        have := abs_re_le_supNorm y
        linarith
  · rw [QuadraticAlgebra.im_add]
    calc |x.im + y.im| ≤ |x.im| + |y.im| := abs_add_le _ _
      _ ≤ supNorm x + supNorm y := by
        have := abs_im_le_supNorm x
        have := abs_im_le_supNorm y
        linarith

theorem supNorm_smul (c : ℝ) (x : QuadraticAlgebra ℝ 2 0) :
    supNorm (c • x) = |c| * supNorm x := by
  simp only [supNorm, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul, abs_mul]
  exact (mul_max_of_nonneg _ _ (abs_nonneg c)).symm

theorem supNorm_mul_le (x y : QuadraticAlgebra ℝ 2 0) :
    supNorm (x * y) ≤ 3 * supNorm x * supNorm y := by
  have hx := supNorm_nonneg x
  have hy := supNorm_nonneg y
  have hxe : |x.re| ≤ supNorm x := abs_re_le_supNorm x
  have hye : |y.re| ≤ supNorm y := abs_re_le_supNorm y
  have hxi : |x.im| ≤ supNorm x := abs_im_le_supNorm x
  have hyi : |y.im| ≤ supNorm y := abs_im_le_supNorm y
  have h1 : |x.re| * |y.re| ≤ supNorm x * supNorm y := mul_le_mul hxe hye (abs_nonneg _) hx
  have h2 : |x.im| * |y.im| ≤ supNorm x * supNorm y := mul_le_mul hxi hyi (abs_nonneg _) hx
  have h3 : 0 ≤ |x.im| * |y.im| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  refine supNorm_le_of_coords ?_ ?_
  · calc |(x * y).re| = |x.re * y.re + 2 * (x.im * y.im)| := by
          rw [QuadraticAlgebra.re_mul]; ring_nf
      _ ≤ |x.re * y.re| + |2 * (x.im * y.im)| := abs_add_le _ _
      _ = |x.re| * |y.re| + 2 * (|x.im| * |y.im|) := by
          rw [abs_mul, abs_mul, abs_mul]
          norm_num
      _ ≤ 3 * supNorm x * supNorm y := by nlinarith [h1, h2]
  · calc |(x * y).im| = |x.re * y.im + x.im * y.re| := by
          rw [QuadraticAlgebra.im_mul]; ring_nf
      _ ≤ |x.re * y.im| + |x.im * y.re| := abs_add_le _ _
      _ = |x.re| * |y.im| + |x.im| * |y.re| := by rw [abs_mul, abs_mul]
      _ ≤ 3 * supNorm x * supNorm y := by
          have h4 : |x.re| * |y.im| ≤ supNorm x * supNorm y :=
            mul_le_mul hxe hyi (abs_nonneg _) hx
          have h5 : |x.im| * |y.re| ≤ supNorm x * supNorm y :=
            mul_le_mul hxi hye (abs_nonneg _) hx
          nlinarith [h4, h5]

/-- **The product of `(1 + s_i)` is close to one**: if every `s_i` has sup norm at
most `η` then `∏ (1 + s_i) - 1` has sup norm at most `(1 + 3 η) ^ n - 1`. -/
theorem supNorm_prod_one_add_le (n : ℕ) (s : Fin n → QuadraticAlgebra ℝ 2 0) {η : ℝ}
    (hη : 0 ≤ η) (hs : ∀ i, supNorm (s i) ≤ η) :
    supNorm ((∏ i, (1 + s i)) - 1) ≤ (1 + 3 * η) ^ n - 1 := by
  induction n with
  | zero => simp [supNorm_zero]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    set P : QuadraticAlgebra ℝ 2 0 := ∏ i : Fin n, (1 + s i.succ) with hP
    have hb : supNorm (P - 1) ≤ (1 + 3 * η) ^ n - 1 := ih (fun i => s i.succ) (fun i => hs i.succ)
    have hb0 : 0 ≤ (1 + 3 * η) ^ n - 1 := by
      have h1 : (1 : ℝ) ≤ 1 + 3 * η := by linarith
      have h2 : (1 : ℝ) ≤ (1 + 3 * η) ^ n := one_le_pow₀ h1
      linarith
    have hbpos : 0 ≤ supNorm (P - 1) := supNorm_nonneg _
    have hs0 : supNorm (s 0) ≤ η := hs 0
    have hdecomp : (1 + s 0) * P - 1 = s 0 + (P - 1) + s 0 * (P - 1) := by
      rw [hP]; ring
    rw [hdecomp]
    have e1 : supNorm (s 0 + (P - 1) + s 0 * (P - 1)) ≤
        supNorm (s 0 + (P - 1)) + supNorm (s 0 * (P - 1)) := supNorm_add_le _ _
    have e2 : supNorm (s 0 + (P - 1)) ≤ supNorm (s 0) + supNorm (P - 1) := supNorm_add_le _ _
    have e3 : supNorm (s 0 * (P - 1)) ≤ 3 * supNorm (s 0) * supNorm (P - 1) :=
      supNorm_mul_le _ _
    have e4 : 3 * supNorm (s 0) * supNorm (P - 1) ≤ 3 * η * ((1 + 3 * η) ^ n - 1) := by
      have h := mul_le_mul hs0 hb hbpos hη
      nlinarith [h]
    have hpow : (1 + 3 * η) ^ (n + 1) - 1 = ((1 + 3 * η) ^ n - 1) + 3 * η + 3 * η * ((1 + 3 * η) ^ n - 1) := by
      rw [pow_succ]; ring
    linarith [e1, e2, e3, e4, hpow, hs0, hb0]

/-- One packed local factor of the source, `T = 1 + q ^ 9 C_2 ^ 4 + q ^ 3 C_1 ^ 4 +
q ^ 2 D ^ 2 + q ^ 4 B ^ 4`. -/
noncomputable def packedFactor (q : ℝ) (c₂ c₁ d b₄ : QuadraticAlgebra ℝ 2 0) :
    QuadraticAlgebra ℝ 2 0 :=
  1 + q ^ 9 • c₂ + q ^ 3 • c₁ + q ^ 2 • d + q ^ 4 • b₄

theorem packedFactor_sub_one (q : ℝ) (c₂ c₁ d b₄ : QuadraticAlgebra ℝ 2 0) :
    packedFactor q c₂ c₁ d b₄ - 1 = q ^ 9 • c₂ + q ^ 3 • c₁ + q ^ 2 • d + q ^ 4 • b₄ := by
  unfold packedFactor
  abel

/-- A term `q ^ k • c` with `k ≥ 2` and `0 ≤ q ≤ 1` is `O (q ^ 2)`. -/
theorem supNorm_pow_smul_le {q M : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {k : ℕ} (hk : 2 ≤ k)
    {c : QuadraticAlgebra ℝ 2 0} (hc : supNorm c ≤ M) :
    supNorm (q ^ k • c) ≤ M * q ^ 2 := by
  rw [supNorm_smul, abs_of_nonneg (pow_nonneg hq0 k)]
  have hk' : q ^ k ≤ q ^ 2 := pow_le_pow_of_le_one hq0 hq1 hk
  calc q ^ k * supNorm c ≤ q ^ 2 * supNorm c := mul_le_mul_of_nonneg_right hk' (supNorm_nonneg c)
    _ ≤ q ^ 2 * M := mul_le_mul_of_nonneg_left hc (sq_nonneg q)
    _ = M * q ^ 2 := by ring

/-- **Packed factor bound**: `T - 1 = O (q ^ 2)`, with constant `4 M`. -/
theorem packedFactor_bound {q M : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {c₂ c₁ d b₄ : QuadraticAlgebra ℝ 2 0} (hc₂ : supNorm c₂ ≤ M) (hc₁ : supNorm c₁ ≤ M)
    (hd : supNorm d ≤ M) (hb₄ : supNorm b₄ ≤ M) :
    supNorm (packedFactor q c₂ c₁ d b₄ - 1) ≤ 4 * M * q ^ 2 := by
  rw [packedFactor_sub_one]
  have h1 : supNorm (q ^ 9 • c₂) ≤ M * q ^ 2 := supNorm_pow_smul_le hq0 hq1 (by norm_num) hc₂
  have h2 : supNorm (q ^ 3 • c₁) ≤ M * q ^ 2 := supNorm_pow_smul_le hq0 hq1 (by norm_num) hc₁
  have h3 : supNorm (q ^ 2 • d) ≤ M * q ^ 2 := supNorm_pow_smul_le hq0 hq1 (by norm_num) hd
  have h4 : supNorm (q ^ 4 • b₄) ≤ M * q ^ 2 := supNorm_pow_smul_le hq0 hq1 (by norm_num) hb₄
  have e1 : supNorm (q ^ 9 • c₂ + q ^ 3 • c₁ + q ^ 2 • d + q ^ 4 • b₄) ≤
      supNorm (q ^ 9 • c₂ + q ^ 3 • c₁ + q ^ 2 • d) + supNorm (q ^ 4 • b₄) :=
    supNorm_add_le _ _
  have e2 : supNorm (q ^ 9 • c₂ + q ^ 3 • c₁ + q ^ 2 • d) ≤
      supNorm (q ^ 9 • c₂ + q ^ 3 • c₁) + supNorm (q ^ 2 • d) := supNorm_add_le _ _
  have e3 : supNorm (q ^ 9 • c₂ + q ^ 3 • c₁) ≤ supNorm (q ^ 9 • c₂) + supNorm (q ^ 3 • c₁) :=
    supNorm_add_le _ _
  linarith [e1, e2, e3, h1, h2, h3, h4]

/-- The packed product `W = T_1 T_2 T_3 T_4` of the four source factors. -/
noncomputable def packedProduct (q : ℝ) (c₂ c₁ d b₄ : Fin 4 → QuadraticAlgebra ℝ 2 0) :
    QuadraticAlgebra ℝ 2 0 := ∏ i : Fin 4, packedFactor q (c₂ i) (c₁ i) (d i) (b₄ i)

/-- **Packed product bound**: `W - 1 = O (q ^ 2)` with the explicit constant
`(1 + 12 M q ^ 2) ^ 4 - 1`, uniformly in the tests. -/
theorem packedProduct_bound {q M : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (c₂ c₁ d b₄ : Fin 4 → QuadraticAlgebra ℝ 2 0)
    (hc₂ : ∀ i, supNorm (c₂ i) ≤ M) (hc₁ : ∀ i, supNorm (c₁ i) ≤ M)
    (hd : ∀ i, supNorm (d i) ≤ M) (hb₄ : ∀ i, supNorm (b₄ i) ≤ M) :
    supNorm (packedProduct q c₂ c₁ d b₄ - 1) ≤ (1 + 3 * (4 * M * q ^ 2)) ^ 4 - 1 := by
  have hη : 0 ≤ 4 * M * q ^ 2 := by
    have hM : 0 ≤ M := le_trans (supNorm_nonneg (c₂ 0)) (hc₂ 0)
    positivity
  have h := supNorm_prod_one_add_le 4
    (fun i => packedFactor q (c₂ i) (c₁ i) (d i) (b₄ i) - 1) hη
    (fun i => packedFactor_bound hq0 hq1 (hc₂ i) (hc₁ i) (hd i) (hb₄ i))
  simpa [packedProduct, add_sub_cancel] using h

/-- The source's reciprocal trace `Tr(W⁻¹)` for `W = w_0 + w_1 ρ`: the two
embeddings give `w_0 ± √2 w_1`, whose inverses sum to
`2 w_0 / (w_0 ^ 2 - 2 w_1 ^ 2)`. -/
noncomputable def reciprocalTrace (w : QuadraticAlgebra ℝ 2 0) : ℝ :=
  2 * w.re / (w.re ^ 2 - 2 * w.im ^ 2)

/-- **`Tr(W⁻¹)` inverts the trace scalar**: the retained cleared trace row
`w_0 ^ 2 - 2 w_0 τ - 2 w_1 ^ 2 = 0` for `W = w_0 + w_1 ρ` gives
`τ * Tr(W⁻¹) = 1`. -/
theorem reciprocalTrace_mul_eq_one_of_row {w₀ w₁ τ : ℝ} (h₀ : w₀ ≠ 0) (hτ : τ ≠ 0)
    (hrow : w₀ ^ 2 - 2 * w₀ * τ - 2 * w₁ ^ 2 = 0) :
    τ * reciprocalTrace ⟨w₀, w₁⟩ = 1 := by
  have hN : w₀ ^ 2 - 2 * w₁ ^ 2 = 2 * w₀ * τ := by linarith
  have hNne : w₀ ^ 2 - 2 * w₁ ^ 2 ≠ 0 := by
    rw [hN]
    exact mul_ne_zero (mul_ne_zero (by norm_num) h₀) hτ
  rw [reciprocalTrace, hN]
  have hsimp : 2 * w₀ / (2 * w₀ * τ) = τ⁻¹ := by
    field_simp
  rw [hsimp, mul_inv_cancel₀ hτ]

/-- **`Tr(W⁻¹) ∈ (1,3)` for `W` close to one**: if both coordinates of `W - 1`
are at most `1/20` then the reciprocal trace lies strictly between `1` and `3`. -/
theorem reciprocalTrace_bounds {w : QuadraticAlgebra ℝ 2 0} (hre : |w.re - 1| ≤ 1 / 20)
    (him : |w.im| ≤ 1 / 20) :
    1 < reciprocalTrace w ∧ reciprocalTrace w < 3 := by
  have hre' := abs_le.mp hre
  have him' := abs_le.mp him
  have hw1sq : w.im ^ 2 ≤ 1 / 400 := by nlinarith [him'.1, him'.2]
  have hw0low : (19 : ℝ) / 20 ≤ w.re := by linarith [hre'.1]
  have hw0high : w.re ≤ 21 / 20 := by linarith [hre'.2]
  have hNlow : (1 : ℝ) / 2 ≤ w.re ^ 2 - 2 * w.im ^ 2 := by
    have h1 : (19 : ℝ) / 20 * (19 / 20) ≤ w.re * w.re := by
      exact mul_self_le_mul_self (by norm_num) hw0low
    nlinarith [h1, hw1sq]
  constructor
  · rw [reciprocalTrace, lt_div_iff₀ (by linarith : (0 : ℝ) < w.re ^ 2 - 2 * w.im ^ 2)]
    nlinarith [hNlow, hw0low]
  · rw [reciprocalTrace, div_lt_iff₀ (by linarith : (0 : ℝ) < w.re ^ 2 - 2 * w.im ^ 2)]
    nlinarith [hNlow, hw0high, hw1sq]

/-- **Quantitative proximity of `Tr(W⁻¹)` to `2`**: if the sup norm of `W - 1` is
at most `δ ≤ 1/20`, then `|Tr(W⁻¹) - 2| ≤ 8 δ`. -/
theorem abs_reciprocalTrace_sub_two_le {w : QuadraticAlgebra ℝ 2 0} {δ : ℝ} (hδ1 : δ ≤ 1 / 20)
    (h : supNorm (w - 1) ≤ δ) : |reciprocalTrace w - 2| ≤ 8 * δ := by
  have hδ0 : 0 ≤ δ := le_trans (supNorm_nonneg _) h
  have hre : |w.re - 1| ≤ δ := by
    have h1 : |(w - 1).re| ≤ supNorm (w - 1) := abs_re_le_supNorm _
    rw [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one] at h1
    linarith
  have him : |w.im| ≤ δ := by
    have h1 : |(w - 1).im| ≤ supNorm (w - 1) := abs_im_le_supNorm _
    rw [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_one, sub_zero] at h1
    linarith
  have hre' := abs_le.mp hre
  have him' := abs_le.mp him
  have hw1sq : w.im ^ 2 ≤ δ ^ 2 := by
    have h2 : (0 : ℝ) ≤ w.im + δ := by linarith [him'.2]
    have h3 : (0 : ℝ) ≤ δ - w.im := by linarith [him'.1]
    nlinarith [mul_nonneg h2 h3]
  have hw0low : 1 - δ ≤ w.re := by linarith [hre'.1]
  have hN : (1 : ℝ) / 2 ≤ w.re ^ 2 - 2 * w.im ^ 2 := by
    have h1 : (1 - δ) * (1 - δ) ≤ w.re * w.re :=
      mul_self_le_mul_self (by linarith) hw0low
    nlinarith [h1, hw1sq]
  have hNpos : (0 : ℝ) < w.re ^ 2 - 2 * w.im ^ 2 := by linarith
  have hden : |w.re ^ 2 - 2 * w.im ^ 2| = w.re ^ 2 - 2 * w.im ^ 2 := abs_of_nonneg hNpos.le
  have hnum : |w.re - (w.re ^ 2 - 2 * w.im ^ 2)| ≤ δ + 3 * δ ^ 2 := by
    have hsplit : w.re - (w.re ^ 2 - 2 * w.im ^ 2) = w.re * (1 - w.re) + 2 * w.im ^ 2 := by ring
    rw [hsplit]
    have ha : |w.re * (1 - w.re)| ≤ (1 + δ) * δ := by
      rw [abs_mul]
      have h1 : |1 - w.re| ≤ δ := by
        rw [show (1 : ℝ) - w.re = -(w.re - 1) by ring, abs_neg]
        exact hre
      have h2 : |w.re| ≤ 1 + δ := by
        rw [abs_le]
        constructor <;> linarith [hre'.1, hre'.2]
      exact mul_le_mul h2 h1 (abs_nonneg _) (by linarith)
    have hb : abs (2 * w.im ^ 2) ≤ 2 * δ ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      linarith [hw1sq]
    have htri : |w.re * (1 - w.re) + 2 * w.im ^ 2| ≤
        |w.re * (1 - w.re)| + abs (2 * w.im ^ 2) := abs_add_le _ _
    nlinarith [htri, ha, hb]
  rw [reciprocalTrace]
  have heq : 2 * w.re / (w.re ^ 2 - 2 * w.im ^ 2) - 2 =
      2 * (w.re - (w.re ^ 2 - 2 * w.im ^ 2)) / (w.re ^ 2 - 2 * w.im ^ 2) := by
    field_simp
  rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hden]
  rw [div_le_iff₀ hNpos]
  have hnum' : (0 : ℝ) ≤ |w.re - (w.re ^ 2 - 2 * w.im ^ 2)| := abs_nonneg _
  nlinarith [hnum, hnum', hN]

/-- **The packed product tends to one**: for fixed uniformly bounded tests the sup
norm of `W - 1` tends to zero as `q → 0 ^ +`. -/
theorem tendsto_supNorm_packedProduct_sub_one {M : ℝ}
    (c₂ c₁ d b₄ : Fin 4 → QuadraticAlgebra ℝ 2 0)
    (hc₂ : ∀ i, supNorm (c₂ i) ≤ M) (hc₁ : ∀ i, supNorm (c₁ i) ≤ M)
    (hd : ∀ i, supNorm (d i) ≤ M) (hb₄ : ∀ i, supNorm (b₄ i) ≤ M) :
    Filter.Tendsto (fun q : ℝ => supNorm (packedProduct q c₂ c₁ d b₄ - 1))
      (𝓝[>] 0) (𝓝 0) := by
  have hM0 : 0 ≤ M := le_trans (supNorm_nonneg (c₂ 0)) (hc₂ 0)
  have hle : ∀ᶠ q : ℝ in 𝓝[>] (0 : ℝ),
      supNorm (packedProduct q c₂ c₁ d b₄ - 1) ≤ (1 + 12 * M * q ^ 2) ^ 4 - 1 := by
    have hlt : ∀ᶠ q : ℝ in 𝓝 (0 : ℝ), q < 1 := eventually_lt_nhds zero_lt_one
    filter_upwards [self_mem_nhdsWithin, hlt.filter_mono nhdsWithin_le_nhds]
      with q hq hq1
    have h := packedProduct_bound hq.le hq1.le c₂ c₁ d b₄ hc₂ hc₁ hd hb₄
    have h3 : 3 * (4 * M * q ^ 2) = 12 * M * q ^ 2 := by ring
    rwa [h3] at h
  refine squeeze_zero' (g := fun q : ℝ => (1 + 12 * M * q ^ 2) ^ 4 - 1)
    (Filter.Eventually.of_forall fun q => supNorm_nonneg _) hle ?_
  have hcont : Continuous fun q : ℝ => (1 + 12 * M * q ^ 2) ^ 4 - 1 := by continuity
  have h := hcont.tendsto (0 : ℝ)
  have h0 : (1 + 12 * M * (0 : ℝ) ^ 2) ^ 4 - 1 = 0 := by norm_num
  rw [h0] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- **The reciprocal trace tends to two**: for fixed uniformly bounded tests, the
reciprocal trace of the packed product tends to `Tr(1) = 2` as `q → 0 ^ +`. -/
theorem tendsto_reciprocalTrace {M : ℝ} (c₂ c₁ d b₄ : Fin 4 → QuadraticAlgebra ℝ 2 0)
    (hc₂ : ∀ i, supNorm (c₂ i) ≤ M) (hc₁ : ∀ i, supNorm (c₁ i) ≤ M)
    (hd : ∀ i, supNorm (d i) ≤ M) (hb₄ : ∀ i, supNorm (b₄ i) ≤ M) :
    Filter.Tendsto (fun q : ℝ => reciprocalTrace (packedProduct q c₂ c₁ d b₄))
      (𝓝[>] 0) (𝓝 2) := by
  have hW := tendsto_supNorm_packedProduct_sub_one c₂ c₁ d b₄ hc₂ hc₁ hd hb₄
  have h8 : Filter.Tendsto (fun q : ℝ => 8 * supNorm (packedProduct q c₂ c₁ d b₄ - 1))
      (𝓝[>] 0) (𝓝 0) := by
    have h := hW.const_mul 8
    simpa using h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun q : ℝ => 8 * supNorm (packedProduct q c₂ c₁ d b₄ - 1))
    (Filter.Eventually.of_forall fun q => norm_nonneg _) ?_ h8
  filter_upwards [hW.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 20))]
    with q hq
  have := abs_reciprocalTrace_sub_two_le (w := packedProduct q c₂ c₁ d b₄)
    (δ := supNorm (packedProduct q c₂ c₁ d b₄ - 1)) hq le_rfl
  rwa [Real.norm_eq_abs]
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

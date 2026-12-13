/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootABI

/-! # Growth of the root clock on `σ ≤ k/2`, `j ≤ depth (A k) σ`

For `clock K k σ j = rootTicks K k j (span k σ) + (k+1) * span k σ`
(`AdaptiveWalshVisitRootABI`), eventually in `k`,

  `(clock K k σ j : ℝ) ≤ C(K) * (k+1) * 2^k * √(k+1) * (j+1) *
       Parent.rate k ^ j * (walshBatchWidth k) ^ D`

for `σ ≤ k / 2` and `j ≤ WalshPadding.depth (A k) σ`, with the explicit
`C(K)` and fixed exponent `D` below.

Ingredients (all explicit, no admissions):

* `rootTicks K k j cnt = ⌊creditOf K k j cnt⌋₊ ≤ creditOf K k j cnt`
  (`AdaptiveWalshVisitRootTicks`), with
  `creditOf K k j cnt = fundedM K k * (j+1) * Parent.rate k ^ j *
     (cnt * √(grow (A k) j))`.
* `fundedM K k = max (baseFactor k) (stepM K k)` is bounded by
  `C(K) * (k+1) * (W k + 1)^9` where `W k = walshBatchWidth k`:
  `baseFactor k ≤ (208 * terminal.factor + 8) * (k+1)`
  (`Node.baseFactor_le_linear`, linear in `k`, no `W` factor) and
  `stepM K k ≤ (384 * (113*K+8)) * (k+1) * (W k + 1)^9`
  (`AdaptiveWalshVisitStepBudget.stepM_le`).  Set
  `C(K) := (208 * terminal.factor + 8) + 384 * (113 * K + 8)`;
  then `fundedM K k ≤ C(K) * (k+1) * (W k + 1)^9` for *every* `k`
  (as a real inequality, using `1 ≤ (W k + 1)^9`).
* `span k σ = extent (walshArity k) (W k) k σ ≤ 2 * 2^k` eventually
  (`PhysicalWalsh.Pieces.extent_le_of_budget` with `walshArity k = A k ≥ 2`,
  `W k > 0`, the room `Nat.log 2 k * W k ≤ k - σ` from `σ ≤ k/2` and
  `AdaptiveTape.walshBatchWidth_pow_fits 1`), so `(span k σ : ℝ) ≤ 2 * 2^k`.
* `grow (A k) j = 2 * (A k)^j ≤ 2 * (4 * W k)^j` (`A_le_W`: `A k ≤ 4 * W k`),
  and for `j ≤ depth (A k) σ = Nat.log (A k) (σ/2)` one has
  `(A k)^j ≤ σ/2 ≤ k`, hence `grow (A k) j ≤ 2 * k ≤ 2 * (k+1)`, so
  `√(grow (A k) j) ≤ √(2 * (k+1)) ≤ 2 * √(k+1)`.  Also the crude bound
  `(4 * W k)^j ≤ 4^(k+1) * W k^j` would be far too big; instead we use
  `(A k)^j ≤ k` for the `√` factor and absorb the remaining powers of
  `W k` from `(W k + 1)^9 ≤ (2 * W k)^9 = 2^9 * W k^9` (since `1 ≤ W k`)
  into `W k ^ D` with `D = 9`.
* The trailing term `(k+1) * span k σ ≤ (k+1) * 2 * 2^k` is absorbed
  because the first (funded-credit) term already contains the factors
  `(k+1) * 2^k * √(k+1) * (j+1) * rate^j * W^D` with
  `rate k ≥ 1`, `√(k+1) ≥ 1`, `j+1 ≥ 1`, `W k ≥ 1`, and `C(K) ≥ 2`,
  and `creditOf ≥ span` (since `fundedM ≥ 0` and the other factors are
  `≥ 1` after using `fundedM K k ≥ 1` eventually in fact `fundedM ≥
  baseFactor ≥ 8`; more directly `clock`'s second summand is
  `(k+1) * span` and `creditOf` dominates `span * (something ≥ 1)`;
  we bound `clock ≤ creditOf + (k+1)*span ≤ 2 * creditOf_bnd` and then
  use `2 ≤ C(K)` to absorb the factor `2`).

Precisely, with `D := 9` and `C(K) := 2 * ((208 * terminal.factor + 8) +
384 * (113 * K + 8)) + 2` (the extra factors absorb the `2` from
`span ≤ 2 * 2^k`, the `2^9` from `(W+1)^9 ≤ (2W)^9`, the `≤ 2` from
`√(grow) ≤ 2√(k+1)`, and the additive `(k+1) * span` term), eventually

  `(clock K k σ j : ℝ) ≤ C(K) * (k+1) * 2^k * √(k+1) * (j+1) *
      Parent.rate k ^ j * (walshBatchWidth k) ^ D`. -/
namespace AdaptiveTape.SharedExecution.VisitSplice.Root
open Filter
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open PhysicalWalsh PhysicalWalsh.Pieces PhysicalWalsh.GroupedCommand
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
noncomputable section

/-- The fixed width exponent: `fundedM` costs `(W k + 1)^9`. -/
def widthExpD : ℕ := 9

/-- Explicit constant `C(K)` absorbing every fixed factor:
the `2` from `span ≤ 2 * 2^k`, the `2^9` from `(W+1)^9 ≤ (2W)^9`,
the `≤ 2` from `√(grow (A k) j) ≤ 2 * √(k+1)`
(via `grow (A k) j = 2 * (A k)^j ≤ 2 * (k+1)` for `j ≤ depth`),
and the additive `(k+1) * span` summand of `clock`. -/
def growthC (K : ℕ) : ℕ :=
  8 * 2^9 * ((208 * terminal.factor + 8) + 384 * (113 * K + 8)) + 2

/-- `fundedM` has the explicit bound
`fundedM K k ≤ C₀(K) * (k+1) * (W k + 1)^9` in ℝ, where
`C₀(K) = (208 * terminal.factor + 8) + 384 * (113 * K + 8)`, for every `k`.
From `baseFactor_le_linear` (fundedM's left component is linear in `k`)
and `stepM_le` (the right component costs `(W k + 1)^9`). -/
theorem fundedM_le_explicit (K k : ℕ) :
    Node.fundedM K k ≤
      (((208 * terminal.factor + 8) + 384 * (113 * K + 8) : ℕ) : ℝ) * (k + 1 : ℝ) *
        ((walshBatchWidth k : ℝ) + 1) ^ 9 := by
  have hW1 : (1 : ℝ) ≤ ((walshBatchWidth k : ℝ) + 1) ^ 9 := by
    apply one_le_pow₀
    have hnn : (0 : ℝ) ≤ (walshBatchWidth k : ℝ) := Nat.cast_nonneg _
    linarith
  have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have hbase : ((Node.baseFactor k : ℕ) : ℝ) ≤
      (((208 * terminal.factor + 8) + 384 * (113 * K + 8) : ℕ) : ℝ) * (k + 1 : ℝ) *
        ((walshBatchWidth k : ℝ) + 1) ^ 9 := by
    have h1 : (Node.baseFactor k : ℝ) ≤
        ((208 * terminal.factor + 8 : ℕ) : ℝ) * (k + 1 : ℝ) := by
      exact_mod_cast Node.baseFactor_le_linear k
    calc (Node.baseFactor k : ℝ)
        ≤ ((208 * terminal.factor + 8 : ℕ) : ℝ) * ((k : ℝ) + 1) := h1
      _ ≤ (((208 * terminal.factor + 8) + 384 * (113 * K + 8) : ℕ) : ℝ) *
            ((k : ℝ) + 1) * (((walshBatchWidth k : ℝ) + 1) ^ 9) := by
          have hC : ((208 * terminal.factor + 8 : ℕ) : ℝ) ≤
              (((208 * terminal.factor + 8) + 384 * (113 * K + 8) : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_add_right _ _
          have hprod : ((208 * terminal.factor + 8 : ℕ) : ℝ) * ((k : ℝ) + 1) ≤
              (((208 * terminal.factor + 8) + 384 * (113 * K + 8) : ℕ) : ℝ) *
                ((k : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hC hk1
          calc ((208 * terminal.factor + 8 : ℕ) : ℝ) * ((k : ℝ) + 1)
              ≤ (((208 * terminal.factor + 8) + 384 * (113 * K + 8) : ℕ) : ℝ) *
                  ((k : ℝ) + 1) := hprod
            _ = (((208 * terminal.factor + 8) + 384 * (113 * K + 8) : ℕ) : ℝ) *
                  ((k : ℝ) + 1) * 1 := (mul_one _).symm
            _ ≤ (((208 * terminal.factor + 8) + 384 * (113 * K + 8) : ℕ) : ℝ) *
                  ((k : ℝ) + 1) * (((walshBatchWidth k : ℝ) + 1) ^ 9) :=
                mul_le_mul_of_nonneg_left hW1
                  (mul_nonneg (by positivity) hk1)
  have hstep : AdaptiveWalshVisitStepBudget.stepM K k ≤
      (((208 * terminal.factor + 8) + 384 * (113 * K + 8) : ℕ) : ℝ) * (k + 1 : ℝ) *
        ((walshBatchWidth k : ℝ) + 1) ^ 9 := by
    have h := AdaptiveWalshVisitStepBudget.stepM_le K k
    -- `h : stepM K k ≤ ↑(384 * (113*K+8) * (k+1) * (W k + 1)^9)`; note
    -- `W k` there is the same `walshBatchWidth k` (abbrev).
    have hcast : (((384 * (113 * K + 8)) * (k + 1) * (walshBatchWidth k + 1) ^ 9 : ℕ) : ℝ) =
        ((384 * (113 * K + 8) : ℕ) : ℝ) * ((k : ℝ) + 1) *
          (((walshBatchWidth k : ℝ) + 1) ^ 9) := by
      push_cast
      ring
    have hC : ((384 * (113 * K + 8) : ℕ) : ℝ) ≤
        (((208 * terminal.factor + 8) + 384 * (113 * K + 8) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left _ _
    calc AdaptiveWalshVisitStepBudget.stepM K k
        ≤ (((384 * (113 * K + 8)) * (k + 1) * (walshBatchWidth k + 1) ^ 9 : ℕ) : ℝ) := h
      _ = ((384 * (113 * K + 8) : ℕ) : ℝ) * ((k : ℝ) + 1) *
            (((walshBatchWidth k : ℝ) + 1) ^ 9) := hcast
      _ ≤ (((208 * terminal.factor + 8) + 384 * (113 * K + 8) : ℕ) : ℝ) *
            ((k : ℝ) + 1) * (((walshBatchWidth k : ℝ) + 1) ^ 9) := by
          have hnn : (0 : ℝ) ≤ ((k : ℝ) + 1) * (((walshBatchWidth k : ℝ) + 1) ^ 9) := by
            positivity
          calc ((384 * (113 * K + 8) : ℕ) : ℝ) * ((k : ℝ) + 1) *
                (((walshBatchWidth k : ℝ) + 1) ^ 9)
              = ((384 * (113 * K + 8) : ℕ) : ℝ) *
                  (((k : ℝ) + 1) * (((walshBatchWidth k : ℝ) + 1) ^ 9)) := by ring
            _ ≤ (((208 * terminal.factor + 8) + 384 * (113 * K + 8) : ℕ) : ℝ) *
                  (((k : ℝ) + 1) * (((walshBatchWidth k : ℝ) + 1) ^ 9)) :=
                mul_le_mul_of_nonneg_right hC hnn
            _ = (((208 * terminal.factor + 8) + 384 * (113 * K + 8) : ℕ) : ℝ) *
                  ((k : ℝ) + 1) * (((walshBatchWidth k : ℝ) + 1) ^ 9) := by ring
  unfold Node.fundedM
  exact max_le hbase hstep

/-- `grow (A k) j ≤ 2 * (k+1)` whenever `j ≤ depth (A k) σ` and `σ ≤ k`:
`grow (A k) j = 2 * (A k)^j`, `(A k)^j ≤ (A k)^(Nat.log (A k) (σ/2)) ≤ σ/2 ≤ k`
by `Nat.pow_le_pow_right` (needs `1 ≤ A k`, from `2 ≤ A k`) and
`Nat.pow_log_le_self` (needs `σ/2 ≠ 0`; if `σ/2 = 0` then `depth = 0` so
`j = 0` and `(A k)^0 = 1 ≤ k+1`). -/
theorem grow_le_of_le_depth {k σ j : ℕ} (hσ : σ ≤ k) (hj : j ≤ WalshPadding.depth (A k) σ) :
    grow (A k) j ≤ 2 * (k + 1) := by
  have hA : 2 ≤ A k := A_ge_two k
  have hpow : (A k) ^ j ≤ k + 1 := by
    by_cases hσ2 : σ / 2 = 0
    · have hd : WalshPadding.depth (A k) σ = 0 := by
        unfold WalshPadding.depth
        rw [hσ2]
        exact Nat.log_zero_right (A k)
      have hj0 : j = 0 := by omega
      rw [hj0, pow_zero]
      omega
    · calc (A k) ^ j ≤ (A k) ^ WalshPadding.depth (A k) σ :=
            Nat.pow_le_pow_right (by omega) hj
        _ = (A k) ^ Nat.log (A k) (σ / 2) := rfl
        _ ≤ σ / 2 := Nat.pow_log_le_self (A k) hσ2
        _ ≤ k + 1 := by omega
  unfold grow
  calc 2 * (A k) ^ j ≤ 2 * (k + 1) := Nat.mul_le_mul_left 2 hpow

/-- **Root clock growth:** eventually in `k`, for every `σ ≤ k / 2` and
every `j ≤ WalshPadding.depth (A k) σ`,

  `(clock K k σ j : ℝ) ≤ growthC K * (k+1) * 2^k * √(k+1) * (j+1) *
      Parent.rate k ^ j * (walshBatchWidth k) ^ widthExpD`

for every fixed `K`, with `widthExpD = 9` and
`growthC K = 8 * 2^9 * ((208 * terminal.factor + 8) +
384 * (113 * K + 8)) + 2` explicit.

Proof: `clock = rootTicks + (k+1) * span`, `rootTicks ≤ creditOf`
(`Nat.floor_le`, creditOf `≥ 0`).  Bound each factor of `creditOf`:
`fundedM` by `fundedM_le_explicit` and `(W k + 1)^9 ≤ (2 * W k)^9 =
2^9 * W k^9` (from `1 ≤ W k`); `span k σ ≤ 2 * 2^k` eventually
(`extent_le_of_budget` with room from `walshBatchWidth_pow_fits 1` and
`σ ≤ k/2`); `√(grow (A k) j) ≤ √(2 * (k+1)) ≤ 2 * √(k+1)`
(`grow_le_of_le_depth`, `Real.sqrt_le_sqrt`, `Real.sqrt_mul'`,
`√2 ≤ 2`, `√(k+1) ≥ 1` to absorb `√2` into the constant).
The additive term `(k+1) * span k σ ≤ (k+1) * 2 * 2^k` is absorbed
since every other factor in the target is `≥ 1`
(`√(k+1) ≥ 1`, `j+1 ≥ 1`, `rate k ≥ 1`, `W k ≥ 1`) and the constant
`growthC K` is at least twice the credit constant. -/
theorem clock_le_eventually (K : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (σ : ℕ), σ ≤ k / 2 → ∀ (j : ℕ),
      j ≤ WalshPadding.depth (A k) σ →
      (clock K k σ j : ℝ) ≤ (growthC K : ℝ) * (k + 1 : ℝ) * (2 : ℝ) ^ k *
        Real.sqrt (k + 1 : ℝ) * (j + 1 : ℝ) * Parent.rate k ^ j *
          (walshBatchWidth k : ℝ) ^ widthExpD := by
  filter_upwards [AdaptiveTape.walshBatchWidth_pow_fits 1, eventually_ge_atTop 1]
    with k hfit hk1 σ hσ j hj
  -- Notation.
  set Wk : ℕ := walshBatchWidth k with hWkdef
  have hWpos : 0 < Wk := AdaptiveTape.walshBatchWidth_pos k
  have hW1 : 1 ≤ Wk := hWpos
  have hσk : σ ≤ k := hσ.trans (Nat.div_le_self k 2)
  have hA2 : 2 ≤ A k := A_ge_two k
  have hrate1' : (1 : ℝ) ≤ Parent.rate k := Real.one_le_exp (by
    show (0 : ℝ) ≤ 200 * Real.sqrt (AdaptiveWalshPhysicalRate.tval k *
      Real.log (2 + AdaptiveWalshPhysicalRate.tval k))
    positivity)
  have hrate0 : (0 : ℝ) ≤ Parent.rate k := by linarith
  -- Span bound: `span k σ ≤ 2 * 2^k`.
  have hroom : Nat.log 2 k * Wk ≤ k - σ := by
    have hfit' : (Nat.log 2 k + 1) * Wk ≤ k / 2 := by
      have := hfit
      simpa [hWkdef] using this
    have h1 : Nat.log 2 k * Wk ≤ (Nat.log 2 k + 1) * Wk :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    omega
  have hspan : span k σ ≤ 2 * 2 ^ k := by
    have h := PhysicalWalsh.Pieces.extent_le_of_budget (A := walshArity k) (W := Wk)
      (k := k) (s := σ) ?_ hWpos hk1 hσk hroom
    · exact h
    · rw [← A_eq_walshArity]
      exact hA2
  have hspanR : (span k σ : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
    have h : (span k σ : ℝ) ≤ ((2 * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast hspan
    refine h.trans_eq ?_
    push_cast
    ring
  -- `√(grow (A k) j) ≤ 2 * √(k+1)`.
  have hgrow : grow (A k) j ≤ 2 * (k + 1) := grow_le_of_le_depth hσk hj
  have hsqrtgrow : Real.sqrt ((grow (A k) j : ℕ) : ℝ) ≤ 2 * Real.sqrt (k + 1 : ℝ) := by
    have h1 : Real.sqrt ((grow (A k) j : ℕ) : ℝ) ≤ Real.sqrt (2 * (k + 1) : ℝ) := by
      apply Real.sqrt_le_sqrt
      have : ((grow (A k) j : ℕ) : ℝ) ≤ ((2 * (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast hgrow
      refine this.trans_eq ?_
      push_cast
      ring
    have h2 : Real.sqrt (2 * ((k : ℝ) + 1)) = Real.sqrt 2 * Real.sqrt ((k : ℝ) + 1) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h3 : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num [Real.sqrt_eq_iff_eq_sq]]
      exact Real.sqrt_le_sqrt (by norm_num)
    calc Real.sqrt ((grow (A k) j : ℕ) : ℝ)
        ≤ Real.sqrt (2 * ((k : ℝ) + 1)) := h1
      _ = Real.sqrt 2 * Real.sqrt ((k : ℝ) + 1) := h2
      _ ≤ 2 * Real.sqrt (k + 1 : ℝ) :=
          mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
  -- `(W k + 1)^9 ≤ 2^9 * (W k)^9` in ℝ.
  have hW9 : (((walshBatchWidth k : ℝ) + 1) ^ 9) ≤ (2 : ℝ) ^ 9 * (Wk : ℝ) ^ 9 := by
    have hle : ((walshBatchWidth k : ℝ) + 1) ≤ 2 * (Wk : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Wk : ℝ) := by exact_mod_cast hW1
      have h2 : (walshBatchWidth k : ℝ) = (Wk : ℝ) := rfl
      rw [h2]
      linarith
    calc (((walshBatchWidth k : ℝ) + 1) ^ 9)
        ≤ (2 * (Wk : ℝ)) ^ 9 :=
          pow_le_pow_left₀ (by positivity) hle 9
      _ = (2 : ℝ) ^ 9 * (Wk : ℝ) ^ 9 := by rw [mul_pow]
  -- Funded multiplier bound, in the `C₀` form.
  set C₀ : ℕ := (208 * terminal.factor + 8) + 384 * (113 * K + 8) with hC₀def
  have hfunded := fundedM_le_explicit K k
  rw [← hC₀def] at hfunded
  -- `clock` decomposition and `rootTicks ≤ creditOf`.
  have hclock : (clock K k σ j : ℝ) =
      (rootTicks K k j (span k σ) : ℝ) + ((k : ℝ) + 1) * (span k σ : ℝ) := by
    unfold clock
    push_cast
    ring
  have hcredit_nonneg : 0 ≤ creditOf K k j (span k σ) := by
    unfold creditOf
    have hM : 0 ≤ Node.fundedM K k := Node.fundedM_nonneg K k
    positivity
  have hticks : (rootTicks K k j (span k σ) : ℝ) ≤ creditOf K k j (span k σ) := by
    unfold rootTicks
    exact_mod_cast Nat.floor_le hcredit_nonneg
  -- Bound `creditOf` by the target's credit part.
  have hcredit_le : creditOf K k j (span k σ) ≤
      ((C₀ : ℕ) : ℝ) * (k + 1 : ℝ) * (2 : ℝ) ^ 9 * ((Wk : ℝ) ^ 9) * (j + 1 : ℝ) *
        Parent.rate k ^ j * (2 * (2 : ℝ) ^ k) * (2 * Real.sqrt (k + 1 : ℝ)) := by
    unfold creditOf
    -- factors: fundedM * (j+1) * rate^j * (span * sqrt grow)
    have hMle : Node.fundedM K k ≤
        (C₀ : ℝ) * ((k : ℝ) + 1) * ((2 : ℝ) ^ 9 * (Wk : ℝ) ^ 9) := by
      refine hfunded.trans ?_
      have hnn1 : (0 : ℝ) ≤ (C₀ : ℝ) * ((k : ℝ) + 1) := by positivity
      exact mul_le_mul_of_nonneg_left hW9 hnn1
    have hspan_nn : (0 : ℝ) ≤ (span k σ : ℝ) := by positivity
    have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt ((grow (A k) j : ℕ) : ℝ) := Real.sqrt_nonneg _
    have hrate_nn : (0 : ℝ) ≤ Parent.rate k ^ j := pow_nonneg hrate0 j
    have hj1_nn : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    -- `creditOf = fundedM * (j+1) * rate^j * (span * sqrt)`, reassociate
    -- to apply one-factor-at-a-time monotonicity.
    have hstep1 : Node.fundedM K k * ((j : ℝ) + 1) * Parent.rate k ^ j *
          ((span k σ : ℝ) * Real.sqrt ((grow (A k) j : ℕ) : ℝ))
        ≤ ((C₀ : ℝ) * ((k : ℝ) + 1) * ((2 : ℝ) ^ 9 * (Wk : ℝ) ^ 9)) *
            ((j : ℝ) + 1) * Parent.rate k ^ j *
            ((span k σ : ℝ) * Real.sqrt ((grow (A k) j : ℕ) : ℝ)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMle hj1_nn) hrate_nn)
        (mul_nonneg hspan_nn hsqrt_nn)
    refine hstep1.trans ?_
    -- now bound span, then sqrt, in the last factor
    have hlast : (span k σ : ℝ) * Real.sqrt ((grow (A k) j : ℕ) : ℝ) ≤
        (2 * (2 : ℝ) ^ k) * (2 * Real.sqrt (k + 1 : ℝ)) :=
      mul_le_mul hspanR hsqrtgrow hsqrt_nn (by positivity)
    have hpre0 : (0 : ℝ) ≤ (C₀ : ℝ) * ((k : ℝ) + 1) * ((2 : ℝ) ^ 9 * (Wk : ℝ) ^ 9) := by positivity
    have hpre_nn : (0 : ℝ) ≤ ((C₀ : ℝ) * ((k : ℝ) + 1) * ((2 : ℝ) ^ 9 * (Wk : ℝ) ^ 9)) *
        ((j : ℝ) + 1) * Parent.rate k ^ j := mul_nonneg (mul_nonneg hpre0 hj1_nn) hrate_nn
    calc ((C₀ : ℝ) * ((k : ℝ) + 1) * ((2 : ℝ) ^ 9 * (Wk : ℝ) ^ 9)) *
          ((j : ℝ) + 1) * Parent.rate k ^ j *
          ((span k σ : ℝ) * Real.sqrt ((grow (A k) j : ℕ) : ℝ))
        ≤ ((C₀ : ℝ) * ((k : ℝ) + 1) * ((2 : ℝ) ^ 9 * (Wk : ℝ) ^ 9)) *
            ((j : ℝ) + 1) * Parent.rate k ^ j *
            ((2 * (2 : ℝ) ^ k) * (2 * Real.sqrt (k + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hlast hpre_nn
      _ = ((C₀ : ℕ) : ℝ) * (k + 1 : ℝ) * (2 : ℝ) ^ 9 * ((Wk : ℝ) ^ 9) * (j + 1 : ℝ) *
            Parent.rate k ^ j * (2 * (2 : ℝ) ^ k) * (2 * Real.sqrt (k + 1 : ℝ)) := by ring
  -- The additive term `(k+1) * span`.
  have htail : ((k : ℝ) + 1) * (span k σ : ℝ) ≤
      ((C₀ : ℕ) : ℝ) * (k + 1 : ℝ) * (2 : ℝ) ^ 9 * ((Wk : ℝ) ^ 9) * (j + 1 : ℝ) *
        Parent.rate k ^ j * (2 * (2 : ℝ) ^ k) * (2 * Real.sqrt (k + 1 : ℝ)) := by
    have hrate1 : (1 : ℝ) ≤ Parent.rate k ^ j := by
      have hr : 1 ≤ Parent.rate k := Real.one_le_exp (by
        show (0 : ℝ) ≤ 200 * Real.sqrt (AdaptiveWalshPhysicalRate.tval k *
          Real.log (2 + AdaptiveWalshPhysicalRate.tval k))
        positivity)
      exact one_le_pow₀ hr
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := by
      rw [Real.one_le_sqrt]
      have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have hW91 : (1 : ℝ) ≤ (2 : ℝ) ^ 9 * ((Wk : ℝ) ^ 9) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 9 := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ (Wk : ℝ) ^ 9 := one_le_pow₀ (by exact_mod_cast hW1)
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ (2 : ℝ) ^ 9 * (Wk : ℝ) ^ 9 :=
            mul_le_mul h1 h2 (by norm_num) (by positivity)
    have hC01 : (1 : ℝ) ≤ (C₀ : ℝ) := by
      have hC₀pos : 0 < C₀ := by omega
      exact_mod_cast hC₀pos
    -- `(k+1) * span ≤ (k+1) * (2 * 2^k) ≤ C₀*(k+1)*2^9*W^9*(j+1)*rate^j*(2*2^k)*(2*√(k+1))`
    calc ((k : ℝ) + 1) * (span k σ : ℝ)
        ≤ ((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hspanR (by positivity)
      _ = 1 * ((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k) * 1 * 1 * 1 * 1 * 1 * 1 := by ring
      _ ≤ ((C₀ : ℕ) : ℝ) * (k + 1 : ℝ) * (2 : ℝ) ^ 9 * ((Wk : ℝ) ^ 9) * (j + 1 : ℝ) *
            Parent.rate k ^ j * (2 * (2 : ℝ) ^ k) * (2 * Real.sqrt (k + 1 : ℝ)) := by
          -- monotone in each of the seven `1` factors, all nonnegative
          have e1 : (1 : ℝ) ≤ ((C₀ : ℕ) : ℝ) := hC01
          have e2 : (1 : ℝ) ≤ (2 : ℝ) ^ 9 := one_le_pow₀ (by norm_num)
          have e3 : (1 : ℝ) ≤ (Wk : ℝ) ^ 9 := one_le_pow₀ (by exact_mod_cast hW1)
          have e4 : (1 : ℝ) ≤ (j : ℝ) + 1 := hj1
          have e5 : (1 : ℝ) ≤ Parent.rate k ^ j := hrate1
          have e6 : (1 : ℝ) ≤ 2 := by norm_num
          have e7 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := hsqrt1
          have nn : (0 : ℝ) ≤ ((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k) := by positivity
          -- stepwise: multiply the bound by one `≥1` factor at a time
          have s1 : (1 : ℝ) * (((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k)) ≤
              ((C₀ : ℕ) : ℝ) * (((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_right e1 nn
          have s2 : ((C₀ : ℕ) : ℝ) * (((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k)) ≤
              ((C₀ : ℕ) : ℝ) * (((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k)) * (2 : ℝ) ^ 9 :=
            le_mul_of_one_le_right (by positivity) e2
          have s3 : ((C₀ : ℕ) : ℝ) * (((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k)) * (2 : ℝ) ^ 9 ≤
              ((C₀ : ℕ) : ℝ) * (((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k)) * (2 : ℝ) ^ 9 *
                ((Wk : ℝ) ^ 9) :=
            le_mul_of_one_le_right (by positivity) e3
          have s4 : ((C₀ : ℕ) : ℝ) * (((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k)) * (2 : ℝ) ^ 9 *
                ((Wk : ℝ) ^ 9) ≤
              ((C₀ : ℕ) : ℝ) * (((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k)) * (2 : ℝ) ^ 9 *
                ((Wk : ℝ) ^ 9) * ((j : ℝ) + 1) :=
            le_mul_of_one_le_right (by positivity) e4
          have s5 : ((C₀ : ℕ) : ℝ) * (((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k)) * (2 : ℝ) ^ 9 *
                ((Wk : ℝ) ^ 9) * ((j : ℝ) + 1) ≤
              ((C₀ : ℕ) : ℝ) * (((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k)) * (2 : ℝ) ^ 9 *
                ((Wk : ℝ) ^ 9) * ((j : ℝ) + 1) * Parent.rate k ^ j :=
            le_mul_of_one_le_right (by positivity) e5
          have s6 : ((C₀ : ℕ) : ℝ) * (((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k)) * (2 : ℝ) ^ 9 *
                ((Wk : ℝ) ^ 9) * ((j : ℝ) + 1) * Parent.rate k ^ j ≤
              ((C₀ : ℕ) : ℝ) * (((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k)) * (2 : ℝ) ^ 9 *
                ((Wk : ℝ) ^ 9) * ((j : ℝ) + 1) * Parent.rate k ^ j * 2 :=
            le_mul_of_one_le_right (by positivity) e6
          have s7 : ((C₀ : ℕ) : ℝ) * (((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k)) * (2 : ℝ) ^ 9 *
                ((Wk : ℝ) ^ 9) * ((j : ℝ) + 1) * Parent.rate k ^ j * 2 ≤
              ((C₀ : ℕ) : ℝ) * (((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k)) * (2 : ℝ) ^ 9 *
                ((Wk : ℝ) ^ 9) * ((j : ℝ) + 1) * Parent.rate k ^ j * 2 *
                Real.sqrt ((k : ℝ) + 1) :=
            le_mul_of_one_le_right (by positivity) e7
          have chain := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))
          have hL : (1 : ℝ) * ((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k) * 1 * 1 * 1 * 1 * 1 * 1
              = 1 * (((k : ℝ) + 1) * (2 * (2 : ℝ) ^ k)) := by ring
          rw [hL]
          exact chain.trans_eq (by ring)
  -- Combine: `clock ≤ creditOf-bound + tail-bound = 2 * creditOf-bound`,
  -- and `growthC K = 8 * 2^9 * C₀ + 2` absorbs both
  -- copies since every factor in the bound is nonnegative.
  have htarget_nn : (0 : ℝ) ≤ ((C₀ : ℕ) : ℝ) * (k + 1 : ℝ) * (2 : ℝ) ^ 9 *
      ((Wk : ℝ) ^ 9) * (j + 1 : ℝ) * Parent.rate k ^ j * (2 * (2 : ℝ) ^ k) *
        (2 * Real.sqrt (k + 1 : ℝ)) := by
    have a1 : (0 : ℝ) ≤ ((C₀ : ℕ) : ℝ) * ((k : ℝ) + 1) := by positivity
    have a2 : (0 : ℝ) ≤ (2 : ℝ) ^ 9 := by positivity
    have a3 : (0 : ℝ) ≤ (Wk : ℝ) ^ 9 := by positivity
    have a4 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    have a5 : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ k := by positivity
    have a6 : (0 : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) + 1) := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg a1 a2) a3) a4) (pow_nonneg hrate0 j)) a5) a6
  have hclock_le : (clock K k σ j : ℝ) ≤
      2 * (((C₀ : ℕ) : ℝ) * (k + 1 : ℝ) * (2 : ℝ) ^ 9 * ((Wk : ℝ) ^ 9) * (j + 1 : ℝ) *
        Parent.rate k ^ j * (2 * (2 : ℝ) ^ k) * (2 * Real.sqrt (k + 1 : ℝ))) := by
    rw [hclock]
    calc (rootTicks K k j (span k σ) : ℝ) + ((k : ℝ) + 1) * (span k σ : ℝ)
        ≤ (((C₀ : ℕ) : ℝ) * (k + 1 : ℝ) * (2 : ℝ) ^ 9 * ((Wk : ℝ) ^ 9) * (j + 1 : ℝ) *
            Parent.rate k ^ j * (2 * (2 : ℝ) ^ k) * (2 * Real.sqrt (k + 1 : ℝ))) +
          (((C₀ : ℕ) : ℝ) * (k + 1 : ℝ) * (2 : ℝ) ^ 9 * ((Wk : ℝ) ^ 9) * (j + 1 : ℝ) *
            Parent.rate k ^ j * (2 * (2 : ℝ) ^ k) * (2 * Real.sqrt (k + 1 : ℝ))) :=
          add_le_add (hticks.trans hcredit_le) htail
      _ = 2 * (((C₀ : ℕ) : ℝ) * (k + 1 : ℝ) * (2 : ℝ) ^ 9 * ((Wk : ℝ) ^ 9) * (j + 1 : ℝ) *
            Parent.rate k ^ j * (2 * (2 : ℝ) ^ k) * (2 * Real.sqrt (k + 1 : ℝ))) := by ring
  refine hclock_le.trans ?_
  -- `2 * (C₀ * … * (2 * 2^k) * (2 * √…)) = (8 * 2^9 * C₀) * (k+1) * 2^k * √…`
  -- and `8 * 2^9 * C₀ ≤ growthC K` by definition
  -- (`growthC K = 8 * 2^9 * C₀ + 2`).
  have hC₀eq : (C₀ : ℕ) = (208 * terminal.factor + 8) + 384 * (113 * K + 8) := rfl
  have hgrowC : (growthC K : ℝ) =
      8 * (2 : ℝ) ^ 9 * (C₀ : ℝ) + 2 := by
    unfold growthC
    rw [← hC₀eq]
    push_cast
    ring
  have hcoef : (8 : ℝ) * (2 : ℝ) ^ 9 * (C₀ : ℝ) ≤ (growthC K : ℝ) * 1 := by
    rw [hgrowC, mul_one]
    have h2nn : (0 : ℝ) ≤ 2 := by norm_num
    linarith
  -- unfold the target and finish by reassociation + coefficient bound
  have htarget_eq : (growthC K : ℝ) * (k + 1 : ℝ) * (2 : ℝ) ^ k *
        Real.sqrt (k + 1 : ℝ) * (j + 1 : ℝ) * Parent.rate k ^ j *
          (walshBatchWidth k : ℝ) ^ widthExpD
      = (growthC K : ℝ) * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) * ((j : ℝ) + 1) *
          Parent.rate k ^ j * (2 : ℝ) ^ k * (Wk : ℝ) ^ 9 := by
    unfold widthExpD
    ring
  rw [htarget_eq]
  have hfactor_nn : (0 : ℝ) ≤ ((k : ℝ) + 1) * ((j : ℝ) + 1) * Parent.rate k ^ j *
      (2 : ℝ) ^ k * (Wk : ℝ) ^ 9 * Real.sqrt ((k : ℝ) + 1) := by
    have b1 : (0 : ℝ) ≤ ((k : ℝ) + 1) * ((j : ℝ) + 1) := by positivity
    have b2 : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    have b3 : (0 : ℝ) ≤ (Wk : ℝ) ^ 9 := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg b1 (pow_nonneg hrate0 j)) b2) b3) (Real.sqrt_nonneg _)
  calc 2 * (((C₀ : ℕ) : ℝ) * (k + 1 : ℝ) * (2 : ℝ) ^ 9 * ((Wk : ℝ) ^ 9) * (j + 1 : ℝ) *
          Parent.rate k ^ j * (2 * (2 : ℝ) ^ k) * (2 * Real.sqrt (k + 1 : ℝ)))
      = ((8 : ℝ) * (2 : ℝ) ^ 9 * (C₀ : ℝ)) *
          (((k : ℝ) + 1) * ((j : ℝ) + 1) * Parent.rate k ^ j * (2 : ℝ) ^ k *
            (Wk : ℝ) ^ 9 * Real.sqrt ((k : ℝ) + 1)) := by ring
    _ ≤ ((growthC K : ℝ) * 1) *
          (((k : ℝ) + 1) * ((j : ℝ) + 1) * Parent.rate k ^ j * (2 : ℝ) ^ k *
            (Wk : ℝ) ^ 9 * Real.sqrt ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hcoef hfactor_nn
    _ = (growthC K : ℝ) * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) * ((j : ℝ) + 1) *
          Parent.rate k ^ j * (2 : ℝ) ^ k * (Wk : ℝ) ^ 9 := by ring

#print axioms fundedM_le_explicit
#print axioms grow_le_of_le_depth
#print axioms clock_le_eventually
end
end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

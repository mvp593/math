/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitHeadroom
import AdaptiveWalshVisitBaseBudget
import AdaptiveWalshVisitStepBudget

/-! # Funded tie: `Node.close` with explicit `M, D` and concrete step costs

This file combines the three funded ingredients into one application of
`Node.close` (`AdaptiveWalshVisitTie`):

* small (level-zero) nodes: `BaseReady` is derived from the explicit
  component bound `Node.InputBound` via
  `Node.baseReady_of_inputBound` (`AdaptiveWalshVisitHeadroom`), using the
  terminal endpoint equality `n.y = finished (stridedEquiv …) n.x`, the
  component width `n.s.w = componentBits n.k`, and the count guards; the
  two budget inequalities come from `Node.base_enough`
  (`AdaptiveWalshVisitBaseBudget`) fed by `base_budget_eventually`
  (instantiated below the explicit threshold `K0` via
  `baseBudget_threshold`);
* positive-level nodes: the concrete execution premise `FundedStep`
  replaces the abstract `Node.Step` cost hypotheses by the explicit work
  `K * (trace.length + 1) * volume` and the explicit peak
  `parent frame + K * volume` (the `K * volume` overhead additive on the
  parent frame).  The numerical domination is
  `AdaptiveWalshVisitStepBudget.step_work_le` / `frame_cover`;
  the `Ordered` premise and the actual execution clause are kept verbatim.

The chosen multipliers dominate both the base factor and the step budget:
`fundedM K k = max (baseFactor k) (stepM K k)` (real) and
`fundedD K k = max (baseFactor k) (frameD K k)`.  No other admissions are
introduced: the only remaining hypotheses are the actual `Ordered` list,
the child permits / execution of the concrete step, and the per-`ok`-node
guards (width, input bound, endpoint equality, count bounds, `K0 ≤ n.k`). -/
namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
noncomputable section

namespace Node

/-- Funded time multiplier: dominates both `baseFactor` (level-zero cost)
and `stepM K` (positive-level ordinary work). -/
def fundedM (K k : ℕ) : ℝ :=
  max ((baseFactor k : ℕ) : ℝ) (AdaptiveWalshVisitStepBudget.stepM K k)

/-- Funded frame multiplier: dominates both `baseFactor` (level-zero frame)
and `frameD K` (positive-level frame, covering `K * volume + 2`). -/
def fundedD (K k : ℕ) : ℕ :=
  max (baseFactor k) (AdaptiveWalshVisitStepBudget.frameD K k)

theorem fundedM_nonneg (K k : ℕ) : 0 ≤ fundedM K k :=
  le_trans (AdaptiveWalshVisitStepBudget.stepM_nonneg K k) (le_max_right _ _)

theorem baseFactor_le_fundedM (K k : ℕ) : ((baseFactor k : ℕ) : ℝ) ≤ fundedM K k :=
  le_max_left _ _

theorem stepM_le_fundedM (K k : ℕ) :
    AdaptiveWalshVisitStepBudget.stepM K k ≤ fundedM K k :=
  le_max_right _ _

theorem baseFactor_le_fundedD (K k : ℕ) : baseFactor k ≤ fundedD K k :=
  le_max_left _ _

theorem frameD_le_fundedD (K k : ℕ) :
    AdaptiveWalshVisitStepBudget.frameD K k ≤ fundedD K k :=
  le_max_right _ _

/-- `frame` is monotone in the multiplier function (pointwise at `n.k`). -/
theorem frame_mono {D₁ D₂ : ℕ → ℕ} (h : ∀ k, D₁ k ≤ D₂ k) (n : Node) :
    n.frame D₁ ≤ n.frame D₂ := by
  unfold frame
  exact Nat.mul_le_mul_right _ (h n.k)

/-- The level-zero budget `base_budget_eventually`, unpacked at an explicit
threshold: for all `k ≥ K0` the eventual estimate holds for every node of
that `k` with component width and the two count guards. -/
theorem baseBudget_threshold :
    ∃ K0 : ℕ, ∀ k ≥ K0, ∀ n : Node, n.k = k → n.s.level = 0 →
      n.s.w = componentBits k → 2 ^ (k / 2) ≤ count (A k) n.s →
      count (A k) n.s ≤ 2 ^ (2 * k) →
      n.baseCost + 8 ≤ baseFactor k * count (A k) n.s :=
  Filter.eventually_atTop.mp base_budget_eventually

/-- Small case of `Node.close` for the funded multipliers, from the explicit
guards: component width, the input bound `InputBound`, the terminal endpoint
equality, and the level-zero budget inequality.  `BaseReady` comes from
`baseReady_of_inputBound`; the tick/frame inequalities from `base_enough`. -/
theorem small_of_guards {K : ℕ} {n : Node} (hz : n.s.level = 0)
    (hw : n.s.w = componentBits n.k) (hb : n.InputBound)
    (hy : n.y = finished (stridedEquiv (A n.k) n.s hz) n.x)
    (hbudget : n.baseCost + 8 ≤ baseFactor n.k * count (A n.k) n.s) :
    n.BaseReady hz ∧ n.baseCost + 8 ≤ n.ticks (fundedM K) ∧
      n.baseCost + 2 ≤ 2 * n.frame (fundedD K) :=
  ⟨n.baseReady_of_inputBound hz hw hb hy,
    base_enough hz hbudget (baseFactor_le_fundedM K n.k)
      (baseFactor_le_fundedD K n.k)⟩

/-- Concrete positive-level step premise with explicit costs, replacing the
cost hypotheses of `Node.Step`:

* the ordered job list `qs` and the `ok` closure on its nodes are kept;
* the ordinary work is exactly `K * (trace.length + 1) * volume` of the
  parent trace;
* the execution peak is the parent frame plus the `K * volume` overhead,
  additive on the parent frame (child permits are charged at the parent
  frame `n.frame (fundedD K)`, as in `Node.Step`). -/
def FundedStep (ok : Node → Prop) (K : ℕ) (cmd : Cmd) : Prop :=
  ∀ n, ok n → ∀ hl : 0 < n.s.level, ∃ qs : List Job,
    (n.parent hl).Ordered qs ∧ (∀ j ∈ qs, ok j.node) ∧
    ∀ (body : Cmd) (env : Env),
    (∀ j ∈ qs, ∀ r b, DeckCap b r → BoundedFits (body :: env) body
      (pile 0 j.query r) (pile 0 j.reply r) (j.node.ticks (fundedM K))
        (b + n.frame (fundedD K)) (n.frame (fundedD K))) →
    ∀ r b, DeckCap b r → BoundedFits (body :: env) cmd
      (pile 0 n.input r) (pile 0 n.output r)
      (K * ((n.parent hl).trace.length + 1) * (n.parent hl).volume +
        (qs.map (fun j => j.node.ticks (fundedM K))).sum)
      (b + (n.frame (fundedD K) + K * (n.parent hl).volume))
      (n.frame (fundedD K) + K * (n.parent hl).volume)

/-- `FundedStep` implies `Node.Step` for the funded multipliers: the work
inequality is `step_work_le` transported along `stepM K ≤ fundedM K`, the
reserve `2 ≤ frame` and the peak comparison come from `frame_cover`
transported along `frameD K ≤ fundedD K`.  The `Ordered` premise, the `ok`
closure and the execution clause are unchanged. -/
theorem fundedStep {ok : Node → Prop} {K : ℕ} {cmd : Cmd}
    (hexec : FundedStep ok K cmd) : Step ok (fundedM K) (fundedD K) cmd := by
  intro n hn hl
  obtain ⟨qs, hord, hvalid, hex⟩ := hexec n hn hl
  have hframe : K * (n.parent hl).volume + 2 ≤ n.frame (fundedD K) ∧
      2 ≤ n.frame (fundedD K) := by
    obtain ⟨hcov, hres⟩ := AdaptiveWalshVisitStepBudget.frame_cover K n hl
    exact ⟨hcov.trans (frame_mono (fun k => frameD_le_fundedD K k) n),
      hres.trans (frame_mono (fun k => frameD_le_fundedD K k) n)⟩
  have hwork : ((K * ((n.parent hl).trace.length + 1) * (n.parent hl).volume + 8 : ℕ) : ℝ) ≤
      fundedM K n.k * Parent.weight n.k n.s := by
    refine (AdaptiveWalshVisitStepBudget.step_work_le K (n.parent hl)).trans ?_
    exact mul_le_mul_of_nonneg_right (stepM_le_fundedM K n.k)
      (by unfold Parent.weight; positivity)
  refine ⟨qs, K * ((n.parent hl).trace.length + 1) * (n.parent hl).volume,
    hord, hvalid, hwork, hframe.2, ?_⟩
  intro body env hchild r b hr
  exact (hex body env hchild r b hr).mono le_rfl (by omega) (by omega)

/-- **Funded tie.**  One tied command for every `ok` node, with the funded
multipliers `fundedM K`, `fundedD K`, from the concrete step premise
`FundedStep` (explicit `K * (trace.length+1) * volume` work,
`K * volume` overhead additive on the parent frame, actual execution and
`Ordered` premises kept) and the explicit per-`ok`-node guards: component
width, `InputBound`, terminal endpoint equality, the two count guards, and
`K0 ≤ n.k` for the threshold of `base_budget_eventually`. -/
theorem funded_close {ok : Node → Prop} {K K0 : ℕ} {cmd : Cmd}
    (hexec : FundedStep ok K cmd)
    (hk0 : ∀ k ≥ K0, ∀ n : Node, n.k = k → n.s.level = 0 →
      n.s.w = componentBits k →
      2 ^ (k / 2) ≤ count (A k) n.s → count (A k) n.s ≤ 2 ^ (2 * k) →
      n.baseCost + 8 ≤ baseFactor k * count (A k) n.s)
    (hguard : ∀ n, ok n → ∀ hz : n.s.level = 0,
      n.s.w = componentBits n.k ∧ n.InputBound ∧
      n.y = finished (stridedEquiv (A n.k) n.s hz) n.x ∧
      2 ^ (n.k / 2) ≤ count (A n.k) n.s ∧
      count (A n.k) n.s ≤ 2 ^ (2 * n.k) ∧ K0 ≤ n.k)
    (n : Node) (hn : ok n) (env : Env) (r : Deck) (b : ℕ) (hr : DeckCap b r) :
    BoundedFits env (.tie (decodeBit terminal.command cmd))
      (pile 0 n.query r) (pile 0 n.output r)
      (n.ticks (fundedM K) + 1) (b + 2 * n.frame (fundedD K))
      (2 * n.frame (fundedD K)) := by
  refine close (fundedStep hexec) (fundedM_nonneg K) ?_ n hn env r b hr
  intro m hm hz
  obtain ⟨hw, hb, hy, hlo, hhi, hlarge⟩ := hguard m hm hz
  exact small_of_guards hz hw hb hy
    (hk0 m.k hlarge m rfl hz hw hlo hhi)

#print axioms baseBudget_threshold
#print axioms small_of_guards
#print axioms fundedStep
#print axioms funded_close
end Node
end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

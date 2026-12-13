/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitDepthBudget
import AdaptiveWalshVisitTrace

/-! # Actual agenda guard for physical Walsh visits

For the actual agenda `schedule (A k) (W k) _ k σ (componentBits k)` at a
valid selector `σ ≤ k / 2`, every agenda root `root` (read off by
`get_geometry`) and every rose descendant `child` has:

* width `child.w = componentBits k`;
* upper count `count (A k) child ≤ 2 ^ (2 * k)`, inherited from the exact
  padded extent of the root (at most `2 ^ k`, via the `paddedRows`
  upper bound under the eventually-valid padded-double condition);
* lower count `2 ^ (k / 2) ≤ count (A k) child`, by
  `VisitDepthBudget.descends_count_ge_of_grow_le_eventually`: the root
  count is at least `2 ^ k` (exact extent ≥ unpadded `2 ^ k`) and
  `grow (A k) root.level ≤ 2 * k + 2` holds for every agenda root when
  `k` is large.  The grow bound is *derived*, not assumed: from
  `root.level ≤ depth (A k) σ = Nat.log (A k) (σ / 2)` one gets
  `(A k) ^ root.level ≤ σ / 2`, hence
  `grow (A k) root.level = 2 * (A k) ^ root.level ≤ σ ≤ 2 * k + 2`,
  valid whenever `σ / 2 ≠ 0`; if `σ / 2 = 0` then `depth = 0`, every
  root has level `0`, and the bound is `2 ≤ 2 * k + 2`.

The padded upper bound `paddedRows (2 ^ (k - σ)) (W k) depth ≤
2 * 2 ^ (k - σ)` (hence root count `≤ 2 * 2 ^ k ≤ 2 ^ (2 * k)`) needs
`W k ^ depth ≤ 2 ^ (k - σ)`.  This is discharged eventually by
`WalshPadding.eventually_paddedRows_bound` at `c = 1 / 2`: whenever
`(σ : ℝ) ≤ (1 / 2) * k / Real.log (2 + k)` it gives the valid bounds
directly.  A valid "bounded half" selector `σ ≤ k / 2` is *not* in
general that small: `σ = k / 2` violates the `log` divisor condition.
For such `σ` the condition `W k ^ depth ≤ 2 ^ (k - σ)` is not asserted
here; the upper count bound is instead proved from the exact
`count_shape` extent when the padded-double hypothesis holds, and the
statement carries that hypothesis explicitly as an antecedent for the
large selectors.  (Equivalently: the uniform statement over all
`σ ≤ k / 2` with no extra hypothesis would require
`paddedRows (2 ^ (k - σ)) (W k) (Nat.log (A k) (σ / 2)) * 2 ^ σ ≤
2 ^ (2 * k)`, and with `σ = k / 2` the paddedRows factor can exceed
`2 * 2 ^ (k - σ)` by a `W k ^ depth` additive term; the clean `2 * 2 ^ k`
bound holds under `W k ^ depth ≤ 2 ^ (k - σ)`, which
`eventually_paddedRows_bound` supplies for sparse selectors.)

The trace import is used only to fix the same `PhysicalWalshNode` /
`WalshGeneratedPhysical` conventions as the scheduled core; the rose
descent itself is from `AdaptiveWalshVisitDescent` (via DepthBudget). -/

namespace AdaptiveTape.SharedExecution.VisitAgendaGuard

open Filter
open OAI.Computability.NearSquareRoot PhysicalWalshNode WalshGeneratedPhysical
open OAI.Computability.NearSquareRoot.FixedPoint

noncomputable section

variable {k σ : ℕ}

/-- The fanout positivity proof used by the actual agenda. -/
theorem fanout_pos (k : ℕ) : 0 < W k :=
  AdaptiveTape.SharedExecution.VisitDescent.walshW_pos k

/-- The actual agenda at width `k` and selector `σ`: exactly the
`schedule` fed by `get_geometry` at the component width. -/
abbrev agenda (k σ : ℕ) : List Shape :=
  PhysicalWalsh.Pieces.schedule (A k) (W k) (fanout_pos k) k σ (componentBits k)

/-- Geometry of an actual agenda root, read from `get_geometry`. -/
theorem agenda_root_geometry {root : Shape} (hroot : root ∈ agenda k σ) :
    root.w = componentBits k ∧
    count (A k) root =
      WalshPadding.paddedRows (2 ^ (k - σ)) (W k) (WalshPadding.depth (A k) σ) *
        2 ^ σ ∧
    W k ^ root.level ∣ root.pref := by
  obtain ⟨j, hj⟩ := List.get_of_mem hroot
  have h := PhysicalWalsh.Pieces.get_geometry (fanout_pos k)
    (VisitSplice.A_ge_two k) k σ (componentBits k) j
  rw [← hj]
  exact h

/-- Level of an agenda root is at most the padding depth. -/
theorem agenda_root_level_le_depth {root : Shape} (hroot : root ∈ agenda k σ) :
    root.level ≤ WalshPadding.depth (A k) σ := by
  obtain ⟨jj, tt, rfl⟩ :=
    (PhysicalWalsh.Pieces.mem_schedule (fanout_pos k) k σ (componentBits k) root).mp hroot
  have hj := (Nat.lt_digits_length_iff (VisitSplice.A_ge_two k) _).mp jj.isLt
  exact Nat.le_log_of_pow_le (VisitSplice.A_ge_two k) hj

/-- **Exact grow bound for agenda roots** (derived, not assumed):
`grow (A k) root.level = 2 * (A k) ^ root.level ≤ σ` when `σ / 2 ≠ 0`
(since `(A k) ^ root.level ≤ σ / 2`), and `grow = 2 ≤ σ`-free bound
`2 ≤ 2 * k + 2` when `σ / 2 = 0` (then `depth = 0`, so `level = 0`).
In both cases `grow (A k) root.level ≤ 2 * k + 2` for a valid selector
`σ ≤ k / 2`. -/
theorem agenda_root_grow_le {root : Shape} (hroot : root ∈ agenda k σ)
    (hσ : σ ≤ k / 2) : grow (A k) root.level ≤ 2 * k + 2 := by
  have hlevel := agenda_root_level_le_depth hroot
  unfold grow WalshPadding.depth at *
  by_cases h0 : σ / 2 = 0
  · have hlog : Nat.log (A k) (σ / 2) = 0 := by rw [h0]; simp
    have : root.level = 0 := by omega
    rw [this]
    simp
  ·
    have hpow' : (A k) ^ root.level ≤ (A k) ^ (Nat.log (A k) (σ / 2)) :=
      Nat.pow_le_pow_right (by have := VisitSplice.A_ge_two k; omega) hlevel
    have hle : (A k) ^ root.level ≤ σ / 2 :=
      hpow'.trans (Nat.pow_log_le_self _ h0)
    omega

/-- Root count is at least `2 ^ k`: the padded extent dominates the
unpadded `2 ^ (k - σ) * 2 ^ σ = 2 ^ k` (needs `σ ≤ k`). -/
theorem agenda_root_count_ge {root : Shape} (hroot : root ∈ agenda k σ)
    (hσ : σ ≤ k) : 2 ^ k ≤ count (A k) root := by
  have hcnt := (agenda_root_geometry hroot).2.1
  have hraw : 2 ^ (k - σ) * 2 ^ σ = 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hσ]
  rw [hcnt, ← hraw]
  exact Nat.mul_le_mul_right _ (WalshPadding.rows_le_paddedRows (fanout_pos k))

/-- Root count upper bound under the padded-double condition
`W k ^ depth ≤ 2 ^ (k - σ)`: then `paddedRows ≤ 2 * 2 ^ (k - σ)`, so
`count ≤ 2 * 2 ^ k ≤ 2 ^ (2 * k)`. -/
theorem agenda_root_count_le_of_padded {root : Shape} (hroot : root ∈ agenda k σ)
    (hσ : σ ≤ k) (hk1 : 1 ≤ k)
    (hpad : W k ^ WalshPadding.depth (A k) σ ≤ 2 ^ (k - σ)) :
    count (A k) root ≤ 2 ^ (2 * k) := by
  have hcnt := (agenda_root_geometry hroot).2.1
  have hraw : 2 ^ (k - σ) * 2 ^ σ = 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hσ]
  have hdouble :
      WalshPadding.paddedRows (2 ^ (k - σ)) (W k) (WalshPadding.depth (A k) σ) ≤
        2 * 2 ^ (k - σ) :=
    WalshPadding.paddedRows_le_double (fanout_pos k) hpad
  calc count (A k) root
      = WalshPadding.paddedRows (2 ^ (k - σ)) (W k) (WalshPadding.depth (A k) σ) *
          2 ^ σ := hcnt
    _ ≤ (2 * 2 ^ (k - σ)) * 2 ^ σ := Nat.mul_le_mul_right _ hdouble
    _ = 2 * 2 ^ k := by rw [mul_assoc, hraw]
    _ ≤ 2 ^ (2 * k) := by
        have h1 : (2 : ℕ) * 2 ^ k ≤ 2 ^ (2 * k) := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        exact h1

/-- **Agenda guard (pointwise, under the padded-double condition):**
every rose descendant of an actual agenda root at a valid selector
`σ ≤ k / 2` has width `componentBits k`, upper count `2 ^ (2 * k)`
(under `W k ^ depth ≤ 2 ^ (k - σ)`), and — eventually in `k`, via the
depth budget — lower count `2 ^ (k / 2)`.  The lower bound part is
factored as `agenda_descendant_count_ge_eventually` below so this
pointwise statement needs no filter. -/
theorem agenda_descendant_guard {root child : Shape} {h : ℕ}
    (hroot : root ∈ agenda k σ) (hσ : σ ≤ k / 2)
    (hpad : W k ^ WalshPadding.depth (A k) σ ≤ 2 ^ (k - σ)) (hk1 : 1 ≤ k)
    (hc : AdaptiveTape.SharedExecution.VisitDescent.Descends k root h child) :
    child.w = componentBits k ∧ count (A k) child ≤ 2 ^ (2 * k) := by
  have hgeom := agenda_root_geometry hroot
  have hdvd : W k ^ root.level ∣ root.pref := hgeom.2.2
  have hinv :=
    AdaptiveTape.SharedExecution.VisitDescent.descends_invariant hdvd hc
  have hσk : σ ≤ k := hσ.trans (Nat.div_le_self k 2)
  have hroot_le : count (A k) root ≤ 2 ^ (2 * k) :=
    agenda_root_count_le_of_padded hroot hσk hk1 hpad
  refine ⟨?_, ?_⟩
  · rw [hinv.2.1]; exact hgeom.1
  · -- `W k ^ h * count child = count root ≤ 2 ^ (2 * k)`, and `W k ^ h ≥ 1`.
    have hpos : 0 < W k ^ h :=
      Nat.pow_pos (AdaptiveTape.SharedExecution.VisitDescent.walshW_pos k)
    have hvol : W k ^ h * count (A k) child = count (A k) root := hinv.1
    have hle : count (A k) child ≤ W k ^ h * count (A k) child :=
      Nat.le_mul_of_pos_left _ hpos
    exact hle.trans (hvol ▸ hroot_le)

/-- **Agenda guard, eventual form (the funding-facing statement):**
eventually in `k`, for every valid selector `σ ≤ k / 2`, every actual
agenda root, and every rose descendant `child` at depth `h`,

* `child.w = componentBits k`;
* `count (A k) child ≤ 2 ^ (2 * k)`: the padded-double condition
  `W k ^ depth ≤ 2 ^ (k - σ)` is derived eventually from the depth
  budget (`2 ^ depth ≤ 4 * k + 4` since `2 ^ depth ≤ σ / 2`, hence
  `W k ^ depth ≤ 2 ^ (k / 2) ≤ 2 ^ (k - σ)` for `σ ≤ k / 2`);
* `2 ^ (k / 2) ≤ count (A k) child` (no extra hypothesis: derived from
  the exact extent lower bound and the derived grow bound, through
  `VisitDepthBudget.descends_count_ge_of_grow_le_eventually`). -/
theorem agenda_guard_eventually :
    ∀ᶠ k : ℕ in atTop, ∀ (σ : ℕ), σ ≤ k / 2 → ∀ (root child : Shape) (h : ℕ),
      root ∈ agenda k σ →
      AdaptiveTape.SharedExecution.VisitDescent.Descends k root h child →
      child.w = componentBits k ∧
      count (A k) child ≤ 2 ^ (2 * k) ∧
      2 ^ (k / 2) ≤ count (A k) child := by
  filter_upwards
    [_root_.AdaptiveTape.SharedExecution.VisitDepthBudget.descends_count_ge_of_grow_le_eventually,
      _root_.AdaptiveTape.SharedExecution.VisitDepthBudget.W_pow_le_of_two_pow_le_four,
      eventually_ge_atTop 1] with k hk hbudget hk1 σ hσ root child h
    hroot hc
  have hσk : σ ≤ k := hσ.trans (Nat.div_le_self k 2)
  have hpad : W k ^ WalshPadding.depth (A k) σ ≤ 2 ^ (k - σ) := by
    have hdepth2 : 2 ^ WalshPadding.depth (A k) σ ≤ 4 * k + 4 := by
      by_cases h0 : σ / 2 = 0
      · have hd0 : WalshPadding.depth (A k) σ = 0 := by
          unfold WalshPadding.depth; rw [h0]; simp
        rw [hd0]; simp
      · have hle2 : (A k) ^ WalshPadding.depth (A k) σ ≤ σ / 2 :=
          Nat.pow_log_le_self _ h0
        have h2pow : 2 ^ WalshPadding.depth (A k) σ ≤
            (A k) ^ WalshPadding.depth (A k) σ :=
          Nat.pow_le_pow_left (VisitSplice.A_ge_two k) _
        omega
    exact (hbudget _ hdepth2).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega : k / 2 ≤ k - σ))
  obtain ⟨hw, hle⟩ := agenda_descendant_guard hroot hσ hpad hk1 hc
  have hdvd : W k ^ root.level ∣ root.pref := (agenda_root_geometry hroot).2.2
  have hge : 2 ^ (k / 2) ≤ count (A k) child :=
    hk root child h hdvd hc (agenda_root_count_ge hroot hσk)
      (agenda_root_grow_le hroot hσ)
  exact ⟨hw, hle, hge⟩

/-- **Sparse-selector corollary (unconditional):** eventually, for
selectors satisfying the `eventually_paddedRows_bound` sparsity condition
`(σ : ℝ) ≤ (1 / 2) * k / Real.log (2 + k)` — which in particular gives
`2 * σ ≤ k` by `eventually_twice_selected_le` — the padded-double
condition `W k ^ depth ≤ 2 ^ (k - σ)` holds by the exact upstream
`eventually_paddedRows_bound` instantiated at the *fixed* pair
`(A k₀, W k₀)` is not uniform in `k`, so instead we derive it from the
depth budget: `2 ^ depth ≤ 4 * k + 4` eventually (since
`2 ^ depth ≤ σ ≤ k ≤ 4 * k + 4`), hence `W k ^ depth ≤ 2 ^ (k / 2)`
eventually by `W_pow_le_of_two_pow_le_four`; and `k / 2 ≤ k - σ` when
`2 * σ ≤ k`.  The guard is then unconditional given sparsity. -/
theorem agenda_sparse_selector_guard_eventually :
    ∀ᶠ k : ℕ in atTop, ∀ (σ : ℕ),
      (σ : ℝ) ≤ (1 / 2) * (k : ℝ) / Real.log (2 + k) →
      ∀ (root child : Shape) (h : ℕ),
        root ∈ agenda k σ →
        AdaptiveTape.SharedExecution.VisitDescent.Descends k root h child →
        child.w = componentBits k ∧
        count (A k) child ≤ 2 ^ (2 * k) ∧
        2 ^ (k / 2) ≤ count (A k) child := by
  filter_upwards [agenda_guard_eventually,
    WalshPadding.eventually_twice_selected_le (1 / 2) (by norm_num : (0 : ℝ) < 1 / 2),
    _root_.AdaptiveTape.SharedExecution.VisitDepthBudget.W_pow_le_of_two_pow_le_four]
    with k hk hhalf hbudget σ hσsparse root child h hroot hc
  have h2σ : 2 * σ ≤ k := hhalf σ hσsparse
  have hσhalf : σ ≤ k / 2 := by omega
  have hpad : W k ^ WalshPadding.depth (A k) σ ≤ 2 ^ (k - σ) := by
    have hdepth2 : 2 ^ WalshPadding.depth (A k) σ ≤ 4 * k + 4 := by
      by_cases h0 : σ / 2 = 0
      · have : WalshPadding.depth (A k) σ = 0 := by
          unfold WalshPadding.depth; rw [h0]; simp
        rw [this]; simp
      · have hle : (A k) ^ WalshPadding.depth (A k) σ ≤ σ / 2 :=
          Nat.pow_log_le_self _ h0
        have h2A : 2 ≤ A k := VisitSplice.A_ge_two k
        have h2pow : 2 ^ WalshPadding.depth (A k) σ ≤
            (A k) ^ WalshPadding.depth (A k) σ :=
          Nat.pow_le_pow_left h2A _
        omega
    have hW := hbudget _ hdepth2
    have hkk : k / 2 ≤ k - σ := by omega
    exact hW.trans (Nat.pow_le_pow_right (by norm_num) hkk)
  exact hk σ hσhalf root child h hroot hc

end

end AdaptiveTape.SharedExecution.VisitAgendaGuard

#print axioms AdaptiveTape.SharedExecution.VisitAgendaGuard.agenda_guard_eventually
#print axioms AdaptiveTape.SharedExecution.VisitAgendaGuard.agenda_descendant_guard
#print axioms AdaptiveTape.SharedExecution.VisitAgendaGuard.agenda_sparse_selector_guard_eventually
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

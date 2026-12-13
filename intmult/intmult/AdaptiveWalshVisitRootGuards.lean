/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootABI

/-! # Base guards for `Node.funded_close` from actual agenda descendants

`Node.funded_close` (`AdaptiveWalshVisitFundedTie`) consumes, for every
`ok` node at a terminal shape (`n.s.level = 0`), the tuple

`n.s.w = componentBits n.k ∧ n.InputBound ∧ n.y = finished … ∧
  2 ^ (n.k / 2) ≤ count (A n.k) n.s ∧ count (A n.k) n.s ≤ 2 ^ (2 * n.k) ∧
  K0 ≤ n.k`

for a fixed threshold `K0` coming from `Node.baseBudget_threshold`.

Here `ok` is *actual agenda-descendant reachability*: the node's shape
`n.s` is a rose descendant (`VisitDescent.Descends`) of an actual agenda
root `root ∈ agenda k σ` (`VisitAgendaGuard.agenda`), at the half
selector `σ ≤ k / 2` — with **no sparsity hypothesis** on `σ` (the
`agenda_guard_eventually` statement is already for every `σ ≤ k / 2`,
sparse or not), and for `k` large.  The width and lower count guards
come from `VisitAgendaGuard.agenda_guard_eventually`; the upper count
guard is routed through the root: `count child ≤ W ^ h * count child =
count root ≤ 2 ^ (2 * k)`, where the last inequality is
`VisitSplice.agenda_root_count_bounds_eventually` (RootBase).

The only hypotheses imposed on the terminal node itself are the
endpoint equality `n.y = finished …` and `n.InputBound`, and both are
assumed only at level `0` (`∀ hz : n.s.level = 0, …`), exactly as
`funded_close` consumes them.  Nothing about `n.x`/`n.y` is assumed at
positive level, and no sparse-selector condition is used. -/
namespace AdaptiveTape.SharedExecution.VisitSplice.Root

open Filter
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0

noncomputable section

/-- Actual agenda-descendant reachability of a node shape: `n.s` is a
rose descendant of an actual agenda root at selector `σ`, same `k`. -/
def AgendaDescendant (k σ : ℕ) (n : Node) : Prop :=
  n.k = k ∧ ∃ (root : Shape) (h : ℕ),
    root ∈ VisitAgendaGuard.agenda k σ ∧
    AdaptiveTape.SharedExecution.VisitDescent.Descends k root h n.s

/-- Count and width guards for every agenda descendant, eventually in
`k`, for **every** half selector `σ ≤ k / 2` (non-sparse included):
width and lower count from `agenda_guard_eventually`, upper count
through the RootBase root bound and the `W ^ h` volume invariant. -/
theorem agenda_descendant_guards_eventually :
    ∀ᶠ k : ℕ in atTop, ∀ (σ : ℕ), σ ≤ k / 2 → ∀ (root child : Shape) (h : ℕ),
      root ∈ VisitAgendaGuard.agenda k σ →
      AdaptiveTape.SharedExecution.VisitDescent.Descends k root h child →
      child.w = componentBits k ∧
      2 ^ (k / 2) ≤ count (A k) child ∧
      count (A k) child ≤ 2 ^ (2 * k) := by
  filter_upwards
    [AdaptiveTape.SharedExecution.VisitAgendaGuard.agenda_guard_eventually,
      AdaptiveTape.SharedExecution.VisitSplice.agenda_root_count_bounds_eventually]
    with k hag hrootb σ hσ root child h hroot hc
  obtain ⟨hw, -, hlo⟩ := hag σ hσ root child h hroot hc
  obtain ⟨-, hhi_root⟩ := hrootb σ hσ root hroot
  have hdvd : W k ^ root.level ∣ root.pref :=
    (AdaptiveTape.SharedExecution.VisitAgendaGuard.agenda_root_geometry hroot).2.2
  have hinv :=
    AdaptiveTape.SharedExecution.VisitDescent.descends_invariant hdvd hc
  have hhi : count (A k) child ≤ 2 ^ (2 * k) := by
    have hpos : 0 < W k ^ h :=
      Nat.pow_pos (AdaptiveTape.SharedExecution.VisitDescent.walshW_pos k)
    have hle : count (A k) child ≤ W k ^ h * count (A k) child :=
      Nat.le_mul_of_pos_left _ hpos
    exact (hle.trans hinv.1.le).trans hhi_root
  exact ⟨hw, hlo, hhi⟩

/-- **Base guards for `funded_close`, from agenda-descendant
reachability.**  For the threshold `K0` of `baseBudget_threshold`,
eventually in `k` (and `K0 ≤ k`), every node whose shape is an actual
agenda descendant at a half selector `σ ≤ k / 2` (no sparsity), and
which at level `0` only satisfies the endpoint equality and
`InputBound`, satisfies the full terminal guard tuple consumed by
`Node.funded_close`: width, `InputBound`, endpoint, both count
guards, and `K0 ≤ n.k`. -/
theorem funded_close_base_guards_eventually :
    ∃ K0 : ℕ, ∀ᶠ k : ℕ in atTop, ∀ (σ : ℕ), σ ≤ k / 2 → ∀ n : Node,
      AgendaDescendant k σ n → ∀ hz : n.s.level = 0,
      (n.InputBound ∧
        n.y = finished (stridedEquiv (A n.k) n.s hz) n.x) →
      n.s.w = componentBits n.k ∧ n.InputBound ∧
        n.y = finished (stridedEquiv (A n.k) n.s hz) n.x ∧
        2 ^ (n.k / 2) ≤ count (A n.k) n.s ∧
        count (A n.k) n.s ≤ 2 ^ (2 * n.k) ∧ K0 ≤ n.k := by
  obtain ⟨K0, -⟩ := Node.baseBudget_threshold
  refine ⟨K0, ?_⟩
  filter_upwards [agenda_descendant_guards_eventually, eventually_ge_atTop K0]
    with k hag hk0 σ hσ n hn hz hterm
  obtain ⟨hnk, root, h, hroot, hc⟩ := hn
  obtain ⟨hw, hlo, hhi⟩ := hag σ hσ root n.s h hroot hc
  obtain ⟨hb, hy⟩ := hterm
  refine ⟨?_, hb, hy, ?_, ?_, ?_⟩
  · rw [hnk]; exact hw
  · rw [hnk]; exact hlo
  · rw [hnk]; exact hhi
  · rw [hnk]; exact hk0

#print axioms agenda_descendant_guards_eventually
#print axioms funded_close_base_guards_eventually

end

end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

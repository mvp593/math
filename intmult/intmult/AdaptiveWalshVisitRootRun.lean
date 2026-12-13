/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootTrajectory
import AdaptiveWalshVisitRootTie
import AdaptiveWalshVisitRootCaps
import AdaptiveWalshVisitRootClamped
import AdaptiveWalshVisitRootGuards

namespace AdaptiveTape.SharedExecution.VisitSplice.Root
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open PhysicalWalsh PhysicalWalsh.Pieces PhysicalWalsh.GroupedCommand
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
noncomputable section
set_option maxHeartbeats 1200000

/-- The terminal hypothesis concerns only reached length-two nodes. Count
and word-width guards are consequences of actual schedule descent. -/
def Terminal (k₀ : ℕ) (ok : Node → Prop) := ∀ n, ok n → ∀ hz : n.s.level = 0,
    k₀ ≤ n.k ∧ (∃ σ ≤ n.k/2, AgendaDescendant n.k σ n) ∧ n.InputBound ∧
    n.y = finished (stridedEquiv (A n.k) n.s hz) n.x

def Eligible (k₀ : ℕ) (ok : Node → Prop) (o : Occurrence) :=
  k₀ ≤ o.k ∧ o.σ ≤ o.k/2 ∧ ok o.node

theorem funded_agenda (K : ℕ) : ∃ k₀ : ℕ, ∀ {ok : Node → Prop} {cmd : Cmd},
    Node.Step ok (Node.fundedM K) (Node.fundedD K) cmd → Terminal k₀ ok →
    BoundedTask (fun o : {o // Eligible k₀ ok o} => guardedClock K o.1.k o.1.σ o.1.shape.level)
      (fun o => arena o.1.k o.1.σ) (fun o => o.1.node.input) (fun o => o.1.node.output) := by
  obtain ⟨k₁,h₁⟩ := Node.baseBudget_threshold
  obtain ⟨k₂,h₂⟩ := Filter.eventually_atTop.mp agenda_descendant_guards_eventually
  obtain ⟨C,k₃,h₃⟩ := root_caps K
  let k₀ := max k₁ (max k₂ k₃)
  refine ⟨k₀,?_⟩
  intro ok cmd step term
  have guard : ∀ n, ok n → ∀ hz : n.s.level = 0,
      n.s.w = componentBits n.k ∧ n.InputBound ∧
      n.y = finished (stridedEquiv (A n.k) n.s hz) n.x ∧
      2 ^ (n.k / 2) ≤ count (A n.k) n.s ∧ count (A n.k) n.s ≤ 2 ^ (2*n.k) ∧ k₁ ≤ n.k := by
    intro n hn hz
    obtain ⟨hk,⟨σ,hσ,_,root,h,hr,hc⟩,hb,hy⟩ := term n hn hz
    obtain ⟨hw,hl,hu⟩ := h₂ n.k (by unfold k₀ at hk; omega) σ hσ root n.s h hr hc
    exact ⟨hw,hb,hy,hl,hu,by unfold k₀ at hk; omega⟩
  let lift : {o // Eligible k₀ ok o} → {n // ok n} := fun o => ⟨o.1.node,o.2.2.2⟩
  have hl (o : {o // Eligible k₀ ok o}) : k₃ ≤ o.1.k :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans o.2.1
  have add {x y : ℕ} (h : x ≤ C * (y + 1)) : x+1 ≤ (C+1)*(y+1) := by
    rw [Nat.add_mul,one_mul]; omega
  refine ((funded_boundedTask_input_output step h₁ guard).on lift).bound (C+1) (C+1) ?_ ?_
  · intro o; rw [o.1.guardedClock_eq_clock_at_level K o.2.2.1]
    exact add (h₃ _ (hl o) o.2.2.1).1
  · intro o; exact add (h₃ _ (hl o) o.2.2.1).2

#print axioms funded_agenda
end
end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

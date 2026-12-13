/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCaps

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space FixedPoint PhysicalWalsh
open WalshGeneratedPhysical VisitPlacement VisitBase
noncomputable section
set_option maxHeartbeats 390000

theorem agendaTask (d : Budget) : ∃ k₀ : ℕ, ∀ {ok : Node → Prop} {cmd : Cmd},
    Node.Step ok d.M d.D cmd → Terminal k₀ ok →
    BoundedTask (fun o : {o // Eligible k₀ ok o} => d.time o.val.k *
        guardedClock d.K o.val.k o.val.σ o.val.shape.level)
      (fun o => d.room o.val.k * arena o.val.k o.val.σ)
      (fun o => o.val.node.input) (fun o => o.val.node.output) := by
  obtain ⟨k₁,h₁⟩ := Node.baseBudget_threshold
  obtain ⟨k₂,h₂⟩ := Filter.eventually_atTop.mp agenda_descendant_guards_eventually
  obtain ⟨C,k₃,h₃⟩ := d.caps
  let k₀ := max k₁ (max k₂ k₃)
  refine ⟨k₀,?_⟩
  intro ok cmd step term
  have task := d.tie step (by
    intro n hn hz
    obtain ⟨hk,⟨σ,hσ,_,root,h,hr,hc⟩,hb,hy⟩ := term n hn hz
    obtain ⟨hw,hl,hu⟩ := h₂ n.k (by unfold k₀ at hk; omega) σ hσ root n.s h hr hc
    exact ⟨n.baseReady_of_inputBound hz hw hb hy,h₁ _ (by unfold k₀ at hk; omega) n rfl hz hw hl hu⟩)
  let lift : {o // Eligible k₀ ok o} → {n // ok n} := fun o => ⟨o.val.node,o.property.2.2⟩
  have enough (o : {o // Eligible k₀ ok o}) : k₃ ≤ o.val.k :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans o.property.1
  exact (task.on lift).bound C C (fun o => (h₃ _ (enough o) o.property.2.1).1)
    (fun o => (h₃ _ (enough o) o.property.2.1).2)

#print axioms agendaTask
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

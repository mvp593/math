/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootABI

namespace AdaptiveTape.SharedExecution.VisitSplice.Root
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open PhysicalWalsh PhysicalWalsh.Pieces PhysicalWalsh.GroupedCommand
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
noncomputable section

theorem root_caps (K : ℕ) :
    ∃ C k0 : ℕ, ∀ o : Occurrence, k0 ≤ o.k → o.σ ≤ o.k / 2 →
      o.node.input.count + o.node.ticks (Node.fundedM K) + 1 ≤
        C * (clock K o.k o.σ o.shape.level + 1) ∧
      o.node.input.count + 2 * o.node.frame (Node.fundedD K) ≤
        C * (arena o.k o.σ + 1) := by
  obtain ⟨Ci, hCi⟩ := AdaptiveTape.SharedExecution.VisitSplice.rootInput_bound
  obtain ⟨ki, hki⟩ := Filter.eventually_atTop.mp hCi
  obtain ⟨L, L0, hL⟩ :=
    AdaptiveTape.SharedExecution.VisitSplice.Node.root_space_eventually K
  obtain ⟨kg, hkg⟩ := Filter.eventually_atTop.mp
    AdaptiveTape.SharedExecution.VisitAgendaGuard.agenda_guard_eventually
  refine ⟨Ci + L + 2, max ki (max kg L0), ?_⟩
  intro o hk0 hσ
  have hki' : ki ≤ o.k := by omega
  have hkg' : kg ≤ o.k := by omega
  have hL0' : L0 ≤ o.k := by omega
  have hguard := hkg o.k hkg' o.σ hσ o.shape o.shape 0 o.mem
    AdaptiveTape.SharedExecution.VisitDescent.Descends.refl
  obtain ⟨hw, hupper, hlower⟩ := hguard
  -- count of node's shape is span, definitionally node's fields are o's
  have hcount : count (A o.k) o.node.s = span o.k o.σ := o.count_eq
  have hw' : o.node.s.w = componentBits o.k := hw
  have hlower' : 2 ^ (o.k / 2) ≤ count (A o.k) o.node.s := hlower
  have hupper' : count (A o.k) o.node.s ≤ 2 ^ (2 * o.k) := hupper
  have hinput := hki o.k hki' o.node rfl hw' hlower' hupper'
  rw [hcount] at hinput
  have hframe := hL o.k hL0' o.node rfl
  rw [hcount] at hframe
  -- ticks are rootTicks at span
  have hticks_eq : o.node.ticks (Node.fundedM K) =
      rootTicks K o.k o.shape.level (span o.k o.σ) := by
    have h := AdaptiveTape.SharedExecution.VisitSplice.Node.ticks_eq_rootTicks K o.node
    have hc : count (A o.node.k) o.node.s = span o.k o.σ := o.count_eq
    rw [hc] at h
    exact h
  have hclock : clock K o.k o.σ o.shape.level =
      rootTicks K o.k o.shape.level (span o.k o.σ) + (o.k + 1) * span o.k o.σ := rfl
  have hticks_le : o.node.ticks (Node.fundedM K) ≤ clock K o.k o.σ o.shape.level := by
    rw [hticks_eq, hclock]; exact Nat.le_add_right _ _
  have hspan_le_clock : (o.k + 1) * span o.k o.σ ≤
      clock K o.k o.σ o.shape.level := by
    rw [hclock]; exact Nat.le_add_left _ _
  have hinput_clock : o.node.input.count ≤
      Ci * clock K o.k o.σ o.shape.level := by
    calc o.node.input.count ≤ Ci * (o.k + 1) * span o.k o.σ := hinput
      _ = Ci * ((o.k + 1) * span o.k o.σ) := by ring
      _ ≤ Ci * clock K o.k o.σ o.shape.level :=
          Nat.mul_le_mul_left Ci hspan_le_clock
  -- arena dominates (k+1)*span
  have hcb : componentBits o.k = 96 * o.k + 4 := rfl
  have harena : (o.k + 1) * span o.k o.σ ≤ arena o.k o.σ := by
    unfold arena
    have hle : o.k + 1 ≤ 4 * (componentBits o.k + 1) + 4 := by
      rw [hcb]; omega
    calc (o.k + 1) * span o.k o.σ
        ≤ (4 * (componentBits o.k + 1) + 4) * span o.k o.σ :=
          Nat.mul_le_mul_right _ hle
      _ = span o.k o.σ * (4 * (componentBits o.k + 1) + 4) := by ring
      _ ≤ span o.k o.σ * (4 * (componentBits o.k + 1) + 4) + 1 := Nat.le_add_right _ _
  have hinput_arena : o.node.input.count + 2 * o.node.frame (Node.fundedD K) ≤
      (Ci + L) * (arena o.k o.σ + 1) := by
    have h1 : o.node.input.count ≤ Ci * (arena o.k o.σ + 1) := by
      calc o.node.input.count ≤ Ci * (o.k + 1) * span o.k o.σ := hinput
        _ = Ci * ((o.k + 1) * span o.k o.σ) := by ring
        _ ≤ Ci * (arena o.k o.σ + 1) :=
            Nat.mul_le_mul_left Ci (harena.trans (Nat.le_add_right _ _))
    have h2 : 2 * o.node.frame (Node.fundedD K) ≤ L * (arena o.k o.σ + 1) := by
      calc 2 * o.node.frame (Node.fundedD K) ≤ L * (o.k + 1) * span o.k o.σ := hframe
        _ = L * ((o.k + 1) * span o.k o.σ) := by ring
        _ ≤ L * (arena o.k o.σ + 1) :=
            Nat.mul_le_mul_left L (harena.trans (Nat.le_add_right _ _))
    calc o.node.input.count + 2 * o.node.frame (Node.fundedD K)
        ≤ Ci * (arena o.k o.σ + 1) + L * (arena o.k o.σ + 1) :=
          Nat.add_le_add h1 h2
      _ = (Ci + L) * (arena o.k o.σ + 1) := by ring
  constructor
  · calc o.node.input.count + o.node.ticks (Node.fundedM K) + 1
        ≤ Ci * clock K o.k o.σ o.shape.level +
            clock K o.k o.σ o.shape.level + 1 := by
          omega
      _ ≤ (Ci + L + 2) * (clock K o.k o.σ o.shape.level + 1) := by
          have e : (Ci + L + 2) * (clock K o.k o.σ o.shape.level + 1) =
              Ci * clock K o.k o.σ o.shape.level + clock K o.k o.σ o.shape.level + 1 +
                (L * clock K o.k o.σ o.shape.level + clock K o.k o.σ o.shape.level + Ci + L + 1) := by ring
          rw [e]; omega
  · calc o.node.input.count + 2 * o.node.frame (Node.fundedD K)
        ≤ (Ci + L) * (arena o.k o.σ + 1) := hinput_arena
      _ ≤ (Ci + L + 2) * (arena o.k o.σ + 1) := by
          apply Nat.mul_le_mul_right; omega

#print axioms root_caps
end
end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootABI
import AdaptiveWalshVisitRootTag

namespace AdaptiveTape.SharedExecution.VisitSplice.Root
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open PhysicalWalsh PhysicalWalsh.Pieces PhysicalWalsh.GroupedCommand
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
noncomputable section

/-- Root tie: the `n.input → n.query` tag task (on all nodes, restricted to
`ok` nodes) composed with the `n.query → n.output` leg supplied by
`Node.close`, at the exact funded clocks
`n.input.count + n.ticks (fundedM K) + 1` (time) and
`n.input.count + 2 * n.frame (fundedD K)` (space). -/
theorem funded_boundedTask_input_output {ok : Node → Prop} {K K0 : ℕ} {cmd : Cmd}
    (hexec : Node.Step ok (Node.fundedM K) (Node.fundedD K) cmd)
    (hk0 : ∀ k ≥ K0, ∀ n : Node, n.k = k → n.s.level = 0 →
      n.s.w = componentBits k →
      2 ^ (k / 2) ≤ count (A k) n.s → count (A k) n.s ≤ 2 ^ (2 * k) →
      n.baseCost + 8 ≤ Node.baseFactor k * count (A k) n.s)
    (hguard : ∀ n, ok n → ∀ hz : n.s.level = 0,
      n.s.w = componentBits n.k ∧ n.InputBound ∧
      n.y = finished (stridedEquiv (A n.k) n.s hz) n.x ∧
      2 ^ (n.k / 2) ≤ count (A n.k) n.s ∧
      count (A n.k) n.s ≤ 2 ^ (2 * n.k) ∧ K0 ≤ n.k) :
    BoundedTask
      (fun n : {n : Node // ok n} => n.1.input.count + n.1.ticks (Node.fundedM K) + 1)
      (fun n : {n : Node // ok n} => n.1.input.count + 2 * n.1.frame (Node.fundedD K))
      (fun n : {n : Node // ok n} => n.1.input)
      (fun n : {n : Node // ok n} => n.1.output) := by
  -- Second leg: `n.query → n.output` from `Node.close`, at constant `2`
  -- (its exact time `ticks + 1` and cap/depth `2 * frame` are absorbed by
  -- `C = 2` against clocks `ticks + 1` and `2 * frame`).
  have hquery : BoundedTask
      (fun n : {n : Node // ok n} => n.1.ticks (Node.fundedM K) + 1)
      (fun n : {n : Node // ok n} => 2 * n.1.frame (Node.fundedD K))
      (fun n : {n : Node // ok n} => n.1.query)
      (fun n : {n : Node // ok n} => n.1.output) := by
    refine ⟨.tie (decodeBit terminal.command cmd), 2, fun n env r base hr => ?_⟩
    have h := Node.close hexec (Node.fundedM_nonneg K) (by
      intro m hm hz
      obtain ⟨hw,hb,hy,hlo,hhi,hlarge⟩ := hguard m hm hz
      exact Node.small_of_guards hz hw hb hy (hk0 m.k hlarge m rfl hz hw hlo hhi)) n.1 n.2 env r base hr
    refine h.mono ?_ ?_ ?_
    · show n.1.ticks (Node.fundedM K) + 1 ≤ 2 * (n.1.ticks (Node.fundedM K) + 1 + 1); omega
    · show base + 2 * n.1.frame (Node.fundedD K) ≤ base + 2 * (2 * n.1.frame (Node.fundedD K) + 1); omega
    · show 2 * n.1.frame (Node.fundedD K) ≤ 2 * (2 * n.1.frame (Node.fundedD K) + 1); omega
  -- First leg: tag `n.input → n.query`, restricted to `ok` nodes.
  have htag := Node.input_boundedTask_query.on
    (Subtype.val : {n : Node // ok n} → Node)
  -- Compose; time is the sum of the two legs, space is their max, then
  -- weaken the max to the stated sum clock.
  refine (htag.compose hquery).mono (fun n => by omega) (fun n => by omega)

#print axioms funded_boundedTask_input_output
end
end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

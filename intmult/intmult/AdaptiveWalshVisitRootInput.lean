/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitFundedTie

/-! # Root input tape-size bound at `Node.input`

`n.input = send (Header.wire (A n.k) n.s, List.ofFn (Dusk.mark ∘ n.x))`, so
its `Tree.count` is

  `size (Header.wire (A n.k) n.s) + size (List.ofFn (Dusk.mark ∘ n.x)) + 1`
  `= Header.scale (A n.k) n.s + (count * (4*(componentBits n.k+1)+4) + 1) + 1`,

using `PhysicalWalsh.Padding.marks_size` at width `componentBits n.k`
(the pairs `Dusk.mark (n.x i)` have equal size, by the fixed width).
Under the component width and `count ≤ 2^(2k)`, the compact header is
`≤ 12*(2k + (96k+4) + 1) + 9 = 1176k + 69` (`Header.scale_le_of_count`,
`A_ge_two`).  For `k ≥ 1` this is `≤ k * count ≤ (k+1) * count` since
`2^(k/2) ≤ count` (in particular `1 ≤ count`), and each record costs
`384k + 24 ≤ 408 * (k+1)`; hence one uniform `C = 2000` works eventually. -/
namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
noncomputable section

/-- Eventually, a root node's encoded input tape is at most
`C * (k+1) * count (A k) n.s`: the marked bank costs `384k+24` per record,
and the compact header at most `1176k + 69`, absorbed by the spectator
lower bound `2^(k/2) ≤ count`. -/
theorem rootInput_bound :
    ∃ C : ℕ, ∀ᶠ k in Filter.atTop, ∀ n : Node, n.k = k →
      n.s.w = componentBits k →
      2 ^ (k / 2) ≤ count (A k) n.s →
      count (A k) n.s ≤ 2 ^ (2 * k) →
      n.input.count ≤ C * (k + 1) * count (A k) n.s := by
  refine ⟨2000, Filter.eventually_atTop.mpr ⟨1, fun k hk n hnk hw hlo hhi => ?_⟩⟩
  -- The record count is positive (and so `1 ≤ count`, indeed `k ≤ k * count`).
  have hpos : 1 ≤ count (A k) n.s := Nat.one_le_two_pow.trans hlo
  -- The bank size: `Dusk.mark` at width `componentBits k`, `N` records.
  have hcb : componentBits k = 96 * k + 4 := rfl
  have hbank : size (List.ofFn (Dusk.mark ∘ n.x)) =
      count (A k) n.s * (384 * k + 24) + 1 := by
    have h0 : size (List.ofFn (Dusk.mark ∘ n.x)) =
        count (A n.k) n.s * (4 * (componentBits n.k + 1) + 4) + 1 := by
      rw [← List.map_ofFn, PhysicalWalsh.Padding.marks_size]
      simp only [List.length_ofFn]
    rw [h0, hnk, hcb]
    ring_nf
  -- The input count is header size plus bank size plus one fork.
  have hinput : n.input.count =
      Header.scale (A k) n.s + (count (A k) n.s * (384 * k + 24) + 1) + 1 := by
    show (send (Header.wire (A n.k) n.s, List.ofFn (Dusk.mark ∘ n.x))).count = _
    rw [show (send (Header.wire (A n.k) n.s, List.ofFn (Dusk.mark ∘ n.x))).count =
        size (Header.wire (A n.k) n.s, List.ofFn (Dusk.mark ∘ n.x)) from rfl,
      size_prod, hbank, ← hnk]
    rfl
  -- The compact header bound from the record-count cap.
  have hhead : Header.scale (A k) n.s ≤ 1176 * k + 69 := by
    have h := Header.scale_le_of_count (A_ge_two k) n.s hhi
    have h2 : Header.scale (A k) n.s ≤ 12 * (2 * k + n.s.w + 1) + 9 := h
    rw [hw, hcb] at h2
    omega
  rw [hinput]
  -- Absorb: header `≤ 1176k + 69 ≤ 1245 * (k+1) * count` at `k ≥ 1`
  -- (`count ≥ 1`), bank plus forks `≤ 408 * (k+1) * count`;
  -- total dominated by `2000 * (k+1) * count`.
  have h1 : 1176 * k + 69 ≤ 1245 * (k + 1) * count (A k) n.s := by
    calc 1176 * k + 69 ≤ 1245 * (k + 1) := by omega
      _ ≤ 1245 * (k + 1) * count (A k) n.s :=
          Nat.le_mul_of_pos_right _ hpos
  have h2 : count (A k) n.s * (384 * k + 24) + 1 + 1 ≤
      408 * (k + 1) * count (A k) n.s := by
    have hstep : 2 ≤ (24 * k + 384) * count (A k) n.s := by
      calc (2 : ℕ) ≤ 384 * 1 := by omega
        _ ≤ (24 * k + 384) * count (A k) n.s := by
            apply Nat.mul_le_mul _ hpos
            omega
    calc count (A k) n.s * (384 * k + 24) + 1 + 1
        ≤ count (A k) n.s * (384 * k + 24) + (24 * k + 384) * count (A k) n.s := by
          omega
      _ = 408 * (k + 1) * count (A k) n.s := by ring
  calc Header.scale (A k) n.s + (count (A k) n.s * (384 * k + 24) + 1) + 1
      ≤ (1176 * k + 69) + 408 * (k + 1) * count (A k) n.s := by
        have e : Header.scale (A k) n.s + (count (A k) n.s * (384 * k + 24) + 1) + 1 =
            Header.scale (A k) n.s + (count (A k) n.s * (384 * k + 24) + 1 + 1) := by
          ring
        rw [e]
        exact Nat.add_le_add hhead h2
    _ ≤ 1245 * (k + 1) * count (A k) n.s + 408 * (k + 1) * count (A k) n.s :=
        Nat.add_le_add_right h1 _
    _ = 1653 * (k + 1) * count (A k) n.s := by ring
    _ ≤ 2000 * (k + 1) * count (A k) n.s := by
        apply Nat.mul_le_mul_right
        omega

#print axioms rootInput_bound
end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitFundedTie

/-! # Root ticks depend only on `k`, level and count

For a `Node n`, `n.ticks (Node.fundedM K)` is by definition
`⌊Parent.credit n.k (fundedM K n.k) n.s⌋₊`, and

`Parent.credit k M s = M * (s.level + 1) * (Parent.rate k) ^ s.level *
  Parent.weight k s`,  `Parent.weight k s = count (A k) s * √(grow (A k) s.level)`.

Hence the credit (and therefore the tick count) depends on `n.s` only
through `n.s.level` and `count (A n.k) n.s`.  We abstract the count:

* `creditOf K k level cnt` — the funded credit with `cnt` in place of
  `count (A k) s`;
* `rootTicks K k level cnt = ⌊creditOf K k level cnt⌋₊`.

Then for every node `n`,
`n.ticks (Node.fundedM K) = rootTicks K n.k n.s.level (count (A n.k) n.s)`,
so in particular two nodes with the same `k`, level and count have the
same funded tick count.  This is what the `clockAt`-by-level index needs:
at a fixed root `k` and count, the clock is a function of the level alone. -/
namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
noncomputable section

/-- Funded credit `Parent.credit k (Node.fundedM K k) s` with the shape
replaced by its level and count: `cnt` stands for `count (A k) s`. -/
def creditOf (K k level cnt : ℕ) : ℝ :=
  Node.fundedM K k * (level + 1 : ℝ) * Parent.rate k ^ level *
    ((cnt : ℝ) * Real.sqrt ((grow (A k) level : ℕ) : ℝ))

/-- The funded tick count as a function of `K`, `k`, level and count only. -/
def rootTicks (K k level cnt : ℕ) : ℕ :=
  ⌊creditOf K k level cnt⌋₊

/-- `creditOf` at a node's own level and count is `Parent.credit`. -/
theorem creditOf_eq_parent_credit (K : ℕ) (n : Node) :
    creditOf K n.k n.s.level (count (A n.k) n.s) =
      Parent.credit n.k (Node.fundedM K n.k) n.s :=
  rfl

/-- **Every node's funded ticks are `rootTicks` of its `k`, level and count.** -/
theorem Node.ticks_eq_rootTicks (K : ℕ) (n : Node) :
    n.ticks (Node.fundedM K) =
      rootTicks K n.k n.s.level (count (A n.k) n.s) :=
  rfl

/-- Two nodes with the same `k`, level and count have the same funded
tick count, whatever their other shape fields or banks. -/
theorem Node.ticks_eq_of_k_level_count (K : ℕ) {n m : Node}
    (hk : n.k = m.k) (hlevel : n.s.level = m.s.level)
    (hcount : count (A n.k) n.s = count (A m.k) m.s) :
    n.ticks (Node.fundedM K) = m.ticks (Node.fundedM K) := by
  have hcount' : count (A m.k) n.s = count (A m.k) m.s := by
    have := hcount; rw [← hk] at this ⊢; exact this
  rw [n.ticks_eq_rootTicks K, m.ticks_eq_rootTicks K, hk, hlevel, hcount']

/-- The funded key: a clock indexed by level alone.  At fixed `K`, `k` and
count `cnt`, `fun level => rootTicks K k level cnt` gives the tick count
of any node of that `k`/count at each level. -/
theorem Node.ticks_eq_rootTicks_level (K : ℕ) (n : Node) :
    n.ticks (Node.fundedM K) =
      (fun level => rootTicks K n.k level (count (A n.k) n.s)) n.s.level :=
  n.ticks_eq_rootTicks K

#print axioms creditOf_eq_parent_credit
#print axioms Node.ticks_eq_rootTicks
#print axioms Node.ticks_eq_of_k_level_count
#print axioms Node.ticks_eq_rootTicks_level

end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

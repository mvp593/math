/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitTrace
import AdaptiveWalshVisitFunding
import AdaptiveWalshVisitCountBound
import AdaptiveWalshVisitSpace
import AdaptiveWalshGeneratedPhysicalProjection

/-! Local budget at a fixed parent.

For fixed `d C`, eventually (in `k`) every parent `p` at level `k` whose
shape has component width and whose record count lies in
`[2^(k/2), 2^(2k)]`, and every visit list `vs` no longer than `p.trace`,
satisfies `priceBracket p d C ≤ 4 * p.volume` and
`size (vs.map p.ins) ≤ p.volume`.

The price term is funded by `eventually_poly_compactBound_le_pow_half`
(both for `(C, d)` and for `(1, 1)`, the latter bounding
`compactBound + 1`), together with `2^(k/2) ≤ p.volume`.  The header size
is bounded by `header_le`; `vs.length ≤ p.trace.length` and
`trace_perm` identify the relevant length with `(physicalCore p.k).length`,
bounded by `physicalCore_length_le`.  Since `W p.k ≤ compactBound p.k`,
the header is at most `896 * (compactBound + 1)^10 + 1`, funded by
`eventually_poly_compactBound_le_pow_half` at `(896, 10)`. -/
set_option maxHeartbeats 1000000

namespace AdaptiveWalshVisitLocalBudget

open AdaptiveTape.SharedExecution.VisitSplice
open AdaptiveTape.SharedExecution
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open AdaptiveTape.WalshGeneratedPhysical

theorem eventually_local_budget (d C : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (p : Parent) (_ : p.k = k),
      p.s.w = componentBits k →
      2 ^ (k / 2) ≤ count (A k) p.s → count (A k) p.s ≤ 2 ^ (2 * k) →
      ∀ vs : List (CoreVisit p.k), vs.length ≤ p.trace.length →
      AdaptiveWalshVisitOverhead.priceBracket p d C ≤ 4 * p.volume ∧
        size (vs.map p.ins) ≤ p.volume := by
  filter_upwards [AdaptiveTape.SharedExecution.VisitSplice.eventually_poly_compactBound_le_pow_half C d,
    AdaptiveTape.SharedExecution.VisitSplice.eventually_poly_compactBound_le_pow_half 1 1,
    AdaptiveTape.SharedExecution.VisitSplice.eventually_poly_compactBound_le_pow_half 896 10]
    with k hCd h11 h896 p hpk hw hlo hhi vs hlen
  have hw' : p.s.w = componentBits p.k := by rw [hpk]; exact hw
  have hcnt' : count (A p.k) p.s ≤ 2 ^ (2 * p.k) := by rw [hpk]; exact hhi
  -- `p.volume ≥ 2^(k/2) + 1`: the multiplier `384*k+24` is at least `1`.
  have hmul : 2 ^ (k / 2) ≤ count (A k) p.s * (384 * k + 24) :=
    hlo.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hvol1 : 2 ^ (k / 2) + 1 ≤ p.volume := by
    unfold Parent.volume
    rw [hpk]
    omega
  have hvol : 2 ^ (k / 2) ≤ p.volume := by omega
  -- Price bracket: both non-volume terms are at most `p.volume`.
  have h11' : compactBound k + 1 ≤ 2 ^ (k / 2) := by
    simpa using h11
  have hterm1 : C * (compactBound p.k + 1) ^ d ≤ p.volume := by
    rw [hpk]; exact hCd.trans hvol
  have hterm2 : compactBound p.k + 1 ≤ p.volume := by
    rw [hpk]; exact h11'.trans hvol
  have hprice : AdaptiveWalshVisitOverhead.priceBracket p d C ≤ 4 * p.volume := by
    unfold AdaptiveWalshVisitOverhead.priceBracket
    omega
  -- Header size.
  have hh := AdaptiveWalshVisitOverhead.header_le p vs hw' hcnt'
  have htrace_len : p.trace.length = (physicalCore p.k).length :=
    p.trace_perm.length_eq
  have hcore := AdaptiveTape.SharedExecution.VisitCountBound.physicalCore_length_le p.k
  have hWle : W p.k ≤ compactBound p.k := by
    have hW := W_le_poly p.k
    unfold compactBound
    omega
  have hW1le : W p.k + 1 ≤ compactBound p.k + 1 := by omega
  have hlenc : vs.length ≤ 112 * (compactBound p.k + 1) ^ 9 :=
    calc vs.length ≤ p.trace.length := hlen
      _ = (physicalCore p.k).length := htrace_len
      _ ≤ 112 * (W p.k + 1) ^ 9 := hcore
      _ ≤ 112 * (compactBound p.k + 1) ^ 9 :=
          Nat.mul_le_mul_left 112 (Nat.pow_le_pow_left hW1le 9)
  have hfactor : 2 * compactBound p.k + 6 ≤ 8 * (compactBound p.k + 1) := by
    have hcb := AdaptiveWalshVisitOverhead.compactBound_ge p.k
    omega
  have hprod : vs.length * (2 * compactBound p.k + 6) ≤
      896 * (compactBound p.k + 1) ^ 10 :=
    calc vs.length * (2 * compactBound p.k + 6)
        ≤ (112 * (compactBound p.k + 1) ^ 9) * (8 * (compactBound p.k + 1)) :=
          Nat.mul_le_mul hlenc hfactor
      _ = 896 * (compactBound p.k + 1) ^ 10 := by ring
  have h896p : 896 * (compactBound p.k + 1) ^ 10 ≤ 2 ^ (k / 2) := by
    rw [hpk]; exact h896
  have hsize : size (vs.map p.ins) ≤ p.volume :=
    calc size (vs.map p.ins)
        ≤ vs.length * (2 * compactBound p.k + 6) + 1 := hh
      _ ≤ 896 * (compactBound p.k + 1) ^ 10 + 1 :=
          Nat.add_le_add_right hprod 1
      _ ≤ 2 ^ (k / 2) + 1 := Nat.add_le_add_right h896p 1
      _ ≤ p.volume := hvol1
  exact ⟨hprice, hsize⟩

#print axioms eventually_local_budget

end AdaptiveWalshVisitLocalBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

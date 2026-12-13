/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitSize
import AdaptiveWalshVisitTag
import Mathlib.Analysis.SpecificLimits.Normed

/-! Funding for the visit-seed bill.

`AdaptiveWalshVisitSize.compactBound` is the uniform polynomial allowance
`22 * (4 ^ 112 * (k + 1) ^ 112) + 1190 * (k + 1)` covering both the site
header wire and the child-parameter triple.  Here we show:

* the actual seed `Parent.seed r` of `AdaptiveWalshVisitTag` (arity tally,
  batch-width tally, role tally, and the parent shape's compact header wire)
  has size at most `compactBound p.k`, under the component-width and
  record-count assumptions used by `wire_size_le`;
* every fixed polynomial `C * (compactBound k + 1) ^ d` is eventually at most
  `2 ^ (k / 2)`, by the Mathlib asymptotics
  `isLittleO_pow_const_const_pow_of_one_lt` applied at index `k / 2`;
* consequently the actual seed bill `C * (size (p.seed r) + 1) ^ d` is
  eventually funded by `2 ^ (k / 2)`, including the concrete `C, d` produced
  by `Parent.axisHeaders`. -/
namespace AdaptiveTape.SharedExecution.VisitSplice

open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical LevelRecursion

/-- Size of the actual visit seed `(tally (A k), (tally (W k), tally r.val),
Header.wire (A k) s)` is at most the uniform polynomial allowance
`compactBound k`, assuming the parent shape has component width and at most
`2 ^ (2k)` records (the hypotheses of `wire_size_le`). -/
theorem seed_size_le (p : Parent) (r : Fin (W p.k))
    (hw : p.s.w = componentBits p.k)
    (hcnt : count (A p.k) p.s ≤ 2 ^ (2 * p.k)) :
    size (p.seed r) ≤ compactBound p.k := by
  have hwire : size (Header.wire (A p.k) p.s) ≤ 1176 * p.k + 69 := by
    have h := Header.scale_le_of_count (A_ge_two p.k) p.s hcnt
    have hcb : componentBits p.k = 96 * p.k + 4 := rfl
    simp only [Header.scale] at h
    omega
  have hA := A_le_W p.k
  have hW := W_le_poly p.k
  have hr : r.val < W p.k := r.isLt
  show size ((tally (A p.k), (tally (W p.k), tally r.val),
    Header.wire (A p.k) p.s)) ≤ compactBound p.k
  unfold compactBound
  rw [size_prod, size_prod, size_prod]
  simp only [size_tally, tally_length]
  omega

/-- `compactBound k + 1` is dominated by a fixed multiple of `(k + 1) ^ 112`. -/
theorem compactBound_add_one_le (k : ℕ) :
    compactBound k + 1 ≤ (22 * 4 ^ 112 + 1190 + 1) * (k + 1) ^ 112 := by
  have hle : k + 1 ≤ (k + 1) ^ 112 :=
    le_self_pow (by omega) (by norm_num)
  have h1190 : 1190 * (k + 1) ≤ 1190 * (k + 1) ^ 112 :=
    Nat.mul_le_mul_left 1190 hle
  have h1 : (1 : ℕ) ≤ (k + 1) ^ 112 := Nat.one_le_pow _ _ (by omega)
  show (22 * (4 ^ 112 * (k + 1) ^ 112) + 1190 * (k + 1)) + 1 ≤ _
  have e1 : 22 * (4 ^ 112 * (k + 1) ^ 112) = (22 * 4 ^ 112) * (k + 1) ^ 112 := (Nat.mul_assoc _ _ _).symm
  have e2 : (22 * 4 ^ 112 + 1190 + 1) * (k + 1) ^ 112 =
      (22 * 4 ^ 112) * (k + 1) ^ 112 + 1190 * (k + 1) ^ 112 + (k + 1) ^ 112 := by rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add_left h1190 _) h1

/-- Any fixed polynomial in `compactBound k + 1` is eventually at most
`2 ^ (k / 2)`.  The proof dominates `compactBound k + 1` by a multiple of
`(k + 1) ^ 112`, then applies Mathlib's
`isLittleO_pow_const_const_pow_of_one_lt` at the index `m = k / 2` with base
`2`, using `k + 1 ≤ 4 * (k / 2)` eventually. -/
theorem eventually_poly_compactBound_le_pow_half (C d : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, C * (compactBound k + 1) ^ d ≤ 2 ^ (k / 2) := by
  -- Polynomial domination: C * (compactBound k + 1)^d ≤ (C * M^d) * (k+1)^(112d)
  have hCD : ∀ k : ℕ, C * (compactBound k + 1) ^ d ≤
      (C * (22 * 4 ^ 112 + 1190 + 1) ^ d) * (k + 1) ^ (112 * d) := by
    intro k
    calc C * (compactBound k + 1) ^ d
        ≤ C * ((22 * 4 ^ 112 + 1190 + 1) * (k + 1) ^ 112) ^ d :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left (compactBound_add_one_le k) d)
      _ = (C * (22 * 4 ^ 112 + 1190 + 1) ^ d) * (k + 1) ^ (112 * d) := by
          rw [mul_pow, ← pow_mul, ← Nat.mul_assoc]
  -- Asymptotics at index m with base 2, epsilon chosen so the prefactor is ≤ 1.
  have hlim := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (112 * d)
    (show (1 : ℝ) < 2 by norm_num)).bound
    (show (0 : ℝ) < (((C * (22 * 4 ^ 112 + 1190 + 1) ^ d * 4 ^ (112 * d) : ℕ) : ℝ) + 1)⁻¹
      by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlim
  refine Filter.eventually_atTop.mpr ⟨max (2 * N + 2) 2, ?_⟩
  intro k hk
  set m := k / 2 with hm
  have hmN : N ≤ m := by omega
  have hk4 : k + 1 ≤ 4 * m := by omega
  have ha := hN m hmN
  change ‖((m : ℝ)) ^ (112 * d)‖ ≤
    (((C * (22 * 4 ^ 112 + 1190 + 1) ^ d * 4 ^ (112 * d) : ℕ) : ℝ) + 1)⁻¹ *
      ‖(2 : ℝ) ^ m‖ at ha
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at ha
  -- The prefactor times epsilon is at most one.
  have hXnn : (0 : ℝ) ≤ ((C * (22 * 4 ^ 112 + 1190 + 1) ^ d * 4 ^ (112 * d) : ℕ) : ℝ) := by
    positivity
  have hεnn : (0 : ℝ) ≤ (((C * (22 * 4 ^ 112 + 1190 + 1) ^ d * 4 ^ (112 * d) : ℕ) : ℝ) + 1)⁻¹ := by
    positivity
  have hcancel := mul_inv_cancel₀
    (show ((C * (22 * 4 ^ 112 + 1190 + 1) ^ d * 4 ^ (112 * d) : ℕ) : ℝ) + 1 ≠ 0 by positivity)
  have hε1 : ((C * (22 * 4 ^ 112 + 1190 + 1) ^ d * 4 ^ (112 * d) : ℕ) : ℝ) *
      (((C * (22 * 4 ^ 112 + 1190 + 1) ^ d * 4 ^ (112 * d) : ℕ) : ℝ) + 1)⁻¹ ≤ 1 := by
    calc ((C * (22 * 4 ^ 112 + 1190 + 1) ^ d * 4 ^ (112 * d) : ℕ) : ℝ) *
          (((C * (22 * 4 ^ 112 + 1190 + 1) ^ d * 4 ^ (112 * d) : ℕ) : ℝ) + 1)⁻¹
        ≤ (((C * (22 * 4 ^ 112 + 1190 + 1) ^ d * 4 ^ (112 * d) : ℕ) : ℝ) + 1) *
          (((C * (22 * 4 ^ 112 + 1190 + 1) ^ d * 4 ^ (112 * d) : ℕ) : ℝ) + 1)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hεnn
      _ = 1 := hcancel
  have hk4R : (k : ℝ) + 1 ≤ 4 * (m : ℝ) := by exact_mod_cast hk4
  have hreal : ((C * (compactBound k + 1) ^ d : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
    calc ((C * (compactBound k + 1) ^ d : ℕ) : ℝ)
        ≤ ((C * (22 * 4 ^ 112 + 1190 + 1) ^ d : ℕ) : ℝ) * ((k : ℝ) + 1) ^ (112 * d) := by
          exact_mod_cast hCD k
      _ ≤ ((C * (22 * 4 ^ 112 + 1190 + 1) ^ d : ℕ) : ℝ) * (4 * (m : ℝ)) ^ (112 * d) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (by positivity) hk4R _
      _ = ((C * (22 * 4 ^ 112 + 1190 + 1) ^ d * 4 ^ (112 * d) : ℕ) : ℝ) * (m : ℝ) ^ (112 * d) := by
          rw [Nat.cast_mul _ (4 ^ (112*d)), Nat.cast_pow (α := ℝ) 4, Nat.cast_ofNat,
            mul_pow (4 : ℝ), mul_assoc]
      _ ≤ ((C * (22 * 4 ^ 112 + 1190 + 1) ^ d * 4 ^ (112 * d) : ℕ) : ℝ) *
            ((((C * (22 * 4 ^ 112 + 1190 + 1) ^ d * 4 ^ (112 * d) : ℕ) : ℝ) + 1)⁻¹ *
              (2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left ha hXnn
      _ = (((C * (22 * 4 ^ 112 + 1190 + 1) ^ d * 4 ^ (112 * d) : ℕ) : ℝ) *
            (((C * (22 * 4 ^ 112 + 1190 + 1) ^ d * 4 ^ (112 * d) : ℕ) : ℝ) + 1)⁻¹) *
            (2 : ℝ) ^ m := (mul_assoc _ _ _).symm
      _ ≤ 1 * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hε1 (by positivity)
      _ = ((2 ^ m : ℕ) : ℝ) := by rw [one_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact_mod_cast hreal

/-- Funding for the actual visit seed: for any fixed `C, d`, eventually every
parent `p` at level `k` with component width and record count at most
`2 ^ (2k)` satisfies `C * (size (p.seed r) + 1) ^ d ≤ 2 ^ (k / 2)`. -/
theorem eventually_seed_funding (C d : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (p : Parent) (_ : p.k = k),
      p.s.w = componentBits k → count (A k) p.s ≤ 2 ^ (2 * k) →
      ∀ r : Fin (W p.k), C * (size (p.seed r) + 1) ^ d ≤ 2 ^ (k / 2) := by
  filter_upwards [eventually_poly_compactBound_le_pow_half C d] with k hk p hpk hw hcnt r
  have hw' : p.s.w = componentBits p.k := by rw [hpk]; exact hw
  have hcnt' : count (A p.k) p.s ≤ 2 ^ (2 * p.k) := by rw [hpk]; exact hcnt
  have hseed := seed_size_le p r hw' hcnt'
  have hmono : C * (size (p.seed r) + 1) ^ d ≤ C * (compactBound k + 1) ^ d := by
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    rw [← hpk]
    omega
  exact hmono.trans hk

/-- The concrete degree/coefficient produced by `Parent.axisHeaders` are
funded eventually by `2 ^ (k / 2)` at the actual seed. -/
theorem eventually_axis_seed_funding :
    ∃ d C : ℕ, ∀ᶠ k : ℕ in Filter.atTop, ∀ (p : Parent) (_ : p.k = k),
      p.s.w = componentBits k → count (A k) p.s ≤ 2 ^ (2 * k) →
      ∀ r : Fin (W p.k), C * (size (p.seed r) + 1) ^ d ≤ 2 ^ (k / 2) := by
  obtain ⟨d, C, _⟩ := Parent.axisHeaders
  exact ⟨d, C, eventually_seed_funding C d⟩

#print axioms seed_size_le
#print axioms compactBound_add_one_le
#print axioms eventually_poly_compactBound_le_pow_half
#print axioms eventually_seed_funding
#print axioms eventually_axis_seed_funding

end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

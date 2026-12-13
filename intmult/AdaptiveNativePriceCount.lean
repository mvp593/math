/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePencilReal

/-!
# Adaptive native price count (completion-proof chapters 03 and 04)

Budgeting for the stage/query sweeps of chapter 03 §2 (one generated
pencil per stage `s`, one affine query `q` at a time) and chapter 04 §2
(fixed polynomial-in-template factors made of such sweeps):

* For a `Slice a`, the number of `(stage, query)` pairs is
  `a.tree.stageLen * (a.m + 1)`, and this is at most `(largeR a.m) ^ 12`.
  Indeed validity gives `stageLen = grade` (03 §2: product stages add,
  sum stages repeat the common child stage length), the grade is at most
  `largeG a.m ≤ a.m ^ 10`, `a.m + 1 ≤ a.m * a.m`, and `a.m ≤ largeR a.m`.
* Consequently any per-`(s, q)` quantity bounded by a fixed `B` sums over
  all stage/query pairs to at most `(largeR a.m) ^ 12 * B`; instantiated
  with the path count `(a.tree.paths s q).length ≤ 2 * a.tree.treeSize
  ≤ 2 * (largeR a.m) ^ 12` this prices the full stage/query sweep.

No downstream or Walsh-visit imports; only `AdaptiveNativePencilReal`
(and its transitive closure) is used.
-/

namespace AdaptiveTape.NativePrice

open AdaptiveTape.NativeSite AdaptiveTape.NativeLarge
open AdaptiveTape.NativePairLoop.Path

/-- Every valid formula has `stageLen = grade`: leaves agree, products
add both quantities, and validity of a sum node gives
`b = max u.stageLen v.stageLen`. -/
theorem stageLen_eq_grade_of_valid (f : Formula) (h : f.valid) :
    f.stageLen = f.grade := by
  induction f with
  | leaf cs => rfl
  | prod u v ihu ihv =>
    obtain ⟨hu, hv⟩ := h
    simp [Formula.stageLen, Formula.grade, ihu hu, ihv hv]
  | sum id b u v ihu ihv =>
    obtain ⟨hu, hv, hb⟩ := h
    simp only [Formula.stageLen, Formula.grade]
    rw [hb, ihu hu, ihv hv]

/-- `Nat.clog 2 m ≤ m`, via `m ≤ 2 ^ m`. -/
theorem largeD_le_self (m : ℕ) : largeD m ≤ m :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le

/-- Crude grade bound: `largeG m ≤ m ^ 10` for `m ≥ 2`
(`Nat.sqrt x ≤ x`, `Nat.clog 2 m ≤ m`, so `largeG m ≤ 28 * m ^ 2`). -/
theorem largeG_le_pow_ten {m : ℕ} (hm : 2 ≤ m) : largeG m ≤ m ^ 10 := by
  have hd : largeD m ≤ m := largeD_le_self m
  have hsqrt : Nat.sqrt (m * (6 * largeD m)) ≤ 6 * m * m := by
    calc Nat.sqrt (m * (6 * largeD m)) ≤ m * (6 * largeD m) := Nat.sqrt_le_self _
    _ ≤ m * (6 * m) := Nat.mul_le_mul_left m (Nat.mul_le_mul_left 6 hd)
    _ = 6 * m * m := by ring
  have hg : largeG m ≤ 24 * m * m + 4 := by
    unfold largeG
    calc 4 * (Nat.sqrt (m * (6 * largeD m)) + 1)
        = 4 * Nat.sqrt (m * (6 * largeD m)) + 4 := by ring
    _ ≤ 4 * (6 * m * m) + 4 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 4 hsqrt) 4
    _ = 24 * m * m + 4 := by ring
  have hm8 : 28 ≤ m ^ 8 := by
    calc (28 : ℕ) ≤ 2 ^ 8 := by norm_num
    _ ≤ m ^ 8 := Nat.pow_le_pow_left hm 8
  have hmm : (1 : ℕ) ≤ m * m := by
    have hpos : 0 < m * m := Nat.mul_pos (by omega) (by omega)
    omega
  have h4 : (4 : ℕ) ≤ 4 * (m * m) := Nat.mul_le_mul_left 4 hmm
  calc largeG m ≤ 24 * m * m + 4 := hg
  _ ≤ 24 * (m * m) + 4 * (m * m) := by
      have hrewrite : (24 : ℕ) * m * m = 24 * (m * m) := by ring
      rw [hrewrite]
      exact Nat.add_le_add_left h4 _
  _ = 28 * (m * m) := by ring
  _ ≤ m ^ 8 * (m * m) := Nat.mul_le_mul_right _ hm8
  _ = m ^ 10 := by
      have hmm2 : m * m = m ^ 2 := by ring
      rw [hmm2, ← pow_add]

/-- `m ≤ largeR m` for `m ≥ 2`: `m ≤ 2 ^ d ≤ 2 ^ (6 d ^ 2) = largeR m`
for `d = Nat.clog 2 m ≥ 1`. -/
theorem le_largeR {m : ℕ} (hm : 2 ≤ m) : m ≤ largeR m := by
  have hd1 : 1 ≤ largeD m := Nat.clog_pos (by decide) (by omega)
  have hle : largeD m ≤ largeD m * (6 * largeD m) := by
    calc largeD m = largeD m * 1 := by ring
    _ ≤ largeD m * (6 * largeD m) :=
        Nat.mul_le_mul_left _ (by omega)
  calc m ≤ 2 ^ largeD m := Nat.le_pow_clog (by decide : 1 < 2) m
  _ ≤ 2 ^ (largeD m * (6 * largeD m)) :=
      Nat.pow_le_pow_right (by decide) hle
  _ = largeR m := rfl

/-- The slice tree is the large predictor at `largeG a.m`. -/
theorem tree_eq (a : Slice) :
    a.tree = Formula.predictor a.β a.start (largeG a.m) := rfl

/-- **Stage/query count bound.** For a slice `a`,
`a.tree.stageLen * (a.m + 1) ≤ (largeR a.m) ^ 12`: there are at most
`(largeR a.m) ^ 12` stage/query sweep pairs. -/
theorem stageLen_mul_query_le (a : Slice) :
    a.tree.stageLen * (a.m + 1) ≤ (largeR a.m) ^ 12 := by
  have hm : 2 ≤ a.m := a.arity
  obtain ⟨hvalid, hgrade, _⟩ := large_predictor_bounds hm a.β a.start
  have hstage : a.tree.stageLen ≤ a.m ^ 10 := by
    rw [tree_eq, stageLen_eq_grade_of_valid _ hvalid]
    exact le_trans hgrade (largeG_le_pow_ten hm)
  have hq : a.m + 1 ≤ a.m * a.m := by
    calc a.m + 1 ≤ a.m + a.m := by omega
    _ = 2 * a.m := by ring
    _ ≤ a.m * a.m := Nat.mul_le_mul_right a.m hm
  calc a.tree.stageLen * (a.m + 1) ≤ a.m ^ 10 * (a.m * a.m) :=
        Nat.mul_le_mul hstage hq
  _ = a.m ^ 12 := by ring
  _ ≤ (largeR a.m) ^ 12 := Nat.pow_le_pow_left (le_largeR hm) 12

/-- Generic sweep budget: a per-`(s, q)` bound `B` summed over all
`stageLen * (m + 1)` stage/query pairs of a slice `a` costs at most
`(largeR a.m) ^ 12 * B`. -/
theorem stage_query_sum_le (a : Slice) (f : ℕ → ℕ → ℕ) (B : ℕ)
    (h : ∀ s q, f s q ≤ B) :
    ∑ s ∈ Finset.range a.tree.stageLen, ∑ q ∈ Finset.range (a.m + 1), f s q
      ≤ (largeR a.m) ^ 12 * B := by
  have hsum : ∑ s ∈ Finset.range a.tree.stageLen,
        ∑ q ∈ Finset.range (a.m + 1), f s q
      ≤ ∑ _s ∈ Finset.range a.tree.stageLen,
        ∑ _q ∈ Finset.range (a.m + 1), B :=
    Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun q _ => h s q
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  refine le_trans hsum ?_
  have hcount := stageLen_mul_query_le a
  calc a.tree.stageLen * ((a.m + 1) * B) = (a.tree.stageLen * (a.m + 1)) * B := by
        ring
  _ ≤ (largeR a.m) ^ 12 * B := Nat.mul_le_mul_right B hcount

/-- Path-count sweep budget: at each stage/query pair the number of
active paths is at most `2 * (largeR a.m) ^ 12`, so the total number of
paths over the whole stage/query sweep is at most
`2 * (largeR a.m) ^ 24`. -/
theorem paths_stage_query_sum_le (a : Slice) :
    ∑ s ∈ Finset.range a.tree.stageLen, ∑ q ∈ Finset.range (a.m + 1),
        (a.tree.paths s q).length
      ≤ 2 * (largeR a.m) ^ 24 := by
  have hm : 2 ≤ a.m := a.arity
  obtain ⟨_, _, hsize⟩ := large_predictor_bounds hm a.β a.start
  have hpath : ∀ s q, (a.tree.paths s q).length ≤ 2 * (largeR a.m) ^ 12 := by
    intro s q
    have h1 := Formula.paths_le a.tree s q
    have h2 : a.tree.treeSize ≤ (largeR a.m) ^ 12 := by
      rw [tree_eq]
      exact hsize
    omega
  have h := stage_query_sum_le a (fun s q => (a.tree.paths s q).length)
    (2 * (largeR a.m) ^ 12) hpath
  have heq : (largeR a.m) ^ 12 * (2 * (largeR a.m) ^ 12)
      = 2 * (largeR a.m) ^ 24 := by
    have hpow : (largeR a.m) ^ 12 * (largeR a.m) ^ 12 = (largeR a.m) ^ 24 := by
      rw [← pow_add]
    calc (largeR a.m) ^ 12 * (2 * (largeR a.m) ^ 12)
        = 2 * ((largeR a.m) ^ 12 * (largeR a.m) ^ 12) := by ring
    _ = 2 * (largeR a.m) ^ 24 := by rw [hpow]
  exact le_trans h (le_of_eq heq)

#print axioms stageLen_eq_grade_of_valid
#print axioms largeG_le_pow_ten
#print axioms le_largeR
#print axioms stageLen_mul_query_le
#print axioms stage_query_sum_le
#print axioms paths_stage_query_sum_le

end AdaptiveTape.NativePrice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

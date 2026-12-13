/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLargeFormula
import AdaptiveNativeGateTree

/-!
# Adaptive native pad grade (completion-proof chapters 03 and 04)

For `m ≥ 2`, with `largeG m = 4 * (Nat.sqrt (m * (6 * Nat.clog 2 m)) + 1)`
from `AdaptiveNativeLargeFormula`, this proves the crude polynomial bound
`largeG m ≤ m ^ 10`, specializes it to the grade of the large predictor
`Formula.predictor β start (largeG m)` (whose grade is at most `largeG m`
by `large_predictor_bounds` in `AdaptiveNativeGateTree`, chapter 03), and
shows that predictor has `stageLen = grade` (validity forces the sum-node
alignment of chapter 03 §2). No downstream or Walsh-visit imports are used.
-/

namespace AdaptiveTape.NativeLarge

open AdaptiveTape.NativePairLoop.Path

/-- `Nat.clog 2 m ≤ m`, via `m ≤ 2 ^ m`. -/
theorem largeD_le_self (m : ℕ) : largeD m ≤ m :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le

/-- **Pad grade bound.** For `m ≥ 2`, `largeG m ≤ m ^ 10`.

Proof is deliberately crude: `Nat.sqrt x ≤ x`, `Nat.clog 2 m ≤ m`, so
`largeG m ≤ 24 * m * m + 4 ≤ 28 * m ^ 2 ≤ m ^ 10` since `m ≥ 2`. -/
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

/-- Explicit (unfolded) form of `largeG_le_pow_ten`. -/
theorem largeG_le_pow_ten_explicit {m : ℕ} (hm : 2 ≤ m) :
    4 * (Nat.sqrt (m * (6 * Nat.clog 2 m)) + 1) ≤ m ^ 10 :=
  largeG_le_pow_ten hm

/-- Predictor grade bound at `largeG m`: its grade is at most `largeG m`
(the chapter-03/04 bound from `large_predictor_bounds`). -/
theorem large_predictor_grade_le_largeG {m : ℕ} (hm : 2 ≤ m)
    (β : Fin m → ZMod 2) (start : ℤ) :
    (Formula.predictor β start (largeG m)).grade ≤ largeG m :=
  (large_predictor_bounds hm β start).2.1

/-- Predictor grade bound specialized to the polynomial bound:
the grade at `largeG m` is at most `m ^ 10` for `m ≥ 2`. -/
theorem large_predictor_grade_le_pow_ten {m : ℕ} (hm : 2 ≤ m)
    (β : Fin m → ZMod 2) (start : ℤ) :
    (Formula.predictor β start (largeG m)).grade ≤ m ^ 10 :=
  le_trans (large_predictor_grade_le_largeG hm β start) (largeG_le_pow_ten hm)

/-- Every valid formula has `stageLen = grade`: leaves agree, products add
both quantities, and validity of a sum node gives
`b = max u.stageLen v.stageLen`. -/
theorem stageLen_eq_grade_of_valid_local (f : Formula) (h : f.valid) :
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

/-- The large predictor at `largeG m` is valid, hence its `stageLen`
equals its `grade`. -/
theorem large_predictor_stageLen_eq_grade {m : ℕ} (hm : 2 ≤ m)
    (β : Fin m → ZMod 2) (start : ℤ) :
    (Formula.predictor β start (largeG m)).stageLen =
      (Formula.predictor β start (largeG m)).grade :=
  stageLen_eq_grade_of_valid_local _
    (large_predictor_bounds hm β start).1

/-- Bundle: the large predictor is valid, has `grade = stageLen`, and
both are at most `m ^ 10` for `m ≥ 2`. -/
theorem large_predictor_grade_stageLen_le_pow_ten {m : ℕ} (hm : 2 ≤ m)
    (β : Fin m → ZMod 2) (start : ℤ) :
    (Formula.predictor β start (largeG m)).valid ∧
      (Formula.predictor β start (largeG m)).grade ≤ m ^ 10 ∧
      (Formula.predictor β start (largeG m)).stageLen =
        (Formula.predictor β start (largeG m)).grade ∧
      (Formula.predictor β start (largeG m)).stageLen ≤ m ^ 10 := by
  have hvalid := (large_predictor_bounds hm β start).1
  have hgrade := large_predictor_grade_le_pow_ten hm β start
  have hstage := large_predictor_stageLen_eq_grade hm β start
  exact ⟨hvalid, hgrade, hstage, hstage ▸ hgrade⟩

#print axioms largeD_le_self
#print axioms largeG_le_pow_ten
#print axioms largeG_le_pow_ten_explicit
#print axioms large_predictor_grade_le_largeG
#print axioms large_predictor_grade_le_pow_ten
#print axioms stageLen_eq_grade_of_valid_local
#print axioms large_predictor_stageLen_eq_grade
#print axioms large_predictor_grade_stageLen_le_pow_ten

end AdaptiveTape.NativeLarge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

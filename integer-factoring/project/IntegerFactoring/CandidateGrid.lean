/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateGeometry
import IntegerFactoring.FactoringSchedule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace IntegerFactoring

/-- Compare with a closed interval using the common denominator `den * invWidth`. -/
def inMarkCell (num den invWidth low high width a : Nat) : Bool :=
  let left := a * (den * invWidth)
  decide ((num * invWidth + low * den) * width ≤ left ∧
    left ≤ (num * invWidth + high * den) * width)

theorem inMarkCell_iff {num den invWidth low high width a : Nat}
    (hd : 0 < den) (hi : 0 < invWidth) (hw : 0 < width) :
    inMarkCell num den invWidth low high width a = true ↔
      (num : ℚ) / den + (low : ℚ) / invWidth ≤ (a : ℚ) / width ∧
      (a : ℚ) / width ≤ (num : ℚ) / den + (high : ℚ) / invWidth := by
  have hden : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hd
  have hinv : (0 : ℚ) < (invWidth : ℚ) := by exact_mod_cast hi
  have hwidth : (0 : ℚ) < (width : ℚ) := by exact_mod_cast hw
  have hc : (0 : ℚ) < ((den * invWidth : Nat) : ℚ) := by
    push_cast
    exact mul_pos hden hinv
  have hcombine (j : Nat) : (num : ℚ) / den + (j : ℚ) / invWidth =
      ((num * invWidth + j * den : Nat) : ℚ) / ((den * invWidth : Nat) : ℚ) := by
    push_cast
    field_simp [hden.ne', hinv.ne'] <;> ring
  rw [hcombine low, hcombine high, div_le_div_iff₀ hc hwidth, div_le_div_iff₀ hwidth hc]
  simp only [inMarkCell, decide_eq_true_eq, ← Nat.cast_mul, Nat.cast_le]

def candidateInverseGridWidth (bits : Nat) : Nat := 2 ^ (3 * factoringHeight bits)

def inCandidateGrid (degree width invWidth a : Nat) : Bool :=
  inMarkCell 3 4 invWidth 0 1 width a ||
    (List.range degree).any (fun j =>
      inMarkCell (2 * j + 1) (4 * degree) invWidth 1 2 width a ||
      inMarkCell (2 * j + 2) (4 * degree) invWidth 1 2 width a)

theorem inCandidateGrid_iff {degree width invWidth a : Nat}
    (hd : 0 < degree) (hw : 0 < width) (hi : 0 < invWidth) :
    inCandidateGrid degree width invWidth a = true ↔
      (3 / 4 : ℚ) ≤ (a : ℚ) / width ∧ (a : ℚ) / width ≤ 3 / 4 + 1 / (invWidth : ℚ) ∨
      ∃ j < degree, ∃ second : Bool,
        candidateCenter degree second j + 1 / (invWidth : ℚ) ≤ (a : ℚ) / width ∧
        (a : ℚ) / width ≤ candidateCenter degree second j + 2 / (invWidth : ℚ) := by
  have h4d : 0 < 4 * degree := Nat.mul_pos (by decide) hd
  simp only [inCandidateGrid, Bool.or_eq_true, inMarkCell_iff (by decide : 0 < (4 : Nat)) hi hw,
    inMarkCell_iff h4d hi hw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_div, add_zero,
    List.any_eq_true, List.mem_range]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j, hj, h | h⟩
    · exact ⟨j, hj, false, by simpa [candidateCenter] using h⟩
    · exact ⟨j, hj, true, by simpa [candidateCenter] using h⟩
  · rintro ⟨j, hj, second, h⟩
    cases second with
    | false => exact ⟨j, hj, Or.inl (by simpa [candidateCenter] using h)⟩
    | true => exact ⟨j, hj, Or.inr (by simpa [candidateCenter] using h)⟩

/-- Every accepted grid cell is at least one grid width from every
root center, including centers in the opposite field. -/
theorem inCandidateGrid_separated {degree width invWidth a : Nat}
    (hd : 0 < degree) (hw : 0 < width) (hroom : 16 * degree ≤ invWidth)
    (hg : inCandidateGrid degree width invWidth a = true)
    (side : Bool) {i : Nat} (hi : i < degree) :
    (1 : ℚ) / (invWidth : ℚ) ≤ |(a : ℚ) / (width : ℚ) - candidateCenter degree side i| := by
  let den := (4 : ℚ) * (degree : ℚ)
  let δ := (1 : ℚ) / (invWidth : ℚ)
  let t := (a : ℚ) / (width : ℚ)
  let pos (b : Bool) (j : Nat) := 2 * j + if b then 2 else 1
  have hiw : 0 < invWidth := by omega
  have hd' : (0 : ℚ) < degree := by exact_mod_cast hd
  have hden : 0 < den := by dsimp [den]; positivity
  have hcenter (b : Bool) (j : Nat) :
      candidateCenter degree b j = (pos b j : ℚ) / den := by
    simp only [candidateCenter, pos, den, Nat.cast_mul, Nat.cast_ofNat]
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hfour : 4 * δ ≤ 1 / den := by
    have hroom' : 4 * den ≤ (invWidth : ℚ) := by
      change 4 * (4 * (degree : ℚ)) ≤ (invWidth : ℚ)
      exact_mod_cast (show 4 * (4 * degree) ≤ invWidth by omega)
    calc
      _ ≤ 4 * (1 / (4 * den)) := by
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hroom') (by norm_num)
      _ = _ := by field_simp [hden.ne'] <;> ring
  rcases (inCandidateGrid_iff hd hw hiw).mp hg with ⟨hbase, _⟩ | ⟨j, _, other, hlo, hhi⟩
  · have hc : candidateCenter degree side i ≤ 1 / 2 := by
      rw [hcenter]
      apply (div_le_iff₀ hden).mpr
      have hnum : (pos side i : ℚ) ≤ (2 * degree : Nat) := by
        exact_mod_cast (show pos side i ≤ 2 * degree by dsimp [pos]; cases side <;> simp <;> omega)
      push_cast at hnum
      dsimp [den]
      linarith only [hnum]
    have hδ' : δ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 4 ≤ invWidth by omega))
    have hbase' : (3 / 4 : ℚ) ≤ t := hbase
    exact (show δ ≤ t - candidateCenter degree side i by linarith only [hc, hδ', hbase']).trans (le_abs_self _)
  · change candidateCenter degree other j + δ ≤ t at hlo
    have hhi' : t ≤ candidateCenter degree other j + 2 * δ := by
      simpa only [δ, mul_one_div] using hhi
    rcases le_or_gt (pos side i) (pos other j) with hle | hlt
    · have hc : candidateCenter degree side i ≤ candidateCenter degree other j := by
        rw [hcenter, hcenter]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hden.le
      exact (show δ ≤ t - candidateCenter degree side i by linarith only [hlo, hc]).trans (le_abs_self _)
    · have hc : candidateCenter degree other j + 1 / den ≤ candidateCenter degree side i := by
        rw [hcenter, hcenter, ← add_div]
        apply div_le_div_of_nonneg_right _ hden.le
        exact_mod_cast (Nat.succ_le_of_lt hlt)
      have habs : δ ≤ -(t - candidateCenter degree side i) := by linarith only [hhi', hc, hfour, hδ]
      exact habs.trans (neg_le_abs _)

theorem candidateInverseGridWidth_room (bits : Nat) (hd : 2 ≤ factoringDegree bits) :
    16 * factoringDegree bits ≤ candidateInverseGridWidth bits := by
  let d := factoringDegree bits
  let h := factoringHeight bits
  have hh : d ≤ h := Nat.le_mul_of_pos_right _ (by simp [factoringLog])
  calc
    16 * d ≤ 16 * 2 ^ d := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := d)).le
    _ = 2 ^ (4 + d) := by rw [Nat.pow_add]
    _ ≤ 2 ^ (3 * h) := Nat.pow_le_pow_right (by decide) (by omega)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

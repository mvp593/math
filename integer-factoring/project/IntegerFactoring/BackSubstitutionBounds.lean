/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.AffineRelationFamily

namespace IntegerFactoring

/-- Bounds for a pivot row, including the right-hand side. -/
def pivotRowBound (width height : Nat) (row : RelationEquation) : Prop :=
  row.1.length ≤ width ∧ row.2.natAbs ≤ height ∧ ∀ a ∈ row.1, a.natAbs ≤ height

/-- Back substitution multiplies the common scale and all coordinates by at
most one factor per pivot. The factor accounts for the whole row dot product. -/
theorem backSubstitute_magnitude (free : List Int) (pivots : RelationPivots) (width height freeHeight : Nat)
    (hf : ∀ a ∈ free, a.natAbs ≤ freeHeight)
    (hp : ∀ row, some row ∈ pivots → pivotRowBound width height row) :
    let factor := height * (width + 1) + freeHeight + 1
    let point := backSubstitute free pivots
    point.1.natAbs ≤ factor ^ pivots.length ∧ ∀ a ∈ point.2, a.natAbs ≤ factor ^ pivots.length := by
  let factor := height * (width + 1) + freeHeight + 1
  induction pivots generalizing free with
  | nil => simp [backSubstitute]
  | cons pivot ps ih =>
    let tail := backSubstitute (free.drop 1) ps
    let B := factor ^ ps.length
    have hfTail (a : Int) (ha : a ∈ free.drop 1) : a.natAbs ≤ freeHeight := by
      apply hf a
      cases free with
      | nil => cases ha
      | cons a xs => exact List.mem_cons.mpr (Or.inr ha)
    obtain ⟨hscale, htail⟩ := ih (free.drop 1) hfTail
      (fun row hr => hp row (List.mem_cons.mpr (Or.inr hr)))
    change tail.1.natAbs ≤ B at hscale
    change ∀ a ∈ tail.2, a.natAbs ≤ B at htail
    have hfactor : 1 ≤ factor := Nat.succ_pos _
    have hwidth : height ≤ height * (width + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hheight : height ≤ factor := Nat.le_trans hwidth (by dsimp only [factor]; omega)
    have hfreeHeight : freeHeight ≤ factor :=
      Nat.le_trans (Nat.le_add_left freeHeight (height * (width + 1))) (Nat.le_add_right _ 1)
    have hnext : factor ^ (ps.length + 1) = factor * B := by rw [Nat.pow_succ, Nat.mul_comm]
    cases pivot with
    | none =>
      have hfirst : (free.headD 0).natAbs ≤ freeHeight := by
        cases free with
        | nil => exact Nat.zero_le _
        | cons a xs => exact hf a (List.mem_cons.mpr (Or.inl rfl))
      change tail.1.natAbs ≤ factor ^ (ps.length + 1) ∧
        ∀ a ∈ (free.headD 0 * tail.1 :: tail.2), a.natAbs ≤ factor ^ (ps.length + 1)
      rw [hnext]
      have hbase : B ≤ factor * B := Nat.le_mul_of_pos_left _ hfactor
      refine ⟨Nat.le_trans hscale hbase, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (Nat.le_trans hfirst hfreeHeight) hscale
      · exact Nat.le_trans (htail a ha) hbase
    | some row =>
      obtain ⟨hrowWidth, hrowRight, hrowCoeff⟩ := hp row (List.mem_cons.mpr (Or.inl rfl))
      have hlead : (equationLead row).natAbs ≤ height := by
        obtain ⟨cs, rhs⟩ := row
        cases cs with
        | nil => exact Nat.zero_le _
        | cons a rest => exact hrowCoeff a (List.mem_cons.mpr (Or.inl rfl))
      have hdot : (relationDot (equationTail row).1 tail.2).natAbs ≤ (height * B) * width := by
        apply Nat.le_trans (relationDot_magnitude _ _ height B ?_ htail)
        · apply Nat.mul_le_mul_left
          change (row.1.drop 1).length ≤ width
          rw [List.length_drop]
          omega
        · intro a ha
          apply hrowCoeff a
          obtain ⟨cs, rhs⟩ := row
          cases cs with
          | nil => cases ha
          | cons first rest => exact List.mem_cons.mpr (Or.inr ha)
      let a := equationLead row
      let num := row.2 * tail.1 - relationDot (equationTail row).1 tail.2
      change (a * tail.1).natAbs ≤ factor ^ (ps.length + 1) ∧
        ∀ v ∈ num :: tail.2.map (a * ·), v.natAbs ≤ factor ^ (ps.length + 1)
      rw [hnext]
      refine ⟨?_, ?_⟩
      · rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (Nat.le_trans hlead hheight) hscale
      · intro v hv
        rcases List.mem_cons.mp hv with he | hv
        · rw [he]
          dsimp only [num]
          calc
            _ ≤ (row.2 * tail.1).natAbs + (relationDot (equationTail row).1 tail.2).natAbs := Int.natAbs_sub_le _ _
            _ ≤ height * B + (height * B) * width := by
              rw [Int.natAbs_mul]
              exact Nat.add_le_add (Nat.mul_le_mul hrowRight hscale) hdot
            _ = (height * (width + 1)) * B := by rw [Nat.mul_succ, Nat.add_mul]; ac_rfl
            _ ≤ factor * B := Nat.mul_le_mul_right _ (by dsimp only [factor]; omega)
        · obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hv
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (Nat.le_trans hlead hheight) (htail v hv')

/-- A common power-of-two bound for the scale and coordinates produced by
back substitution, in terms of input widths and the number of pivots. -/
theorem backSubstitute_power_bound (free : List Int) (pivots : RelationPivots)
    (width pivotBits widthBits freeBits : Nat) (hw : width + 1 ≤ 2 ^ widthBits)
    (hf : ∀ a ∈ free, a.natAbs ≤ 2 ^ freeBits)
    (hp : ∀ row, some row ∈ pivots → pivotRowBound width (2 ^ pivotBits) row) :
    let bits := pivots.length * (max (pivotBits + widthBits) freeBits + 2)
    let point := backSubstitute free pivots
    point.1.natAbs ≤ 2 ^ bits ∧ ∀ a ∈ point.2, a.natAbs ≤ 2 ^ bits := by
  let m := max (pivotBits + widthBits) freeBits
  have ha : 2 ^ pivotBits * (width + 1) ≤ 2 ^ m := by
    calc
      _ ≤ 2 ^ pivotBits * 2 ^ widthBits := Nat.mul_le_mul_left _ hw
      _ = 2 ^ (pivotBits + widthBits) := (Nat.pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..)
  have hb : 2 ^ freeBits ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..)
  have hfactor : 2 ^ pivotBits * (width + 1) + 2 ^ freeBits + 1 ≤ 2 ^ (m + 2) := by
    rw [Nat.pow_add]
    have hpos := Nat.two_pow_pos m
    omega
  have hpower : (2 ^ pivotBits * (width + 1) + 2 ^ freeBits + 1) ^ pivots.length ≤
      2 ^ (pivots.length * (m + 2)) := by
    rw [Nat.mul_comm pivots.length, Nat.pow_mul]
    exact Nat.pow_le_pow_left hfactor _
  obtain ⟨hscale, hcoeff⟩ := backSubstitute_magnitude free pivots width (2 ^ pivotBits) (2 ^ freeBits) hf hp
  exact ⟨Nat.le_trans hscale hpower, fun a ha => Nat.le_trans (hcoeff a ha) hpower⟩

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Lean.Elab.Tactic.Omega

namespace AdaptiveTape

/-- Rounding the first source upward gives a residue strictly below the multiplier. -/
theorem firstOfRun {modulus multiplier run : Nat} (positive : 0 < multiplier) :
    let base := modulus * run / multiplier
    let rem := modulus * run % multiplier
    let first := base + if rem = 0 then 0 else 1
    let residue := if rem = 0 then 0 else multiplier - rem
    multiplier * first = modulus * run + residue ∧ residue < multiplier := by
  dsimp only
  have splitRun := Nat.div_add_mod (modulus * run) multiplier
  have smallRem := Nat.mod_lt (modulus * run) positive
  by_cases divides : modulus * run % multiplier = 0
  · simp only [divides, ite_true, Nat.add_zero] at splitRun ⊢
    exact ⟨splitRun, positive⟩
  · simp only [divides, ite_false, Nat.mul_add, Nat.mul_one]
    omega

/-- The retained cells of the padded residue row, with the possible final cell separated. -/
theorem keepCell {modulus multiplier residue slot : Nat}
    (positive : 0 < multiplier) (short : residue < multiplier) :
    multiplier * slot + residue < modulus ↔
      slot < modulus / multiplier ∨
        slot = modulus / multiplier ∧ residue < modulus % multiplier := by
  have split := Nat.div_add_mod modulus multiplier
  have quotient : (multiplier * slot + residue) / multiplier = slot := by
    rw [Nat.mul_add_div positive, Nat.div_eq_of_lt short, Nat.add_zero]
  constructor
  · intro retained
    have slotBound : slot ≤ modulus / multiplier := by
      rw [← quotient]
      exact Nat.div_le_div_right (Nat.le_of_lt retained)
    by_cases smaller : slot < modulus / multiplier
    · exact Or.inl smaller
    · have equal : slot = modulus / multiplier := by omega
      right
      refine ⟨equal, ?_⟩
      rw [equal] at retained
      omega
  · rintro (smaller | ⟨equal, last⟩)
    · have nextSlot := Nat.mul_le_mul_left multiplier (Nat.succ_le_of_lt smaller)
      rw [Nat.mul_succ] at nextSlot
      omega
    · rw [equal]
      omega

/-- Successive source positions in one run have the same quotient and increasing residues. -/
theorem withinRun {modulus multiplier first run residue slot : Nat}
    (positive : 0 < modulus)
    (start : multiplier * first = modulus * run + residue)
    (retained : residue + multiplier * slot < modulus) :
    multiplier * (first + slot) / modulus = run ∧
      multiplier * (first + slot) % modulus = residue + multiplier * slot := by
  rw [Nat.mul_add, start, Nat.add_assoc, Nat.mul_add_div positive,
    Nat.mul_add_mod, Nat.div_eq_of_lt retained, Nat.add_zero, Nat.mod_eq_of_lt retained]
  exact ⟨rfl, rfl⟩

/-- Recover the short residue tag using the run quotient. -/
theorem runTag {modulus multiplier first run residue : Nat}
    (short : residue < multiplier)
    (start : multiplier * first = modulus * run + residue) :
    (residue : Int) = (-(modulus : Int) * (run : Int)) % (multiplier : Int) := by
  have lifted := congrArg Int.ofNat start
  change (multiplier : Int) * (first : Int) =
    (modulus : Int) * (run : Int) + (residue : Int) at lifted
  rw [Int.neg_mul]
  have rewrite : -((modulus : Int) * (run : Int)) =
      (residue : Int) - (multiplier : Int) * (first : Int) := by omega
  rw [rewrite, Int.sub_emod]
  simp [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ residue) (by omega : (residue : Int) < multiplier)]

end AdaptiveTape

#print axioms AdaptiveTape.keepCell
#print axioms AdaptiveTape.firstOfRun
#print axioms AdaptiveTape.withinRun
#print axioms AdaptiveTape.runTag
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

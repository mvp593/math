/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.ZeroSet

namespace Quartic

/-- A rational has the value of an integer in `ℚ`. -/
def RationalIsInteger (q : ℚ) : Prop := ∃ z : ℤ, (z : ℚ) = q

theorem rationalIsInteger_iff_den_eq_one (q : ℚ) :
    RationalIsInteger q ↔ q.den = 1 := by
  constructor
  · rintro ⟨z, hz⟩
    rw [← hz]
    simp
  · intro h
    exact ⟨q.num, Rat.intCast_num_of_den_eq_one h⟩

/-- Re-express the exact target using the reduced denominator: for rational
inputs, integrality is equivalent to denominator one. This is only a
reformulation; the witness existence direction remains the arithmetic goal. -/
theorem P_defines_integers_iff_den_eq_one :
    (∀ q : ℚ, RationalIsInteger q ↔
      ∃ y : Fin 257 → ℚ, y input = q ∧
        P.eval₂ (Int.castRingHom ℚ) y = 0) ↔
    (∀ q : ℚ, q.den = 1 ↔
      ∃ y : Fin 257 → ℚ, y input = q ∧
        P.eval₂ (Int.castRingHom ℚ) y = 0) := by
  constructor
  · intro h q
    rw [← rationalIsInteger_iff_den_eq_one q]
    exact h q
  · intro h q
    rw [rationalIsInteger_iff_den_eq_one q]
    exact h q

/-- Completeness of the 258-coordinate source system: every integer input
has a source-system witness. -/
def SourceRowsComplete : Prop :=
  ∀ q : ℚ, RationalIsInteger q → ∃ x : Fin 258 → ℚ, x 0 = q ∧ OldRows parameter x

/-- Soundness of the source system: a source-system witness forces the input
rational to be integral. -/
def SourceRowsSound : Prop :=
  ∀ q : ℚ, (∃ x : Fin 258 → ℚ, x 0 = q ∧ OldRows parameter x) → RationalIsInteger q

/-- The old system's exact defining criterion, split into its two directions. -/
def SourceRowsDefineIntegers : Prop := SourceRowsComplete ∧ SourceRowsSound

/-- Completeness transports source witnesses to witnesses for the quartic. -/
theorem P_witness_of_integer_of_sourceRowsComplete
    (hcomplete : SourceRowsComplete) (q : ℚ) (hq : RationalIsInteger q) :
    ∃ y : Fin 257 → ℚ, y input = q ∧
      P.eval₂ (Int.castRingHom ℚ) y = 0 := by
  exact (P_witness_iff_oldRows q).2 (hcomplete q hq)

/-- Soundness transports quartic witnesses back to the source system and
then forces the input to be integral. -/
theorem integer_of_P_witness_of_sourceRowsSound
    (hsound : SourceRowsSound) (q : ℚ)
    (hy : ∃ y : Fin 257 → ℚ, y input = q ∧
      P.eval₂ (Int.castRingHom ℚ) y = 0) :
    RationalIsInteger q := by
  exact hsound q ((P_witness_iff_oldRows q).1 hy)

/-- Conditional defining statement. The two unresolved arithmetic claims are
kept separate: source completeness on integer inputs and source soundness. -/
theorem P_defines_integers_of_sourceRows
    (hcomplete : SourceRowsComplete) (hsound : SourceRowsSound) :
    ∀ q : ℚ, RationalIsInteger q ↔
      ∃ y : Fin 257 → ℚ, y input = q ∧
        P.eval₂ (Int.castRingHom ℚ) y = 0 := by
  intro q
  constructor
  · exact P_witness_of_integer_of_sourceRowsComplete hcomplete q
  · exact integer_of_P_witness_of_sourceRowsSound hsound q

/-- The polynomial's exact defining property is equivalent to precisely the
 two unresolved directions for the original 258-coordinate source system.
Thus the witness-set translation introduces no additional arithmetic gap. -/
theorem P_defines_integers_iff_sourceRows :
    (∀ q : ℚ, RationalIsInteger q ↔
      ∃ y : Fin 257 → ℚ, y input = q ∧
        P.eval₂ (Int.castRingHom ℚ) y = 0) ↔ SourceRowsDefineIntegers := by
  constructor
  · intro h
    constructor
    · intro q hq
      exact (P_witness_iff_oldRows q).mp ((h q).mp hq)
    · intro q hw
      exact (h q).mpr ((P_witness_iff_oldRows q).2 hw)
  · rintro ⟨hcomplete, hsound⟩
    exact P_defines_integers_of_sourceRows hcomplete hsound

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Modified 2026 by André Röhrig for the 218-position construction.
Further modified 2026 by Max Petersen: row-three top shift set to zero;
see NOTICE. -/
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.CompositeDeterminant
import Submission.EncodingIdentity

namespace Heilbronn.Encoding

/-- The zeroth power-basis coordinate, denoted `φ(ξ)` in Giraudin's
control-column formula. -/
noncomputable def galoisField3Phi (p : ℕ) [Fact p.Prime] (x : GaloisField p 3) : ZMod p :=
  (galoisField3Basis p).repr x 0

/-- The 218-position residue column at degree zero. The third row is the
single trace term at trace index `4` contributed by the two height-zero
low options and the height-zero top option (with its sign `-1`); the
first two entries still recover the label coordinate. Only the first two
rows are used to force the label coordinates to agree. -/
noncomputable def galoisField3ZeroPositionEntry (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (i : Fin 3) : ZMod p :=
  if i = 0 then Algebra.norm (ZMod p) x ^ 2 else
  if i = 1 then galoisField3Phi p x * Algebra.norm (ZMod p) x ^ 2 else
    -Algebra.trace (ZMod p) (GaloisField p 3)
      ((galoisField3PowerBasis p).gen ^ 4 *
        x ^ (2 + 2 * Nat.card (ZMod p)))

/-- The first entry is the actual coordinate of the top-label digit power. -/
theorem galoisField3_zero_entry_is_source_coordinate (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) :
    galoisField3ZeroPositionEntry p x 0 =
      (galoisField3Basis p).repr
        (x ^ (2 + 2 * Nat.card (ZMod p) + 2 * Nat.card (ZMod p) ^ 2)) 0 := by
  simpa [galoisField3ZeroPositionEntry, Nat.card_zmod] using
    (galoisField3_top_digit_coordinate_zero p x).symm

/-- Assemble the three source zero-position entries into a matrix. -/
noncomputable def galoisField3ZeroPositionMatrix (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) : Matrix (Fin 3) (Fin 3) (ZMod p) :=
  fun i j => galoisField3ZeroPositionEntry p (x j) i

/-- Nonzero labels have nonzero squared field norm. -/
theorem galoisField3_nonzero_norm_sq (p : ℕ) [Fact p.Prime]
    {x : GaloisField p 3} (hx : x ≠ 0) :
    Algebra.norm (ZMod p) x ^ 2 ≠ 0 :=
  pow_ne_zero 2 (Algebra.norm_ne_zero_iff.mpr hx)

/-- A rank-one zero-position matrix with nonzero first-row entries forces
all its label coordinates to agree. -/
theorem galoisField3_zero_position_rank_one_phi_eq (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3)
    (hq : ∀ j, Algebra.norm (ZMod p) (x j) ^ 2 ≠ 0)
    (hminor : ∀ a b : Fin 3,
      galoisField3ZeroPositionMatrix p x 0 a *
        galoisField3ZeroPositionMatrix p x 1 b =
      galoisField3ZeroPositionMatrix p x 0 b *
        galoisField3ZeroPositionMatrix p x 1 a) :
    ∀ a b : Fin 3, galoisField3Phi p (x a) = galoisField3Phi p (x b) := by
  intro a b
  have h := hminor a b
  simp only [galoisField3ZeroPositionMatrix, galoisField3ZeroPositionEntry] at h
  have hcancel :
      Algebra.norm (ZMod p) (x a) ^ 2 *
        Algebra.norm (ZMod p) (x b) ^ 2 * galoisField3Phi p (x b) =
      Algebra.norm (ZMod p) (x a) ^ 2 *
        Algebra.norm (ZMod p) (x b) ^ 2 * galoisField3Phi p (x a) := by
    calc
      _ = Algebra.norm (ZMod p) (x a) ^ 2 *
          (galoisField3Phi p (x b) * Algebra.norm (ZMod p) (x b) ^ 2) := by ring
      _ = Algebra.norm (ZMod p) (x b) ^ 2 *
          (galoisField3Phi p (x a) * Algebra.norm (ZMod p) (x a) ^ 2) := h
      _ = _ := by ring
  exact (mul_left_cancel₀ (mul_ne_zero (hq a) (hq b)) hcancel).symm

theorem galoisField3_zero_position_rank_one_phi_eq_of_nonzero
    (p : ℕ) [Fact p.Prime] (x : Fin 3 → GaloisField p 3)
    (hx : ∀ j, x j ≠ 0)
    (hminor : ∀ a b : Fin 3,
      galoisField3ZeroPositionMatrix p x 0 a *
        galoisField3ZeroPositionMatrix p x 1 b =
      galoisField3ZeroPositionMatrix p x 0 b *
        galoisField3ZeroPositionMatrix p x 1 a) :
    ∀ a b : Fin 3, galoisField3Phi p (x a) = galoisField3Phi p (x b) := by
  apply galoisField3_zero_position_rank_one_phi_eq p x _ hminor
  intro j
  exact galoisField3_nonzero_norm_sq p (hx j)

end Heilbronn.Encoding

#print axioms Heilbronn.Encoding.galoisField3_zero_entry_is_source_coordinate
#print axioms Heilbronn.Encoding.galoisField3_zero_position_rank_one_phi_eq
#print axioms Heilbronn.Encoding.galoisField3_nonzero_norm_sq
#print axioms Heilbronn.Encoding.galoisField3_zero_position_rank_one_phi_eq_of_nonzero
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

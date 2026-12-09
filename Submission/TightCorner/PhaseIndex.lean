/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Init.Data.Int.DivMod.Lemmas
import Init.Data.Int.LemmasAux

/-! Integer arithmetic of uniform phase rounding, independent of mathlib and the matroid.
The Euclidean remainder handles negative logarithmic levels as well as positive ones. -/

namespace TightCorner

def phaseRem {L : Nat} (hL : 0 < L) (k : Int) (q : Fin L) : Fin L :=
  ⟨((k - (q.val : Int)) % (L : Int)).toNat, by
    exact (Int.toNat_lt' hL).2 (Int.emod_lt_of_pos _ (Int.ofNat_lt.2 hL))⟩

theorem phaseRem_cast {L : Nat} (hL : 0 < L) (k : Int) (q : Fin L) :
    ((phaseRem hL k q).val : Int) = (k - (q.val : Int)) % (L : Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (fun h => Nat.ne_of_gt hL (Int.ofNat_eq_zero.1 h)))

theorem phaseRem_involutive {L : Nat} (hL : 0 < L) (k : Int) (q : Fin L) :
    phaseRem hL k (phaseRem hL k q) = q := by
  apply Fin.ext
  apply Int.ofNat_inj.1
  rw [phaseRem_cast, phaseRem_cast, Int.sub_emod_emod]
  have hsub : k - (k - (q.val : Int)) = (q.val : Int) :=
    Int.sub_eq_iff_eq_add.2 (Int.sub_eq_iff_eq_add'.1 (rfl : k - (q.val : Int) = _))
  rw [hsub]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 q.isLt)

/-- The largest exponent of residue `q` at or below the finest-grid floor `k`. -/
theorem phaseRem_decompose {L : Nat} (hL : 0 < L) (k : Int) (q : Fin L) :
    k - ((phaseRem hL k q).val : Int) =
      (q.val : Int) + (L : Int) * ((k - (q.val : Int)) / (L : Int)) := by
  rw [phaseRem_cast, Int.sub_eq_iff_eq_add, Int.add_assoc, Int.mul_ediv_add_emod,
    Int.add_comm (q.val : Int), Int.sub_add_cancel]

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

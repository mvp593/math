/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeClockWrap

/-!
# One joint clock×basis tile (chapter 03, N1 local tile)

Over an arbitrary field `K`, clock radix `b` (`Fin b`), basis radix `d`
(`Fin d`), prefix count `P`, suffix count `S`.  The joint digit has radix
`b * d`, encoded by `finProdFinEquiv`: the joint index of clock `i` and
basis coordinate `j` is `jointIdx i j = finProdFinEquiv (i, j)`, with value
`i.val * d + j.val`.

Given a prescribed family of basis matrices `A i : Fin d → Fin d → K`
(the matrix selected by the *old* clock value `i`), the joint tile matrix on
`Fin (b * d)` is

  `tileMatrix A (jointIdx i j) (jointIdx i' j') = if i' = clockAdvance i then A i j' j else 0`,

i.e. the basis action `A i` (selected by the old clock `i`) is applied while
the clock simultaneously advances `i ↦ i + 1 mod b` (wrap `b-1 ↦ 0` exact).
`tilePairs A = matrixPairs (tileMatrix A)` enumerates all `(b*d)²` joint
input/output pairs explicitly over `List.finRange (b * d)`.

Writing the input entry at clock `i`, basis `j` as `x(i, j) = src p (jointIdx i j) r`
(same prefix `p`, same suffix `r`, src read immutably), the main theorem says:
from a zero destination, `runPairs` on `tilePairs A` at the advanced
destination `(clockAdvance i, j')` equals exactly
`∑ j, A i j' j * x(i, j)`.  This is one clock-controlled phase as a single
joint digit action, of length `(b*d) * (b*d) ≤ (b*d)^2`.  The old clock value
is captured by the pair itself (input digit `(i, j)`), so advancing the clock
in the same tile does not lose it (cf. chapter 03 N1: keep the relevant pair
as one local tile rather than phase-after-advance).
-/

namespace AdaptiveNativeTilePhase

open AdaptiveNativeDigitOrdinal
open AdaptiveNativeClockWrap

variable {K : Type*} [Field K] {P b d S : ℕ} [NeZero b]

/-- Joint clock×basis index in `Fin (b * d)`: clock `i`, basis `j`. -/
abbrev jointIdx (i : Fin b) (j : Fin d) : Fin (b * d) :=
  finProdFinEquiv (i, j)

/-- The joint ordinal: `(jointIdx i j).val = i.val * d + j.val`. -/
theorem jointIdx_val (i : Fin b) (j : Fin d) :
    (jointIdx i j).val = i.val * d + j.val := by
  simp [jointIdx, finProdFinEquiv]
  ring

/-- Joint indices are equal iff clock and basis coordinates agree. -/
theorem jointIdx_eq_jointIdx {i i' : Fin b} {j j' : Fin d} :
    jointIdx i j = jointIdx i' j' ↔ i = i' ∧ j = j' := by
  constructor
  · intro h
    have h2 := finProdFinEquiv.injective h
    exact Prod.ext_iff.mp h2
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The joint tile matrix: input `(i, j)`, output `(i', j')` has coefficient
`A i j' j` when `i' = clockAdvance i` (clock advances, with wrap), else `0`.
Here `A i` is the basis matrix prescribed for old clock value `i`, acting on
the basis coordinate: output basis `j'` receives `∑ j, A i j' j * x(i, j)`. -/
def tileMatrix (A : Fin b → Fin d → Fin d → K) :
    Fin (b * d) → Fin (b * d) → K :=
  fun q h =>
    if (finProdFinEquiv.symm h).1 = clockAdvance (finProdFinEquiv.symm q).1 then
      A (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm h).2 (finProdFinEquiv.symm q).2
    else 0

/-- `tileMatrix` on explicit joint indices (the clock-controlled form). -/
theorem tileMatrix_jointIdx (A : Fin b → Fin d → Fin d → K)
    (i i' : Fin b) (j j' : Fin d) :
    tileMatrix A (jointIdx i j) (jointIdx i' j')
      = if i' = clockAdvance i then A i j' j else 0 := by
  simp [tileMatrix, jointIdx]

/-- The one joint digit action realizing the tile: the full `(b*d)²`
enumeration `matrixPairs (tileMatrix A)` over `List.finRange (b * d)`. -/
def tilePairs (A : Fin b → Fin d → Fin d → K) : List (Pair (b * d) K) :=
  matrixPairs (tileMatrix A)

/-- Length of the joint tile list: exactly `(b*d) * (b*d)`, hence `≤ (b*d)^2`. -/
theorem tilePairs_length_le (A : Fin b → Fin d → Fin d → K) :
    (tilePairs A).length ≤ (b * d) ^ 2 := by
  rw [tilePairs, matrixPairs_length, pow_two]

/-- **Joint tile, general destination.**  From a zero destination, the entry
at joint destination `(i', j')` is the action of the matrix `A (clockPred i')`
(selected by the old clock `clockPred i'`) on the input basis entries
`x(clockPred i', j) = src p (jointIdx (clockPred i') j) r`, summed over `j`. -/
theorem runPairs_tilePairs_zero (A : Fin b → Fin d → Fin d → K)
    (src : TBank P (b * d) S K) (p : Fin P) (i' : Fin b) (j' : Fin d) (r : Fin S) :
    runPairs src (fun _ _ _ => 0) (tilePairs A) p (jointIdx i' j') r
      = ∑ j : Fin d, A (clockPred i') j' j * src p (jointIdx (clockPred i') j) r := by
  have hsum :
      (∑ q : Fin (b * d), tileMatrix A q (jointIdx i' j') * src p q r)
        = ∑ z : Fin b × Fin d,
            tileMatrix A (finProdFinEquiv z) (jointIdx i' j') * src p (finProdFinEquiv z) r :=
    (Equiv.sum_comp finProdFinEquiv
      (fun q => tileMatrix A q (jointIdx i' j') * src p q r)).symm
  rw [tilePairs, runPairs_matrixPairs_zero, hsum, Fintype.sum_prod_type]
  have hsingle :
      (∑ i : Fin b, ∑ j : Fin d,
          tileMatrix A (finProdFinEquiv (i, j)) (jointIdx i' j') * src p (finProdFinEquiv (i, j)) r)
        = ∑ j : Fin d,
            tileMatrix A (finProdFinEquiv (clockPred i', j)) (jointIdx i' j')
              * src p (finProdFinEquiv (clockPred i', j)) r := by
    apply Finset.sum_eq_single_of_mem (clockPred i') (Finset.mem_univ _)
    intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    have hne : i' ≠ clockAdvance i := by
      intro hh
      exact hi (eq_clockPred_of_clockAdvance_eq hh.symm)
    simp only [jointIdx] at hne ⊢
    rw [tileMatrix_jointIdx, if_neg hne, zero_mul]
  rw [hsingle]
  apply Finset.sum_congr rfl
  intro j _
  simp only [jointIdx]
  rw [tileMatrix_jointIdx, clockAdvance_clockPred i', if_pos rfl]

/-- The old clock is recovered from its successor: `clockPred (clockAdvance i) = i`. -/
theorem clockPred_clockAdvance (i : Fin b) :
    clockPred (clockAdvance i) = i :=
  (eq_clockPred_of_clockAdvance_eq (i := i) (h := clockAdvance i) rfl).symm

/-- **Clock-controlled phase at the advanced destination (main theorem).**
From a zero destination, one joint digit action `tilePairs A` of radix `b*d`
sends input `x(i, j) = src p (jointIdx i j) r` to the destination at clock
`i + 1 mod b` (wrap included: `b-1 ↦ 0`), basis `j'`, with value exactly
`∑ j, A i j' j * x(i, j)`: the matrix `A i` prescribed for the *old* clock
`i` acting on the basis, while the clock advances in the same tile. -/
theorem runPairs_tilePairs_advanced (A : Fin b → Fin d → Fin d → K)
    (src : TBank P (b * d) S K) (p : Fin P) (i : Fin b) (j' : Fin d) (r : Fin S) :
    runPairs src (fun _ _ _ => 0) (tilePairs A) p (jointIdx (clockAdvance i) j') r
      = ∑ j : Fin d, A i j' j * src p (jointIdx i j) r := by
  rw [runPairs_tilePairs_zero, clockPred_clockAdvance]

/-- Flat form: at the flat ordinal `idx p (jointIdx (clockAdvance i) j') r`
the result entry equals `∑ j, A i j' j * x(i, j)` as above. -/
theorem runPairs_tilePairs_advanced_flat (A : Fin b → Fin d → Fin d → K)
    (src : TBank P (b * d) S K) (p : Fin P) (i : Fin b) (j' : Fin d) (r : Fin S) :
    toFlat (runPairs src (fun _ _ _ => 0) (tilePairs A))
        (idx p (jointIdx (clockAdvance i) j') r)
      = ∑ j : Fin d, A i j' j * src p (jointIdx i j) r := by
  rw [toFlat_idx, runPairs_tilePairs_advanced]

/-- Wrap form: at output clock `0`, the value uses the prescribed matrix for
the last old clock `b - 1` acting on inputs at clock `b - 1` (the wrap
`b-1 ↦ 0` is exact). -/
theorem runPairs_tilePairs_wrap (A : Fin b → Fin d → Fin d → K)
    (src : TBank P (b * d) S K) (p : Fin P) (j' : Fin d) (r : Fin S) :
    runPairs src (fun _ _ _ => 0) (tilePairs A) p (jointIdx 0 j') r
      = ∑ j : Fin d,
          A ⟨b - 1, by have hb := NeZero.pos b; omega⟩ j' j
            * src p (jointIdx ⟨b - 1, by have hb := NeZero.pos b; omega⟩ j) r := by
  rw [runPairs_tilePairs_zero, clockPred_zero]

end AdaptiveNativeTilePhase

#print axioms AdaptiveNativeTilePhase.jointIdx_val
#print axioms AdaptiveNativeTilePhase.tileMatrix_jointIdx
#print axioms AdaptiveNativeTilePhase.tilePairs_length_le
#print axioms AdaptiveNativeTilePhase.runPairs_tilePairs_zero
#print axioms AdaptiveNativeTilePhase.runPairs_tilePairs_advanced
#print axioms AdaptiveNativeTilePhase.runPairs_tilePairs_advanced_flat
#print axioms AdaptiveNativeTilePhase.runPairs_tilePairs_wrap
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

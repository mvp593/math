/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFlatAction
import AdaptiveNativePairInduction
import AdaptiveNativeClockWrap
import AdaptiveNativeTilePhase

/-!
# Flat matrix of legal factors

The packed legal factors at shape `i`, enumerated over all input/output
digit pairs `(j, h) : Fin i.b × Fin i.b` with word entries bounded by `i.w`,
decode (`decodedFactors`) exactly to the full enumeration
`matrixPairs (fun j h => wordValZ M (A j h))` of the coefficient matrix
`M = value` prime, of length `i.b ^ 2`.  Specializing the word matrix to
the clock-controlled tile form (`AdaptiveNativeTilePhase.tileMatrix`, with
words for the prescribed basis matrices and the empty word off the clock
advance) gives `decodedFactors ... = tilePairs ...`, length `(c * d) ^ 2`,
and the advanced-destination `runPairs` value from `runPairs_tilePairs_advanced`.
-/

namespace AdaptiveTape.NativePairLoop

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveTape.NativeFieldZmod
open AdaptiveNativeDigitOrdinal AdaptiveNativeClockWrap

noncomputable section

variable {M : ℕ} [Fact M.Prime]

/-- The packed legal factors of a word matrix `A` at shape `i`: for every
input/output digit pair `(j, h)`, the factor `(A j h, tally j.val,
tally h.val)`, legal since `(A j h).length ≤ i.w` (`hA`) and
`j.val, h.val < i.b` (`tally_length`).  Order: input outer, output inner,
over the explicit `List.finRange i.b` product. -/
def legalFactors {i : Shape} (A : Fin i.b → Fin i.b → Word)
    (hA : ∀ j h, (A j h).length ≤ i.w) : List {f : Factor // legal i f} :=
  ((List.finRange i.b) ×ˢ (List.finRange i.b)).map fun q =>
    ⟨(A q.1 q.2, tally q.1.val, tally q.2.val),
      ⟨hA q.1 q.2, by simpa [tally_length] using q.1.isLt,
        by simpa [tally_length] using q.2.isLt⟩⟩

theorem legalFactors_length {i : Shape} (A : Fin i.b → Fin i.b → Word)
    (hA : ∀ j h, (A j h).length ≤ i.w) :
    (legalFactors A hA).length = i.b * i.b := by
  simp [legalFactors, List.length_product]

/-- **Decoded legal factors are the full matrix enumeration.**  The legal
factor list of `A` (word entries of length `≤ i.w`) decodes in list order to
exactly `matrixPairs (fun j h => wordValZ M (A j h))`: input digit `j` outer,
output digit `h` inner, coefficient `wordValZ M (A j h)` in `ZMod M`. -/
theorem decodedFactors_legalFactors {i : Shape} (A : Fin i.b → Fin i.b → Word)
    (hA : ∀ j h, (A j h).length ≤ i.w) :
    decodedFactors (M := M) (legalFactors A hA)
      = AdaptiveNativeClockWrap.matrixPairs (fun j h => wordValZ M (A j h)) := by
  simp only [legalFactors, decodedFactors, AdaptiveNativeClockWrap.matrixPairs,
    List.map_map]
  congr 1
  funext ⟨j, h⟩
  simp [Function.comp_apply, decodeFactor, tally_length]

/-- The decoded legal-factor list has length `i.b ^ 2`. -/
theorem decodedFactors_legalFactors_length {i : Shape}
    (A : Fin i.b → Fin i.b → Word) (hA : ∀ j h, (A j h).length ≤ i.w) :
    (decodedFactors (M := M) (legalFactors A hA)).length = i.b ^ 2 := by
  rw [decodedFactors_length, legalFactors_length, pow_two]

/-! ## Specialization to the clock-controlled tile matrix -/

variable {c d P S k w : ℕ} [NeZero c]

/-- The shape of joint radix `c * d` (clock `c` × basis `d`). -/
abbrev tileShape (P c d S k w : ℕ) (hb : 0 < c * d) (hpos : 0 < S) : Shape :=
  ⟨P, c * d, S, k, w, hb, hpos⟩

/-- The word matrix of the tile: on the clock advance
`i' = clockAdvance i` it is the prescribed basis word `AW i j' j`; off the
clock advance it is the empty word (value `0`). -/
def tileWordMatrix (AW : Fin c → Fin d → Fin d → Word) :
    Fin (c * d) → Fin (c * d) → Word :=
  fun q h =>
    if (finProdFinEquiv.symm h).1
        = clockAdvance (finProdFinEquiv.symm q).1 then
      AW (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm h).2
        (finProdFinEquiv.symm q).2
    else []

theorem tileWordMatrix_length_le (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ w) :
    ∀ q h, (tileWordMatrix AW q h).length ≤ w := by
  intro q h
  unfold tileWordMatrix
  split_ifs
  · exact hAW _ _ _
  · simp

/-- `wordValZ` of the tile word matrix is `tileMatrix` of the coefficient
matrices `fun i j' j => wordValZ M (AW i j' j)` (empty word reads as `0`). -/
theorem wordValZ_tileWordMatrix (AW : Fin c → Fin d → Fin d → Word)
    (q h : Fin (c * d)) :
    wordValZ M (tileWordMatrix AW q h)
      = AdaptiveNativeTilePhase.tileMatrix
          (fun i j' j => wordValZ M (AW i j' j)) q h := by
  unfold tileWordMatrix AdaptiveNativeTilePhase.tileMatrix
  by_cases hc : (finProdFinEquiv.symm h).1
      = clockAdvance (finProdFinEquiv.symm q).1
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc]
    simp [wordValZ]

/-- **Tile specialization.**  The decoded legal factors of the tile word
matrix (prescribed basis words `AW`, bounded by `w`) are exactly
`tilePairs (fun i j' j => wordValZ M (AW i j' j))`, the full `(c * d)²`
clock-controlled enumeration. -/
theorem decodedFactors_tileWordMatrix (P : ℕ) (hb : 0 < c * d) (hpos : 0 < S)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ w) :
    decodedFactors (M := M)
        (legalFactors (i := tileShape P c d S k w hb hpos) (tileWordMatrix AW)
          (tileWordMatrix_length_le AW hAW))
      = AdaptiveNativeTilePhase.tilePairs (fun i j' j => wordValZ M (AW i j' j)) := by
  rw [decodedFactors_legalFactors]
  unfold AdaptiveNativeTilePhase.tilePairs
  congr 1
  funext q h
  exact wordValZ_tileWordMatrix AW q h

/-- Length of the tile specialization: `(c * d) ^ 2`. -/
theorem decodedFactors_tileWordMatrix_length (P : ℕ) (hb : 0 < c * d) (hpos : 0 < S)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ w) :
    (decodedFactors (M := M)
        (legalFactors (i := tileShape P c d S k w hb hpos) (tileWordMatrix AW)
          (tileWordMatrix_length_le AW hAW))).length = (c * d) ^ 2 := by
  rw [decodedFactors_tileWordMatrix (M := M) P hb hpos AW hAW]
  unfold AdaptiveNativeTilePhase.tilePairs
  rw [AdaptiveNativeClockWrap.matrixPairs_length, pow_two]

/-- **Tile semantics of decoded factors.**  From a zero destination,
`runPairs` on the decoded tile factors at the advanced joint destination
`(clockAdvance i, j')` is `∑ j, wordValZ M (AW i j' j) * src p (jointIdx i j) r`:
the prescribed basis words act while the clock advances in the same tile. -/
theorem runPairs_decodedFactors_tileWordMatrix (P : ℕ) (hb : 0 < c * d) (hpos : 0 < S)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ w)
    (src : TBank P (c * d) S (ZMod M)) (p : Fin P) (i : Fin c) (j' : Fin d)
    (r : Fin S) :
    runPairs src (fun _ _ _ => 0)
        (decodedFactors (M := M)
          (legalFactors (i := tileShape P c d S k w hb hpos) (tileWordMatrix AW)
            (tileWordMatrix_length_le AW hAW)))
        p (AdaptiveNativeTilePhase.jointIdx (clockAdvance i) j') r
      = ∑ j : Fin d, wordValZ M (AW i j' j)
          * src p (AdaptiveNativeTilePhase.jointIdx i j) r := by
  rw [decodedFactors_tileWordMatrix (M := M) P hb hpos AW hAW]
  exact AdaptiveNativeTilePhase.runPairs_tilePairs_advanced
    (fun i j' j => wordValZ M (AW i j' j)) src p i j' r

#print axioms decodedFactors_legalFactors
#print axioms decodedFactors_legalFactors_length
#print axioms decodedFactors_tileWordMatrix
#print axioms decodedFactors_tileWordMatrix_length
#print axioms runPairs_decodedFactors_tileWordMatrix

end

end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

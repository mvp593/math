/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI
import AdaptiveNativeRowTensor

/-!
# Dense phase-row readback through an abstract word lookup

Chapter 03 §2 defines the phase-only (`V`) operator: at the *unchanged*
first clock it applies the basis matrix prescribed for that clock, and
off the diagonal clock it is zero (see `AdaptiveNativePhaseOnly`:
`phaseOnlyWordMatrix AW q h` is `AW i j' j` when the output clock of `h`
equals the input clock of `q`, else `[]`, with
`q = finProdFinEquiv (i, j)`, `h = finProdFinEquiv (i', j')`).

Chapter 03 §1/N1 and chapter 04 fix the dense phase block used here: for
a prime `p` and positive radix `b`, the clock `i : Fin b` prescribes the
phase matrix `phaseMatrix (strippedRadix_pos hp hb) i.val`
(`Fin (phaseRadixAt p b) → Fin (phaseRadixAt p b) → ZMod p`), exactly the
family `A` in `AdaptiveNativeAstraMintAtlas.phaseRow`.  Its word encoding
is `phaseWords A`, and the same words are stored densely in the tensor
`tensor p b hb` (nested `List.ofFn` over `Fin b`, then the output and
input phase indices).

This file proves, for an *abstract* lookup function `lookup` satisfying
only the exact nested-`List.ofFn` readback hypothesis on `tensor p b hb`
(no lookup is defined here), that the phase-only word matrix entry is
recovered by that lookup on the diagonal clock, and is `[]` off it.  The
index orientation is `(input clock, output index, input index)` =
`((finProdFinEquiv.symm q).1, (finProdFinEquiv.symm h).2,
(finProdFinEquiv.symm q).2)`, mirroring `phaseOnlyWordMatrix`.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativeLarge AdaptiveTape.NativeSite
open AdaptiveTape.NativePairLoop.Path

noncomputable section
set_option maxHeartbeats 800000

/-- **Phase-only word-matrix entry = lookup in the dense tensor.**
For prime `p`, positive `b`, and joint indices
`q h : Fin (b * phaseRadixAt p b)`, the `phaseOnlyWordMatrix` entry of
the word-encoded Atlas phase family `phaseWords A` (with
`A i = phaseMatrix (strippedRadix_pos hp hb) i.val`) equals, on the
diagonal clock `(finProdFinEquiv.symm h).1 = (finProdFinEquiv.symm q).1`,
the abstract `lookup` applied to `tensor p b hb` at the tally indices
`(input clock, output index, input index)`, and `[]` off the diagonal. -/
theorem phaseOnlyWordMatrix_phaseWords_tensor_lookup
    {p b : ℕ} [Fact p.Prime] [NeZero p] [NeZero b]
    (hp : p.Prime) (hb : 0 < b)
    (lookup : List (List (List OAI.Computability.IntegerMultiplication.Bits.Word)) × Tally × Tally × Tally → OAI.Computability.IntegerMultiplication.Bits.Word)
    (hlookup : ∀ (i : Fin b) (j' j : Fin (phaseRadixAt p b)),
      lookup (tensor p b hb, tally i.val, tally j'.val, tally j.val)
        = zmodWord (phaseMatrix (p := p) (strippedRadix_pos hp hb) i.val j' j))
    (q h : Fin (b * phaseRadixAt p b)) :
    phaseOnlyWordMatrix
        (phaseWords (fun i : Fin b =>
          phaseMatrix (p := p) (strippedRadix_pos hp hb) i.val)) q h
      = bif decide ((finProdFinEquiv.symm h).1 = (finProdFinEquiv.symm q).1)
          then lookup (tensor p b hb,
                tally (finProdFinEquiv.symm q).1.val,
                tally (finProdFinEquiv.symm h).2.val,
                tally (finProdFinEquiv.symm q).2.val)
          else [] := by
  show phaseOnlyWordMatrix
        (phaseWords (fun i : Fin b =>
          phaseMatrix (p := p) (strippedRadix_pos hp hb) i.val)) q h
      = bif decide ((finProdFinEquiv.symm h).1 = (finProdFinEquiv.symm q).1)
          then lookup (tensor p b hb,
                tally (finProdFinEquiv.symm q).1.val,
                tally (finProdFinEquiv.symm h).2.val,
                tally (finProdFinEquiv.symm q).2.val)
          else []
  unfold phaseOnlyWordMatrix phaseWords
  split_ifs with hc
  · have hbif : (bif decide ((finProdFinEquiv.symm h).1 = (finProdFinEquiv.symm q).1)
          then lookup (tensor p b hb,
                tally (finProdFinEquiv.symm q).1.val,
                tally (finProdFinEquiv.symm h).2.val,
                tally (finProdFinEquiv.symm q).2.val)
          else ([] : OAI.Computability.IntegerMultiplication.Bits.Word))
        = lookup (tensor p b hb,
            tally (finProdFinEquiv.symm q).1.val,
            tally (finProdFinEquiv.symm h).2.val,
            tally (finProdFinEquiv.symm q).2.val) := by
      cases hd : decide ((finProdFinEquiv.symm h).1 = (finProdFinEquiv.symm q).1) with
      | false => exact ((of_decide_eq_false hd) hc).elim
      | true => rfl
    rw [hbif]
    exact (hlookup (finProdFinEquiv.symm q).1
      (finProdFinEquiv.symm h).2 (finProdFinEquiv.symm q).2).symm
  · have hbif : (bif decide ((finProdFinEquiv.symm h).1 = (finProdFinEquiv.symm q).1)
          then lookup (tensor p b hb,
                tally (finProdFinEquiv.symm q).1.val,
                tally (finProdFinEquiv.symm h).2.val,
                tally (finProdFinEquiv.symm q).2.val)
          else ([] : OAI.Computability.IntegerMultiplication.Bits.Word))
        = ([] : OAI.Computability.IntegerMultiplication.Bits.Word) := by
      cases hd : decide ((finProdFinEquiv.symm h).1 = (finProdFinEquiv.symm q).1) with
      | true => exact (hc (of_decide_eq_true hd)).elim
      | false => rfl
    rw [hbif]

#print axioms phaseOnlyWordMatrix_phaseWords_tensor_lookup

end
end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

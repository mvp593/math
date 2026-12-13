/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotPosition
import AdaptiveNativeStrokeEntryWire

/-! # Reading a label back from its `labelIndex` rank, digit by digit

Specialises `AdaptiveTape.AstraPivot.labelIndex` (chapters 03 §5, 04 §1).
`labelIndex p k` is the explicit two-level big-endian radix packing

* inner: `wordIndex p k = (packEquiv (2^k) (2p-1)).trans
  (finCongr (card_word p (2^k)).symm)`, packing a word
  `Fin (2p-1) → Fin (2^k)` digitwise;
* outer: `labelIndex p k` packs the `2p-1` word indices by
  `packEquiv (Fintype.card (Word p (2^k))) (2p-1)` and casts the
  resulting power to `Fintype.card (Lbl p k)` by `finCongr`.

Hence the inverse read at a rank `i`, an outer coordinate
`a : Fin (2p-1)` and an inner digit `j : Fin (2p-1)` is the nested
application of the two `(Digits.packEquiv _ _).symm` decoders, with the
two `finCongr` casts, proved below as `labelIndex_symm_apply_digit`.
Specialising the tally encoding `EntryWire.encLabel` to the labels read
back at every rank gives `List.ofFn` of the encoded labels equal to the
nested `List.ofFn` of tallies of those digits.  This is pure mathematics
about the packed equivalences; no `Poly` implementation is made here.
All of `p, k, i, a, j` vary universally; nothing is hardcoded.
-/

namespace AdaptiveTape.StrokeMinor.PackRead

open AdaptiveTape.AstraPivot
open AdaptiveTape.AstraPivot.Digits
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.IntegerMultiplication.Code

variable {p k : ℕ}

/-- The card cast used by `labelIndex`, from the packed power to the
cardinality of the label type. -/
theorem card_Lbl_pow (p k : ℕ) :
    (Fintype.card (Word p (2 ^ k))) ^ (2 * p - 1) = Fintype.card (Lbl p k) := by
  simp [Lbl, Label]

/-- Inner inverse read: the word at rank `n`, digit `j`, is the
`packEquiv`-inverse of the `finCongr`-cast rank. -/
theorem wordIndex_symm_apply (n : Fin (Fintype.card (Word p (2 ^ k))))
    (j : Fin (2 * p - 1)) :
    (wordIndex p k).symm n j =
      (Digits.packEquiv (2 ^ k) (2 * p - 1)).symm
        (finCongr (card_word p (2 ^ k)) n) j := by
  have hfun : (wordIndex p k).symm n =
      (Digits.packEquiv (2 ^ k) (2 * p - 1)).symm
        (finCongr (card_word p (2 ^ k)) n) := by
    apply (wordIndex p k).injective
    rw [Equiv.apply_symm_apply]
    unfold wordIndex
    simp
  exact congrFun hfun j

/-- The outer word-index digit of the label read back at rank `i`,
at outer coordinate `a`: the outer `packEquiv`-inverse of the
`finCongr`-cast rank, as a word rank. -/
theorem labelIndex_symm_wordRank
    (i : Fin (Fintype.card (Lbl p k))) (a : Fin (2 * p - 1)) :
    (wordIndex p k).symm
        (((Digits.packEquiv (Fintype.card (Word p (2 ^ k))) (2 * p - 1)).symm
          (finCongr (card_Lbl_pow p k).symm i)) a)
      = ((labelIndex p k).symm i) a := by
  have hlab : (fun a => (wordIndex p k).symm
        (((Digits.packEquiv (Fintype.card (Word p (2 ^ k))) (2 * p - 1)).symm
          (finCongr (card_Lbl_pow p k).symm i)) a)) =
      (labelIndex p k).symm i := by
    apply (labelIndex p k).injective
    rw [Equiv.apply_symm_apply]
    unfold labelIndex
    have hfun : (Equiv.piCongrRight fun _ : Fin (2 * p - 1) => wordIndex p k)
          (fun a => (wordIndex p k).symm
            (((Digits.packEquiv (Fintype.card (Word p (2 ^ k))) (2 * p - 1)).symm
              (finCongr (card_Lbl_pow p k).symm i)) a)) =
        ((Digits.packEquiv (Fintype.card (Word p (2 ^ k))) (2 * p - 1)).symm
          (finCongr (card_Lbl_pow p k).symm i)) := by
      funext b
      simp
    simp only [Equiv.trans_apply, hfun]
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp
  exact (congrFun hlab a).symm

/-- **Main identity**: the digit at outer coordinate `a`, inner
position `j`, of the label whose `labelIndex` is `i`, read off as
nested applications of the two `(Digits.packEquiv _ _).symm`
decoders with the `finCongr (card_word ..)` and
`finCongr (card_Lbl_pow ..).symm` casts. -/
theorem labelIndex_symm_apply_digit
    (i : Fin (Fintype.card (Lbl p k)))
    (a : Fin (2 * p - 1)) (j : Fin (2 * p - 1)) :
    ((labelIndex p k).symm i) a j =
      (Digits.packEquiv (2 ^ k) (2 * p - 1)).symm
        (finCongr (card_word p (2 ^ k))
          (((Digits.packEquiv (Fintype.card (Word p (2 ^ k))) (2 * p - 1)).symm
            (finCongr (card_Lbl_pow p k).symm i)) a)) j := by
  rw [← labelIndex_symm_wordRank i a, wordIndex_symm_apply]

/-- The encoded label read back at rank `i` is the nested `List.ofFn`
of tallies of the nested `packEquiv.symm` digits. -/
theorem encLabel_symm_eq (i : Fin (Fintype.card (Lbl p k))) :
    EntryWire.encLabel ((labelIndex p k).symm i) =
      List.ofFn (fun a => List.ofFn (fun j =>
        tally ((((Digits.packEquiv (2 ^ k) (2 * p - 1)).symm
          (finCongr (card_word p (2 ^ k))
            (((Digits.packEquiv (Fintype.card (Word p (2 ^ k))) (2 * p - 1)).symm
              (finCongr (card_Lbl_pow p k).symm i)) a)) j).val)))) := by
  simp only [EntryWire.encLabel, EntryWire.encWord, labelIndex_symm_apply_digit]

/-- **List.ofFn of all encoded labels in rank order**: reading back
every rank through the nested `packEquiv.symm` identities reproduces
exactly the `EntryWire.encLabel` encodings, in `labelIndex` order. -/
theorem ofFn_encLabel_symm (p k : ℕ) :
    List.ofFn (fun i : Fin (Fintype.card (Lbl p k)) =>
        EntryWire.encLabel ((labelIndex p k).symm i)) =
      List.ofFn (fun i : Fin (Fintype.card (Lbl p k)) =>
        List.ofFn (fun a => List.ofFn (fun j =>
          tally ((((Digits.packEquiv (2 ^ k) (2 * p - 1)).symm
            (finCongr (card_word p (2 ^ k))
              (((Digits.packEquiv (Fintype.card (Word p (2 ^ k))) (2 * p - 1)).symm
                (finCongr (card_Lbl_pow p k).symm i)) a)) j).val))))) := by
  congr 1


#print axioms labelIndex_symm_apply_digit
#print axioms encLabel_symm_eq
#print axioms ofFn_encLabel_symm

end AdaptiveTape.StrokeMinor.PackRead
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

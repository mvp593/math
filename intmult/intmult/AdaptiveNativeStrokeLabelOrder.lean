/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotPosition

/-! # Deterministic label order and explicit radix rank for `Lbl p k`

Specialises `AdaptiveTape.AstraPivot.labelIndex` (chapters 03 §5, 04 §1).
`labelIndex` is *not* treated as an arbitrary equivalence: its definition
in `AdaptiveNativeAstraPivotPosition` is, at both levels, the big-endian
`Fin.cat` packing `Digits.pack` :

* inner: a word `w : Fin (2p-1) → Fin (2^k)` is packed by
  `pack (2^k) (2p-1) w`, recursively `cat (w 0) (pack … tail)`;
* outer: a label `v : Fin (2p-1) → Word p (2^k)` is packed by
  `pack (card (Word p (2^k))) (2p-1) (fun i => wordIndex p k (v i))`.

Below we unfold that definition level by level (`packEquiv` is
`Equiv.ofBijective pack _`, so it acts as `pack`), turn the recursive
`Fin.cat` valuations into closed `∑` formulae over word positions, and
transfer the result to `labelIndex` itself.  The rank (position) of a
label in the deterministic order `List.ofFn (labelIndex p k).symm` is
then exactly `(labelIndex p k v).val`, with the getElem equation at
that rank.  All of `p k` vary freely; nothing is specialised.
-/

namespace AdaptiveTape.StrokeMinor.LabelOrder

open AdaptiveTape.AstraPivot
open OAI.Computability.NearSquareRoot.Interchange

variable {p k : ℕ}

/-- The deterministic label order: labels listed by increasing
`labelIndex` rank, realised as `List.ofFn` of the inverse equivalence. -/
noncomputable def labelOrder (p k : ℕ) : List (Lbl p k) :=
  List.ofFn (labelIndex p k).symm

/-- The inner radix packing of a word, exactly the `pack` used inside
`wordIndex`. -/
def wordPack {p k : ℕ} (w : Word p (2 ^ k)) : Fin ((2 ^ k) ^ (2 * p - 1)) :=
  Digits.pack (2 ^ k) (2 * p - 1) w

/-- The outer radix packing of a label, exactly the `pack` used inside
`labelIndex` after the pointwise `wordIndex`. -/
noncomputable def labelPack {p k : ℕ} (v : Lbl p k) :
    Fin ((Fintype.card (Word p (2 ^ k))) ^ (2 * p - 1)) :=
  Digits.pack _ _ (fun i => wordIndex p k (v i))

/-- `packEquiv` acts as `pack` (it is `Equiv.ofBijective pack _`). -/
theorem packEquiv_apply {L : ℕ} {m : ℕ} (v : Fin m → Fin L) :
    Digits.packEquiv L m v = Digits.pack L m v := by
  unfold Digits.packEquiv
  exact Equiv.ofBijective_apply _ _ v

/-- Big-endian closed form of the recursive `Fin.cat` packing:
the `i`-th digit is weighted by `L^(m-1-i)`.  This is proved by
induction unfolding `Digits.pack_val`, i.e. each `Fin.cat` step. -/
theorem pack_val_sum {L : ℕ} :
    ∀ {m : ℕ} (v : Fin m → Fin L),
      (Digits.pack L m v).val = ∑ i, (v i).val * L ^ (m - 1 - i.val) := by
  intro m
  induction m with
  | zero =>
    intro v
    simp [Digits.pack]
  | succ m ih =>
    intro v
    rw [Digits.pack_val, ih (v ∘ Fin.succ), Fin.sum_univ_succ]
    simp only [Function.comp_apply, Fin.val_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hexp : m + 1 - 1 - i.succ.val = m - 1 - i.val := by
      simp only [Fin.val_succ]; omega
    rw [hexp]

/-- `wordIndex` is the inner radix packing (the `finCongr` cast to
`Fintype.card (Word p (2^k))` preserves the value). -/
theorem wordIndex_val (w : Word p (2 ^ k)) :
    (wordIndex p k w).val = (wordPack w).val := by
  unfold wordIndex wordPack
  simp [packEquiv_apply]

/-- Inner word positions: the rank of a word is the big-endian
mixed-radix sum over its coordinates `j`. -/
theorem wordIndex_val_sum (w : Word p (2 ^ k)) :
    (wordIndex p k w).val =
      ∑ j, (w j).val * (2 ^ k) ^ (2 * p - 1 - 1 - j.val) := by
  rw [wordIndex_val, wordPack, pack_val_sum]

/-- `labelIndex` is the outer radix packing of the word indices:
its value is the `_pack` value (the final `finCongr` preserves it). -/
theorem labelIndex_val_eq_labelPack (v : Lbl p k) :
    (labelIndex p k v).val = (labelPack v).val := by
  unfold labelIndex labelPack
  have hfun : (Equiv.piCongrRight fun _ : Fin (2 * p - 1) => wordIndex p k) v =
      fun i => wordIndex p k (v i) := rfl
  simp only [Equiv.trans_apply, finCongr_apply, packEquiv_apply, hfun]
  rfl

/-- Outer positions: the rank of a label is the big-endian sum over
its outer coordinates `i`, weighted by powers of the word cardinality. -/
theorem labelIndex_val_sum (v : Lbl p k) :
    (labelIndex p k v).val =
      ∑ i, (wordIndex p k (v i)).val *
        (Fintype.card (Word p (2 ^ k))) ^ (2 * p - 1 - 1 - i.val) := by
  rw [labelIndex_val_eq_labelPack, labelPack, pack_val_sum]

/-- **Nested concrete rank equation** for `labelIndex`: one closed
two-level radix sum over outer positions `i` and inner word
positions `j`, with no equivalence left unexpanded. -/
theorem labelIndex_val_nested_sum (v : Lbl p k) :
    (labelIndex p k v).val =
      ∑ i, (∑ j, (v i j).val * (2 ^ k) ^ (2 * p - 1 - 1 - j.val)) *
        (Fintype.card (Word p (2 ^ k))) ^ (2 * p - 1 - 1 - i.val) := by
  rw [labelIndex_val_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [wordIndex_val_sum]

/-- The same nested equation with the word cardinality itself
expanded via `card_word` to a pure power of `2^k`. -/
theorem labelIndex_val_radix (v : Lbl p k) :
    (labelIndex p k v).val =
      ∑ i, (∑ j, (v i j).val * (2 ^ k) ^ (2 * p - 1 - 1 - j.val)) *
        ((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1 - 1 - i.val) := by
  rw [labelIndex_val_nested_sum, card_word]

/-- Cardinality of the label type in pure powers of `2^k`. -/
theorem card_Lbl (p k : ℕ) :
    Fintype.card (Lbl p k) = ((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1) := by
  simp [Lbl, Label, Word]

theorem labelOrder_length (p k : ℕ) :
    (labelOrder p k).length = Fintype.card (Lbl p k) := by
  simp [labelOrder]

/-- The element at rank `n` of the deterministic order is the label
whose `labelIndex` is `n`. -/
theorem labelOrder_getElem (n : Fin (Fintype.card (Lbl p k))) :
    (labelOrder p k)[n.val]'(by rw [labelOrder_length]; exact n.isLt)
      = (labelIndex p k).symm n := by
  simp [labelOrder]

/-- **Rank characterisation**: the label at position
`(labelIndex p k v).val` in the deterministic order is `v` itself,
so `(labelIndex p k v).val` is the concrete position/rank of `v`,
computed by `labelIndex_val_radix` above. -/
theorem labelOrder_getElem_labelIndex (v : Lbl p k) :
    (labelOrder p k)[(labelIndex p k v).val]'(by rw [labelOrder_length]; exact (labelIndex p k v).isLt)
      = v := by
  rw [labelOrder_getElem]
  simp

/-- The deterministic order contains every label. -/
theorem mem_labelOrder (x : Lbl p k) : x ∈ labelOrder p k := by
  simp only [labelOrder, List.mem_ofFn]
  exact ⟨labelIndex p k x, by simp⟩

/-- The deterministic order has no repeated label. -/
theorem labelOrder_nodup (p k : ℕ) : (labelOrder p k).Nodup := by
  unfold labelOrder
  exact List.nodup_ofFn.mpr (labelIndex p k).symm.injective

/-- **Deterministic order is a permutation of all labels**:
`labelOrder p k ~ Finset.univ.toList`. -/
theorem labelOrder_perm_univ (p k : ℕ) :
    List.Perm (labelOrder p k) Finset.univ.toList := by
  refine (List.perm_ext_iff_of_nodup (labelOrder_nodup p k)
    (Finset.nodup_toList Finset.univ)).mpr fun x => ?_
  simp only [Finset.mem_toList, Finset.mem_univ, iff_true]
  exact mem_labelOrder x

/-- Membership in the deterministic order is unconditional, stated
as an iff against `Finset.univ` membership. -/
theorem mem_labelOrder_iff (x : Lbl p k) :
    x ∈ labelOrder p k ↔ x ∈ (Finset.univ : Finset (Lbl p k)) := by
  simp [mem_labelOrder x]

#print axioms labelIndex_val_radix
#print axioms labelOrder_getElem_labelIndex
#print axioms mem_labelOrder
#print axioms labelOrder_perm_univ

end AdaptiveTape.StrokeMinor.LabelOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

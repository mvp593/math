/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeLabelFeed
import AdaptiveNativeStrokeLabelOrder
import AdaptiveNativeStrokePrepareOrder

/-! # `labelFeed` order, `labelIndex` rank, and `PrepareOrder35.rank`

Chapters 03 §5 and 04 §1 of `intmult-handoff/completion-proof`:
deterministic order by construction.  The actual ordered label list in
`StrokeLabelFeed`'s source order is `(labelFeed p k).2`: the list
`List.ofFn fun i => encLabel ((labelIndex p k).symm i)` of tally-encoded
labels.  This file links it, for universally varying `p k` and `v`, to

* the semantic order `LabelOrder.labelOrder p k = List.ofFn (labelIndex p k).symm`
  (`AdaptiveNativeStrokeLabelOrder`, whose rank equations are reused), and
* the first-index tally `PrepareOrder35.rank`.

Headline: `tally (labelIndex p k v).val` has length exactly
`PrepareOrder35.rank (labelOrder p k) v`, and also exactly
`PrepareOrder35.rank (labelFeed p k).2 (encLabel v)` in the actual
encoded feed list; `labelOrder p k` permutes `Finset.univ`.
No `Poly` execution is claimed. -/

namespace AdaptiveTape.StrokeMinor.LabelOrderEqSlim39

open AdaptiveTape.StrokeMinor.PrepareOrder35
open AdaptiveTape.AstraPivot
open OAI.Computability.IntegerMultiplication.Code

variable {p k : ℕ}

/-- Headline rank equation in the semantic ordered label list:
the length of `tally (labelIndex p k v).val` is exactly
`PrepareOrder35.rank` of `v` in `LabelOrder.labelOrder p k`. -/
theorem tally_labelIndex_length_eq_rank_labelOrder (v : AdaptiveTape.AstraPivot.Lbl p k) :
    (tally (labelIndex p k v).val).length =
      AdaptiveTape.StrokeMinor.PrepareOrder35.rank
        (AdaptiveTape.StrokeMinor.LabelOrder.labelOrder p k) v := by
  rw [tally_length]
  have hlen : (AdaptiveTape.StrokeMinor.LabelOrder.labelOrder p k).length =
      Fintype.card (AdaptiveTape.AstraPivot.Lbl p k) :=
    AdaptiveTape.StrokeMinor.LabelOrder.labelOrder_length p k
  have h := AdaptiveTape.StrokeMinor.PrepareOrder35.rank_get
    (AdaptiveTape.StrokeMinor.LabelOrder.labelOrder_nodup p k)
    ⟨(labelIndex p k v).val, by rw [hlen]; exact (labelIndex p k v).isLt⟩
  have hget : (AdaptiveTape.StrokeMinor.LabelOrder.labelOrder p k).get
        ⟨(labelIndex p k v).val, by rw [hlen]; exact (labelIndex p k v).isLt⟩ = v := by
    rw [List.get_eq_getElem]
    exact AdaptiveTape.StrokeMinor.LabelOrder.labelOrder_getElem_labelIndex v
  rw [hget] at h
  exact h.symm

/-- The semantic rank itself is `(labelIndex p k v).val`. -/
theorem rank_labelOrder_eq_labelIndex (v : AdaptiveTape.AstraPivot.Lbl p k) :
    AdaptiveTape.StrokeMinor.PrepareOrder35.rank
        (AdaptiveTape.StrokeMinor.LabelOrder.labelOrder p k) v =
      (labelIndex p k v).val := by
  have h := tally_labelIndex_length_eq_rank_labelOrder (p := p) (k := k) v
  rw [tally_length] at h
  exact h.symm

/-- `encLabel` is injective: tally lengths recover every entry value. -/
theorem encLabel_injective :
    Function.Injective
      (AdaptiveTape.StrokeMinor.EntryWire.encLabel (p := p) (q := 2 ^ k)) := by
  intro v w h
  funext i j
  apply Fin.ext
  -- `encLabel` is a `List.ofFn` at both levels; `List.ofFn_inj` twice.
  have h1 := List.ofFn_inj.mp h
  have hvi := congrFun h1 i
  have h2 := List.ofFn_inj.mp hvi
  have hvij := congrFun h2 j
  have h3 : (tally (v i j).val).length = (tally (w i j).val).length :=
    congrArg List.length hvij
  simpa [tally_length] using h3

/-- The actual encoded label list in `labelFeed p k` is the semantic
order `labelOrder p k` mapped by `encLabel`. -/
theorem labelFeed_snd_eq_map_encLabel_labelOrder :
    (AdaptiveTape.StrokeMinor.Control.labelFeed p k).2 =
      (AdaptiveTape.StrokeMinor.LabelOrder.labelOrder p k).map
        AdaptiveTape.StrokeMinor.EntryWire.encLabel := by
  simp only [AdaptiveTape.StrokeMinor.Control.labelFeed,
    AdaptiveTape.StrokeMinor.LabelOrder.labelOrder]
  rw [List.map_ofFn]
  rfl

/-- The entry of the actual `labelFeed` list at the tally rank of `v`
is `encLabel v`. -/
theorem labelFeed_snd_getElem_tally_labelIndex (v : AdaptiveTape.AstraPivot.Lbl p k) :
    (AdaptiveTape.StrokeMinor.Control.labelFeed p k).2[(tally (labelIndex p k v).val).length]'(by
          rw [tally_length, labelFeed_snd_eq_map_encLabel_labelOrder]
          simp only [List.length_map,
            AdaptiveTape.StrokeMinor.LabelOrder.labelOrder_length]
          exact (labelIndex p k v).isLt) =
      AdaptiveTape.StrokeMinor.EntryWire.encLabel v := by
  have hidx := AdaptiveTape.StrokeMinor.LabelOrder.labelOrder_getElem_labelIndex (p := p) (k := k) v
  simp only [labelFeed_snd_eq_map_encLabel_labelOrder, tally_length, List.getElem_map, hidx]

/-- **Headline in the actual feed list**: `tally (labelIndex p k v).val`
has length exactly `PrepareOrder35.rank` of `encLabel v` in
`(labelFeed p k).2`, the ordered labels encoded in `labelFeed`. -/
theorem tally_labelIndex_length_eq_rank_labelFeed (v : AdaptiveTape.AstraPivot.Lbl p k) :
    (tally (labelIndex p k v).val).length =
      AdaptiveTape.StrokeMinor.PrepareOrder35.rank
        (AdaptiveTape.StrokeMinor.Control.labelFeed p k).2
        (AdaptiveTape.StrokeMinor.EntryWire.encLabel v) := by
  rw [labelFeed_snd_eq_map_encLabel_labelOrder, tally_length]
  have hnodup : ((AdaptiveTape.StrokeMinor.LabelOrder.labelOrder p k).map
        AdaptiveTape.StrokeMinor.EntryWire.encLabel).Nodup :=
    (AdaptiveTape.StrokeMinor.LabelOrder.labelOrder_nodup p k).map
      encLabel_injective
  have hlen : ((AdaptiveTape.StrokeMinor.LabelOrder.labelOrder p k).map
        AdaptiveTape.StrokeMinor.EntryWire.encLabel).length =
      Fintype.card (AdaptiveTape.AstraPivot.Lbl p k) := by
    rw [List.length_map, AdaptiveTape.StrokeMinor.LabelOrder.labelOrder_length]
  have h := AdaptiveTape.StrokeMinor.PrepareOrder35.rank_get hnodup
    ⟨(labelIndex p k v).val, by rw [hlen]; exact (labelIndex p k v).isLt⟩
  have hget : ((AdaptiveTape.StrokeMinor.LabelOrder.labelOrder p k).map
        AdaptiveTape.StrokeMinor.EntryWire.encLabel).get
        ⟨(labelIndex p k v).val, by rw [hlen]; exact (labelIndex p k v).isLt⟩ =
      AdaptiveTape.StrokeMinor.EntryWire.encLabel v := by
    rw [List.get_eq_getElem, List.getElem_map,
      AdaptiveTape.StrokeMinor.LabelOrder.labelOrder_getElem_labelIndex v]
  rw [hget] at h
  exact h.symm

/-- The semantic ordered label list permutes `Finset.univ`. -/
theorem labelOrder_perm_univ (p k : ℕ) :
    List.Perm (AdaptiveTape.StrokeMinor.LabelOrder.labelOrder p k)
      (Finset.univ : Finset (AdaptiveTape.AstraPivot.Lbl p k)).toList :=
  AdaptiveTape.StrokeMinor.LabelOrder.labelOrder_perm_univ p k

/-- Consequently the actual encoded feed list is the image of the
univ-permuting semantic order. -/
theorem labelFeed_snd_perm_map_univ (p k : ℕ) :
    List.Perm (AdaptiveTape.StrokeMinor.Control.labelFeed p k).2
      ((Finset.univ : Finset (AdaptiveTape.AstraPivot.Lbl p k)).toList.map
        AdaptiveTape.StrokeMinor.EntryWire.encLabel) := by
  rw [labelFeed_snd_eq_map_encLabel_labelOrder]
  exact List.Perm.map _ (labelOrder_perm_univ p k)

/-- Source-order link from `StrokeLabelFeed`: under its `Enumerates`
hypothesis, the generated `Control.feed` at `geometry p k` is the
actual `labelFeed p k`, so the same tally-rank equation holds for its
second component. -/
theorem feed_snd_tally_rank {words : AdaptiveTape.StrokeMinor.Control.Generator}
    (h : AdaptiveTape.StrokeMinor.Control.Enumerates words)
    (v : AdaptiveTape.AstraPivot.Lbl p k) :
    (tally (labelIndex p k v).val).length =
      AdaptiveTape.StrokeMinor.PrepareOrder35.rank
        (AdaptiveTape.StrokeMinor.Control.feed words
          (AdaptiveTape.StrokeMinor.Control.geometry p k)).2
        (AdaptiveTape.StrokeMinor.EntryWire.encLabel v) := by
  rw [AdaptiveTape.StrokeMinor.Control.feed_eq h p k]
  exact tally_labelIndex_length_eq_rank_labelFeed (p := p) (k := k) v

/-- Combined explicit source-order statement. -/
theorem labelOrderEq_combined (v : AdaptiveTape.AstraPivot.Lbl p k) :
    (tally (labelIndex p k v).val).length =
        AdaptiveTape.StrokeMinor.PrepareOrder35.rank
          (AdaptiveTape.StrokeMinor.LabelOrder.labelOrder p k) v ∧
      (tally (labelIndex p k v).val).length =
        AdaptiveTape.StrokeMinor.PrepareOrder35.rank
          (AdaptiveTape.StrokeMinor.Control.labelFeed p k).2
          (AdaptiveTape.StrokeMinor.EntryWire.encLabel v) ∧
      List.Perm (AdaptiveTape.StrokeMinor.LabelOrder.labelOrder p k)
        (Finset.univ : Finset (AdaptiveTape.AstraPivot.Lbl p k)).toList :=
  ⟨tally_labelIndex_length_eq_rank_labelOrder (p := p) (k := k) v,
   tally_labelIndex_length_eq_rank_labelFeed (p := p) (k := k) v,
   labelOrder_perm_univ p k⟩

#print axioms tally_labelIndex_length_eq_rank_labelOrder
#print axioms tally_labelIndex_length_eq_rank_labelFeed
#print axioms labelFeed_snd_getElem_tally_labelIndex
#print axioms labelOrder_perm_univ
#print axioms feed_snd_tally_rank
#print axioms labelOrderEq_combined

end AdaptiveTape.StrokeMinor.LabelOrderEqSlim39
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

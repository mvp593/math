/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeRouteTags
import AdaptiveNativeStrokeBasicWire
import AdaptiveNativeStrokeLabelOrder
import AdaptiveNativePriceStep

/-! # `Poly` retained idle-block tags with a starting offset

Per chapters 03–04 of `intmult-handoff/completion-proof` (trace by
construction; actual callback charge), destinations whose compiled gate
list is empty — the `Sum.inl` (idle) labels in `FirstControl.firstCode`,
where `firstCode hp (.inl _) = []` — are retained in the control stream
as empty blocks `[] : List BasicWire.RawIssue`.  `FirstControl` already
emits the non-idle prepare tickets through `prepareRaw`; this file does
not duplicate that expansion.  It supplies only the missing retained-idle
enumeration: from a list of blocks and a starting offset tally, produce

`idleTags (tally off, blocks) = [(tally (off+0), blocks[0]), …]`

as a `Code.Poly` map to `List (Tally × List BasicWire.RawIssue)`, built
from `VisitKeysSlim35.tagged` (ordinal `Iter.lineup` zip, `Poly`) shifted
by `addTally` (`AdaptiveNativePriceStep`), and proved exact against
`RouteTags.tagged_pos`: on `l.map enc` for `l` a permutation of
`Finset.univ.toList`, the tag of `a` is exactly
`tally (off + ((posEquiv hl).symm a).val)`.  Specialising to the
deterministic label order `labelOrder p k` (permutation of all
`Lbl p k`), the position is `(labelIndex p k v).val`.  The empty gate
block is the actual compiled idle block: `([] : List (Gate …)).map
StrokeFanWireSlim40.gateCode = []` and `BasicWire.basic_list` gives the
empty issue list, so an idle label retains exactly `(tally off, [])`.
All `p k f m off w` and all lists vary; nothing is specialised.
Namespace `AdaptiveTape.StrokeMinor.StrokeIdleTags46`.  No downstream
imports.  No `sorry`/`admit`/extra axioms. -/

namespace AdaptiveTape.StrokeMinor.StrokeIdleTags46

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.AstraPivot
open AdaptiveTape.StrokeMinor.VisitKeysSlim35
open AdaptiveTape.StrokeMinor.RouteTags
open AdaptiveTape.StrokeMinor.FunctionOrder
open AdaptiveTape.StrokeMinor.LabelOrder

noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

variable {p k f m : ℕ}

/-- Input of the retained idle-tag enumeration: starting offset tally
and the retained blocks (one `List BasicWire.RawIssue` per label). -/
abbrev IdleInput := Tally × List (List AdaptiveTape.StrokeMinor.BasicWire.RawIssue)

/-- Shift one tagged block by the common starting offset:
`(off, (tally i, block)) ↦ (off + i, block)` on tallies. -/
def shiftEntry (z : Tally × Tally × List AdaptiveTape.StrokeMinor.BasicWire.RawIssue) :
    Tally × List AdaptiveTape.StrokeMinor.BasicWire.RawIssue :=
  (AdaptiveTape.NativePrice.addTally (z.1, z.2.1), z.2.2)

theorem shiftEntry_poly : Poly shiftEntry := by
  unfold shiftEntry
  fun_prop

/-- **Retained idle-block tags**: tag block `i` by `off + i`, uniformly
`Poly` in the offset tally and the block list. -/
def idleTags (q : IdleInput) : List (Tally × List AdaptiveTape.StrokeMinor.BasicWire.RawIssue) :=
  polyPush shiftEntry (q.1, tagged q.2)

theorem idleTags_poly : Poly idleTags := by
  have ht : Poly (fun q : IdleInput => tagged q.2) :=
    (by fun_prop : Poly (fun q : IdleInput => q.2)).compose
      (tagged_poly ([] : List AdaptiveTape.StrokeMinor.BasicWire.RawIssue))
  have hprep : Poly (fun q : IdleInput => (q.1, tagged q.2)) :=
    (by fun_prop : Poly (fun q : IdleInput => q.1)).pair ht
  have hpush : Poly (polyPush shiftEntry) :=
    Poly.push default default shiftEntry_poly
  exact hprep.compose hpush

theorem idleTags_length (q : IdleInput) : (idleTags q).length = q.2.length := by
  simp [idleTags, polyPush, tagged_length]

/-- Exact entry: block `i` carries tag `tally (off + i)`. -/
theorem idleTags_getElem (off i : ℕ)
    (blocks : List (List AdaptiveTape.StrokeMinor.BasicWire.RawIssue))
    (hi : i < (idleTags (tally off, blocks)).length) :
    (idleTags (tally off, blocks))[i]'hi =
      (tally (off + i), blocks[i]'(by rwa [idleTags_length] at hi)) := by
  have hi' : i < blocks.length := by rwa [idleTags_length] at hi
  have htag := tagged_getElem blocks i (by rwa [tagged_length])
  simp only [idleTags, polyPush, List.getElem_map]
  rw [htag]
  simp [shiftEntry, AdaptiveTape.NativePrice.addTally_tally]

/-- Tags are exactly `off, off+1, …`: the `i`-th tag tally has length
`off + i`. -/
theorem idleTags_tag_length (off i : ℕ)
    (blocks : List (List AdaptiveTape.StrokeMinor.BasicWire.RawIssue))
    (hi : i < (idleTags (tally off, blocks)).length) :
    ((idleTags (tally off, blocks))[i]'hi).1.length = off + i := by
  rw [idleTags_getElem off i blocks hi, tally_length]

/-- Untagging recovers the retained blocks in order. -/
theorem idleTags_map_snd (off : ℕ)
    (blocks : List (List AdaptiveTape.StrokeMinor.BasicWire.RawIssue)) :
    (idleTags (tally off, blocks)).map Prod.snd = blocks := by
  apply List.ext_getElem
  · simp [idleTags_length]
  · intro i hi hi'
    have hit : i < (idleTags (tally off, blocks)).length := by
      rwa [List.length_map] at hi
    simp only [List.getElem_map]
    rw [idleTags_getElem off i blocks hit]

theorem idleTags_singleton (off : ℕ)
    (b : List AdaptiveTape.StrokeMinor.BasicWire.RawIssue) :
    idleTags (tally off, [b]) = [(tally off, b)] := by
  have h0 := idleTags_getElem off 0 [b] (by simp [idleTags_length])
  apply List.ext_getElem
  · simp [idleTags_length]
  · intro i hi hi'
    have hi0 : i = 0 := by
      have : i < 1 := by simpa using hi'
      omega
    subst hi0
    simpa using h0

/-- **Exact `tagged_pos` form**: on the encoded list `l.map enc` of a
permutation `l` of all elements of a fintype `A`, the retained block of
`a` is tagged `tally (off + position a)`, where the position is
`((posEquiv hl).symm a).val` — exactly `RouteTags.tagged_pos`, shifted
by the starting offset. -/
theorem idleTags_map_enc_eq {A : Type} [Fintype A] [DecidableEq A]
    {l : List A} (hl : l.Perm Finset.univ.toList)
    (enc : A → List AdaptiveTape.StrokeMinor.BasicWire.RawIssue) (off : ℕ) :
    idleTags (tally off, l.map enc) =
      l.map (fun a => (tally (off + ((posEquiv hl).symm a).val), enc a)) := by
  unfold idleTags
  rw [tagged_pos hl enc]
  simp only [polyPush, List.map_map]
  apply List.map_congr_left
  intro a _
  simp [shiftEntry, AdaptiveTape.NativePrice.addTally_tally]

/-- Position in the deterministic label order is the `labelIndex` rank:
`((posEquiv (labelOrder_perm_univ p k)).symm v).val = (labelIndex p k v).val`. -/
theorem posEquiv_labelOrder_symm_val (v : Lbl p k) :
    ((posEquiv (labelOrder_perm_univ p k)).symm v).val = (labelIndex p k v).val := by
  have hlt : (labelIndex p k v).val < (labelOrder p k).length := by
    rw [labelOrder_length]
    exact (labelIndex p k v).isLt
  have hsymm : (posEquiv (labelOrder_perm_univ p k)).symm v =
      ⟨(labelIndex p k v).val, hlt⟩ := by
    rw [Equiv.symm_apply_eq, posEquiv_apply, List.get_eq_getElem]
    exact (labelOrder_getElem_labelIndex v).symm
  rw [hsymm]

/-- **Retained idle labels in label order**: every label's empty block
`[]` is tagged `tally (off + (labelIndex p k v).val)`, in
`labelOrder p k` order. -/
theorem labelOrder_idleTags (off : ℕ) :
    idleTags (tally off,
        (labelOrder p k).map (fun _ => ([] : List AdaptiveTape.StrokeMinor.BasicWire.RawIssue))) =
      (labelOrder p k).map
        (fun v => (tally (off + (labelIndex p k v).val),
          ([] : List AdaptiveTape.StrokeMinor.BasicWire.RawIssue))) := by
  rw [idleTags_map_enc_eq (labelOrder_perm_univ p k)
    (fun _ => ([] : List AdaptiveTape.StrokeMinor.BasicWire.RawIssue)) off]
  apply List.map_congr_left
  intro v _
  rw [posEquiv_labelOrder_symm_val v]

/-- **Idle gate block**: the compiled gate list of an idle label is
empty, its `StrokeFanWireSlim40.gateCode` list is empty, and
`BasicWire.basic_list` expands it to the empty issue list; retaining
that single idle block at offset `off` gives exactly `[(tally off, [])]`. -/
theorem idleTags_gate_block_nil (off w : ℕ) :
    idleTags (tally off,
        [polyPush AdaptiveTape.StrokeMinor.BasicWire.basic
          ((tally w, tally m),
            ([] : List (Gate p k (2 ^ f) m)).map
              AdaptiveTape.StrokeMinor.StrokeFanWireSlim40.gateCode)]) =
      [(tally off, ([] : List AdaptiveTape.StrokeMinor.BasicWire.RawIssue))] := by
  have hb : polyPush AdaptiveTape.StrokeMinor.BasicWire.basic
      ((tally w, tally m),
        ([] : List (Gate p k (2 ^ f) m)).map
          AdaptiveTape.StrokeMinor.StrokeFanWireSlim40.gateCode) =
      ([] : List AdaptiveTape.StrokeMinor.BasicWire.RawIssue) := by
    rw [AdaptiveTape.StrokeMinor.BasicWire.basic_list w ([] : List (Gate p k (2 ^ f) m))
      (fun g hg => absurd hg List.not_mem_nil)]
    rfl
  rw [hb]
  exact idleTags_singleton off []

/-- **Main theorem**: `idleTags` is `Poly`; on a permutation list its
tags are exactly the `tagged_pos` positions shifted by the offset; on
the deterministic label order they are the `labelIndex` ranks shifted
by the offset, with tag lengths `off + rank`; and the actual empty
compiled gate block retains exactly `(tally off, [])`.  All parameters
`p k f m off w` vary. -/
theorem idleTags_main :
    Poly idleTags ∧
    (∀ {A : Type} [Fintype A] [DecidableEq A] {l : List A}
      (hl : l.Perm Finset.univ.toList)
      (enc : A → List AdaptiveTape.StrokeMinor.BasicWire.RawIssue) (off : ℕ),
      idleTags (tally off, l.map enc) =
        l.map (fun a => (tally (off + ((posEquiv hl).symm a).val), enc a))) ∧
    (∀ off : ℕ,
      idleTags (tally off,
          (labelOrder p k).map (fun _ => ([] : List AdaptiveTape.StrokeMinor.BasicWire.RawIssue))) =
        (labelOrder p k).map
          (fun v => (tally (off + (labelIndex p k v).val),
            ([] : List AdaptiveTape.StrokeMinor.BasicWire.RawIssue)))) ∧
    (∀ off w : ℕ,
      idleTags (tally off,
          [polyPush AdaptiveTape.StrokeMinor.BasicWire.basic
            ((tally w, tally m),
              ([] : List (Gate p k (2 ^ f) m)).map
                AdaptiveTape.StrokeMinor.StrokeFanWireSlim40.gateCode)]) =
        [(tally off, ([] : List AdaptiveTape.StrokeMinor.BasicWire.RawIssue))]) := by
  exact ⟨idleTags_poly,
    fun hl enc off => idleTags_map_enc_eq hl enc off,
    fun off => labelOrder_idleTags off,
    fun off w => idleTags_gate_block_nil off w⟩

#print axioms shiftEntry_poly
#print axioms idleTags_poly
#print axioms idleTags_getElem
#print axioms idleTags_tag_length
#print axioms idleTags_singleton
#print axioms idleTags_map_enc_eq
#print axioms posEquiv_labelOrder_symm_val
#print axioms labelOrder_idleTags
#print axioms idleTags_gate_block_nil
#print axioms idleTags_main

end
end AdaptiveTape.StrokeMinor.StrokeIdleTags46
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePaddedRead
import AdaptiveNativeGatherVolumeClosure

/-! # Validity of actual stride labels for the inverse merge

For every actual stride stage `j : StrideStage cutoff parameter`, every
label `l ∈ strideLabels j` is a valid flat fragment label and decodes to
exactly `prefixCount j.1.packet.1` rows (the merge alignment count).

Proof route: `forwardLabels_eq` (checked bundle shape: header
`(ctl.2.2.2.1, ctl.2.1)`, payload the gather intervals over the stock
chunks), converted to record-interval form by
`NativePaddedRead.strideLabel_snd_eq`; the intervals are uniform of
length `u = ctl.2.1.length > 0` (`production_u_pos`) and there are
`prefixCount` of them (`stockChunks_length`), so the label has the
`validFlatFragmentLabel` witness with those rows, and
`decodeFlatFragmentLabel_exact` gives the decoded row count.
Conformance (`labelFullControls_conform`) identifies the header tally
with `tally (prefixCount p)`. -/

namespace AdaptiveTape.NativeMergeValid

open AdaptiveTape
open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.NativeStrideGather
open AdaptiveTape.NativeLabelControls
open AdaptiveTape.NativePaddedRead
open AdaptiveTape.NativeGatherVolumeClosure
open AdaptiveTape.NativeLiveSignedJoin
open OAI.Computability.IntegerMultiplication.Code

variable {cutoff parameter : ℕ}

theorem strideLabels_valid_and_decode_length (j : StrideStage cutoff parameter) :
    ∀ l ∈ strideLabels j, validFlatFragmentLabel l ∧
      (decodeFlatFragmentLabel l).length = prefixCount j.1.packet.1 := by
  intro l hl
  -- tally of the length is the identity on tallies
  have tallyEq : ∀ t : Tally, tally t.length = t := by
    intro t
    induction t with
    | nil => rfl
    | cons b ts ih => cases b <;> simp [ih]
  set p := j.1.packet.1 with hp
  set b := j.1.fragment with hb_def
  set ctl := labelFullControls j.1 with hctl
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hl
  have hb : b ≤ p.n := j.1.fragmentFits
  have hconf := labelFullControls_conform j.1
  have hk' : k < ctl.1.length := by
    have hlen := strideLabels_length j
    rw [hlen] at hk
    exact hk
  -- header identification from `forwardLabels_eq`
  have hEq := forwardLabels_eq p b hb ctl hconf
  have h1 : k < (forwardLabels p b ctl).length := by
    rw [forwardLabels_length _ _ hb _ hconf]; exact hk'
  have hget := getElem_transfer hEq k h1 (by simp; exact hk')
  rw [List.getElem_map, List.getElem_range] at hget
  have hfst : ((strideLabels j)[k]'hk).1 = (ctl.2.2.2.1, ctl.2.1) :=
    congrArg Prod.fst hget
  -- payload identification in record-interval form
  set rows := (stockChunks p b).map
    (recordInterval ctl.2.1.length (zeroOfControls ctl) k) with hrows_def
  have hsnd : ((strideLabels j)[k]'hk).2 = rows.flatten := strideLabel_snd_eq j k hk'
  have huniform : ∀ row ∈ rows, row.length = ctl.2.1.length :=
    strideLabel_intervals_uniform j k
  have hrowsLen : rows.length = prefixCount p := by
    rw [hrows_def, List.length_map, stockChunks_length]
  have hu : 0 < ctl.2.1.length := production_u_pos j.1
  -- reassemble the label in canonical valid form
  have hfst' : ((strideLabels j)[k]'hk).1 = (tally rows.length, tally ctl.2.1.length) := by
    rw [hfst, hrowsLen, ← hconf.1, tallyEq, tallyEq]
  have hshape : (strideLabels j)[k]'hk =
      ((tally rows.length, tally ctl.2.1.length), rows.flatten) :=
    Prod.ext hfst' hsnd
  refine ⟨⟨ctl.2.1.length, rows, hu, huniform, hshape⟩, ?_⟩
  rw [hshape, decodeFlatFragmentLabel_exact _ _ huniform]
  exact hrowsLen

#print axioms strideLabels_valid_and_decode_length

end AdaptiveTape.NativeMergeValid
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

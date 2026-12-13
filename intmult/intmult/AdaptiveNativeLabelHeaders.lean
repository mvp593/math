/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLabelWire

/-! # Headers and marks of actual stride labels

For every actual stage `j : StrideStage cutoff parameter`, every entry of
`strideLabels j` has the same header
`(tally (prefixCount j.1.packet.1), (labelFullControls j.1).2.1)`.
This is the label equation `forwardLabels_eq` read through
`labelFullControls_conform` (whose fourth component identifies the parked
prefix tally with `tally (prefixCount _)`).

Consequently, for a uniform label list — every record of length `w` and
every bundle (record list) of length `L` — `marks ls` is explicitly
determined by `ls.map Prod.fst`, `w` and `L`. -/

namespace AdaptiveTape.NativeLabelWire

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativePacketSignedStage NativeTileInject NativeStrideGather NativeLiveFrame
open InterchangeNativeFrame InterchangePivotHeader InterchangeFrameExec
open NativeLiveFragment NativeLabelControls

variable {cutoff parameter : ℕ}

/-- **Constant header of the actual stride labels.** Every label produced
at stage `j` carries the header `(tally P, u)` where
`P = prefixCount j.1.packet.1` and `u = (labelFullControls j.1).2.1`. -/
theorem strideLabels_map_fst (j : StrideStage cutoff parameter) :
    (strideLabels j).map Prod.fst =
      List.replicate (strideLabels j).length
        (tally (prefixCount j.1.packet.1), (labelFullControls j.1).2.1) := by
  have hconf := labelFullControls_conform j.1
  have hEq := forwardLabels_eq j.1.packet.1 j.1.fragment j.1.fragmentFits
    (labelFullControls j.1) hconf
  have htally : (labelFullControls j.1).2.2.2.1 =
      tally (prefixCount j.1.packet.1) := hconf.2.2.2.1
  unfold strideLabels
  rw [hEq, htally]
  simp only [List.map_map, Function.comp_def]
  rw [List.map_const', List.length_range, List.length_map, List.length_range]

/-- **Marks on a uniform label list are determined by the headers.**
If every record of every label in `ls` has length `w` and every label's
bundle has length `L`, then `marks ls` is the explicit function of
`ls.map Prod.fst`, `w` and `L` displayed below: each mark is the label's
header paired with `L` copies of `tally w`. -/
theorem marks_eq_of_uniform {w L : ℕ} (ls : List Label)
    (hrec : ∀ l ∈ ls, ∀ r ∈ l.2, r.length = w)
    (hlen : ∀ l ∈ ls, l.2.length = L) :
    marks ls = (ls.map Prod.fst).map (fun h => (h, List.replicate L (tally w))) := by
  unfold marks
  induction ls with
  | nil => rfl
  | cons a t ih =>
    have hrec_a : ∀ r ∈ a.2, r.length = w :=
      fun r hr => hrec a (by simp) r hr
    have hlen_a : a.2.length = L :=
      hlen a (by simp)
    have hrec_t : ∀ l ∈ t, ∀ r ∈ l.2, r.length = w :=
      fun l hl => hrec l (List.mem_cons_of_mem a hl)
    have hlen_t : ∀ l ∈ t, l.2.length = L :=
      fun l hl => hlen l (List.mem_cons_of_mem a hl)
    rw [List.map_cons, List.map_cons, List.map_cons, ih hrec_t hlen_t]
    congr 1
    have hmap : a.2.map (fun r => tally r.length) =
        a.2.map (fun _ => tally w) := by
      apply List.map_congr_left
      intro r hr
      rw [hrec_a r hr]
    rw [hmap, List.map_const', hlen_a]

#print axioms strideLabels_map_fst
#print axioms marks_eq_of_uniform

end AdaptiveTape.NativeLabelWire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

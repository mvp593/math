/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCoordsPoly

/-!
# Stroke anchor cut: `Poly` from a `Bool` mask to anchor / rest / inactive

Chapters 03–04 of `intmult-handoff/completion-proof` use nested rectangle
keys for stage routes in increasing coordinate order; the anchor is the
first active coordinate.

For arbitrary `h p` (no hardcoded values), this file constructs, from
`CoordsPoly.coordsTally` (in `AdaptiveNativeStrokeCoordsPoly`, queued for
canonical build), the map

`anchorCut mask = ((coordsTally mask).1.headD [], (coordsTally mask).1.tail,
                   (coordsTally mask).2)`

i.e. `(tally anchor, activeWithoutAnchor, inactive)`, where the anchor
component is obtained via the leader (`Iter.leader`, head with default
`[]`) and the rest via `List.tail`.  It proves:

* `anchorCut` is `Poly`;
* exactness on `maskOfSupport s` for `s : FarRectangles.Support h p` with
  `hp : 0 < p`: the anchor component is `tally (anchor hp s).val.val`, the
  second component is the erased-anchor active coords mapped by `tally`,
  and the third component is the inactive coords mapped by `tally`,
  via `coordsTally_maskOfSupport_anchor` and
  `coordsTally_maskOfSupport_snd`.

No assignments or product.  No downstream or WalshVisit imports.
No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.AnchorCutSlim37

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.StrokeMinor.CoordsPoly
open OAI.Computability.NearSquareRoot
open AdaptiveTape.StrokeMinor.Incidence
open AdaptiveTape.StrokeMinor.SupportCover

noncomputable section

variable {h p : ℕ} {hp : 0 < p}

/-- `List.tail` on tally lists is `Easy` (peel one element, `Easy.listCase`). -/
theorem easy_tail_tally : Easy (List.tail : List Tally → List Tally) := by
  suffices htail : (List.tail : List Tally → List Tally) =
      (fun l => List.casesOn l ([] : List Tally) (fun _ xs => xs)) from
    htail ▸ Easy.listCase ([] : List Tally)
      (Easy.snd : Easy (fun q : Tally × List Tally => q.2))
  funext l
  cases l <;> rfl

/-- The anchor cut: leader (head, default `[]`) of the active tally list,
its tail, and the inactive tally list, all from `coordsTally`. -/
def anchorCut (mask : List Bool) : Tally × List Tally × List Tally :=
  ((coordsTally mask).1.headD [], (coordsTally mask).1.tail, (coordsTally mask).2)

/-- **`anchorCut` is `Poly`** (uniformly for all masks): it is the pairing of
`Iter.leader []` applied to the active list, `List.tail` applied to the
active list, and the inactive list from `coordsTally_poly`. -/
@[fun_prop]
theorem anchorCut_poly : Poly anchorCut := by
  have hhead : Poly (fun mask : List Bool => (coordsTally mask).1.headD ([] : Tally)) :=
    coordsTally_poly.fstCompose.compose (Iter.leader ([] : Tally)).poly
  have htail : Poly (fun mask : List Bool => (coordsTally mask).1.tail) :=
    coordsTally_poly.fstCompose.compose easy_tail_tally.poly
  have hinact : Poly (fun mask : List Bool => (coordsTally mask).2) :=
    coordsTally_poly.sndCompose
  exact hhead.pair (htail.pair hinact)

/-- **Exactness on `maskOfSupport s`**: the anchor tally is the head of the
active list, the second component is the active-minus-anchor coords, and
the third component is the inactive coords, all mapped by `tally`. -/
theorem anchorCut_maskOfSupport (s : FarRectangles.Support h p) :
    anchorCut (AdaptiveTape.StrokeMinor.SupportCover.maskOfSupport s) =
      (tally (FarRectangles.anchor hp s).val.val,
        (AdaptiveTape.StrokeMinor.Incidence.coords
          (fun i => i ∈ s.val.erase (FarRectangles.anchor hp s).val)).map
            (fun j => tally j.val.val),
        (AdaptiveTape.StrokeMinor.Incidence.coords
          (fun i => i ∉ s.val)).map (fun j => tally j.val.val)) := by
  obtain ⟨tail, hsplit, htail_eq⟩ :=
    coordsTally_maskOfSupport_anchor (hp := hp) s
  have h2 := coordsTally_maskOfSupport_snd s
  unfold anchorCut
  rw [hsplit, h2, htail_eq]
  rfl

/-- Headline: `Poly` conversion, exact on `maskOfSupport s` with the anchor
tally, the active-without-anchor list, and the inactive list. -/
theorem anchorCut_main (s : FarRectangles.Support h p) :
    Poly anchorCut ∧
    anchorCut (AdaptiveTape.StrokeMinor.SupportCover.maskOfSupport s) =
      (tally (FarRectangles.anchor hp s).val.val,
        (AdaptiveTape.StrokeMinor.Incidence.coords
          (fun i => i ∈ s.val.erase (FarRectangles.anchor hp s).val)).map
            (fun j => tally j.val.val),
        (AdaptiveTape.StrokeMinor.Incidence.coords
          (fun i => i ∉ s.val)).map (fun j => tally j.val.val)) :=
  ⟨anchorCut_poly, anchorCut_maskOfSupport (hp := hp) s⟩

#print axioms easy_tail_tally
#print axioms anchorCut_poly
#print axioms anchorCut_maskOfSupport
#print axioms anchorCut_main

end

end AdaptiveTape.StrokeMinor.AnchorCutSlim37
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

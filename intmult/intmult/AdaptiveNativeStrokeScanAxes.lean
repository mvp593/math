/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMicro
import AdaptiveNativePolyMul

/-! # Scan axes: tally-width `Poly` generation of the axisIndex lists

Per chapters 03 (§3) and 04 of `intmult-handoff/completion-proof`:
the two actual axis enumerations used by `StrokeMicro.scans`,

* `StrokeScript.axes p k` (post gates), and
* `StrokeGatherFold.axesRank p k` (pull gates),

are both the `axisIndex p k`-rank order.  Hence the list obtained by
mapping `a ↦ tally (axisIndex p k a).val` over either list is exactly
`Iter.lineup (tally (hammingReserve p k))`, and the ordered pair list
`[(false,t),(true,t)]` flattened over it is a `Poly` word of the tally
width.  Projecting actual `StrokeMicro.scans` of pull/post gates only
to `(side, tally (axisIndex p k axis).val)` gives exactly that pair
list, in order.  All parameters `p k f m j g` vary; nothing is
hardcoded.  No downstream/Walsh imports. -/

namespace AdaptiveTape.StrokeMinor.ScanAxes

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint

variable {p k f m : ℕ}

/-! ## The tally-width word and its `Poly`ness -/

/-- The tally list generated from a width tally: `Iter.lineup`. -/
def widthTallies (t : Tally) : List Tally := Iter.lineup t

theorem widthTallies_poly : Poly widthTallies := Iter.poly_line

/-! ## Exact lists over both axis enumerations -/

theorem axes_eq_axesRank (p k : ℕ) :
    StrokeScript.axes p k = StrokeGatherFold.axesRank p k := by
  rw [StrokeGatherFold.axesRank, StrokeScript.axes, List.ofFn_eq_map]

/-- Mapping `tally ∘ (axisIndex p k).val` over `StrokeScript.axes`
is exactly the lineup of the tally width `hammingReserve p k`. -/
theorem script_tallies_eq (p k : ℕ) :
    (StrokeScript.axes p k).map (fun a => tally (axisIndex p k a).val) =
      widthTallies (tally (hammingReserve p k)) := by
  rw [widthTallies, Iter.lined, StrokeScript.axes, List.map_ofFn]
  congr 1
  funext i
  simp

/-- Mapping `tally ∘ (axisIndex p k).val` over `StrokeGatherFold.axesRank`
is exactly the lineup of the tally width `hammingReserve p k`. -/
theorem rank_tallies_eq (p k : ℕ) :
    (StrokeGatherFold.axesRank p k).map (fun a => tally (axisIndex p k a).val) =
      widthTallies (tally (hammingReserve p k)) := by
  rw [← axes_eq_axesRank]
  exact script_tallies_eq p k

/-! ## The ordered `(false, t), (true, t)` pair list -/

/-- One axis tally widened to its two side-tagged entries. -/
def pairOne (t : Tally) : List (Bool × Tally) := [(false, t), (true, t)]

theorem pairOne_poly : Poly pairOne := by
  have e : Easy (fun t : Tally => [(false, t), (true, t)]) := by fun_prop
  exact e.poly

/-- The ordered side/tally pair list generated from a width tally. -/
def pairTallies (t : Tally) : List (Bool × Tally) :=
  (widthTallies t).flatMap pairOne

theorem pairTallies_poly : Poly pairTallies := by
  have hmap : Poly (fun l : List Tally => l.map pairOne) :=
    Poly.maps pairOne pairOne_poly
  have hflat : Poly (fun l : List (List (Bool × Tally)) => l.flatten) :=
    Easy.flatten.poly
  have h := Iter.poly_line.compose (hmap.compose hflat)
  have heq : pairTallies =
      (fun l : List (List (Bool × Tally)) => l.flatten) ∘
        (fun l : List Tally => l.map pairOne) ∘ Iter.lineup := by
    funext t
    simp [pairTallies, widthTallies, List.flatMap_def]
  rw [heq]
  exact h

/-- Exact form of the pair list on a tally width. -/
theorem pairTallies_tally (p k : ℕ) :
    pairTallies (tally (hammingReserve p k)) =
      (List.finRange (hammingReserve p k)).flatMap
        (fun i => [(false, tally i.val), (true, tally i.val)]) := by
  simp only [pairTallies, widthTallies, Iter.lined, List.ofFn_eq_map]
  rw [List.flatMap_def, List.flatMap_def, List.map_map]
  rfl

/-! ## Projection of actual scans to side and axisIndex only -/

/-- Project a scan to its side tag and the tally of its axis index. -/
noncomputable def proj (s : StrokeMicro.Scan p k f m) : Bool × Tally :=
  match s with
  | .sign b a => (b, tally (axisIndex p k a).val)
  | .feed _ a _ => (false, tally (axisIndex p k a).val)
  | .pull b _ a _ => (b, tally (axisIndex p k a).val)
  | .post b _ a _ => (b, tally (axisIndex p k a).val)

theorem pulls_proj (j : Fin m) (g : Reserve p k (2^f) →+ Pair (2^f))
    (a : Axis p k) :
    (StrokeMicro.pulls j g a).map proj =
      [(false, tally (axisIndex p k a).val), (true, tally (axisIndex p k a).val)] := by
  simp [StrokeMicro.pulls, proj]

theorem posts_proj (j : Fin m) (g : Pair (2^f) →+ Reserve p k (2^f))
    (a : Axis p k) :
    (StrokeMicro.posts j g a).map proj =
      [(false, tally (axisIndex p k a).val), (true, tally (axisIndex p k a).val)] := by
  simp [StrokeMicro.posts, proj]

/-- Pull scans, projected to side and axisIndex, are exactly the
ordered pair list over the rank axis order. -/
theorem pull_scans_proj (j : Fin m) (g : Reserve p k (2^f) →+ Pair (2^f)) :
    (StrokeMicro.scans (.pull j g)).map proj =
      pairTallies (tally (hammingReserve p k)) := by
  have h : (StrokeMicro.scans (.pull j g)).map proj =
      (StrokeGatherFold.axesRank p k).flatMap
        (fun a => [(false, tally (axisIndex p k a).val),
          (true, tally (axisIndex p k a).val)]) := by
    rw [StrokeMicro.scans, List.map_flatMap]
    exact List.flatMap_congr (fun a _ => pulls_proj j g a)
  rw [h, pairTallies, ← rank_tallies_eq p k, List.flatMap_map]
  rfl

/-- Post scans, projected to side and axisIndex, are exactly the
ordered pair list over the script axis order. -/
theorem post_scans_proj (j : Fin m) (g : Pair (2^f) →+ Reserve p k (2^f)) :
    (StrokeMicro.scans (.post j g)).map proj =
      pairTallies (tally (hammingReserve p k)) := by
  have h : (StrokeMicro.scans (.post j g)).map proj =
      (StrokeScript.axes p k).flatMap
        (fun a => [(false, tally (axisIndex p k a).val),
          (true, tally (axisIndex p k a).val)]) := by
    rw [StrokeMicro.scans, List.map_flatMap]
    exact List.flatMap_congr (fun a _ => posts_proj j g a)
  rw [h, pairTallies, ← script_tallies_eq p k, List.flatMap_map]
  rfl

/-! ## Main theorem -/

theorem scan_axes_main (p k f m : ℕ) (j : Fin m)
    (gp : Reserve p k (2^f) →+ Pair (2^f))
    (go : Pair (2^f) →+ Reserve p k (2^f)) :
    Poly pairTallies ∧
    (StrokeScript.axes p k).map (fun a => tally (axisIndex p k a).val) =
      widthTallies (tally (hammingReserve p k)) ∧
    (StrokeGatherFold.axesRank p k).map (fun a => tally (axisIndex p k a).val) =
      widthTallies (tally (hammingReserve p k)) ∧
    pairTallies (tally (hammingReserve p k)) =
      (List.finRange (hammingReserve p k)).flatMap
        (fun i => [(false, tally i.val), (true, tally i.val)]) ∧
    (StrokeMicro.scans (.pull j gp)).map proj =
      pairTallies (tally (hammingReserve p k)) ∧
    (StrokeMicro.scans (.post j go)).map proj =
      pairTallies (tally (hammingReserve p k)) :=
  ⟨pairTallies_poly, script_tallies_eq p k, rank_tallies_eq p k,
    pairTallies_tally p k, pull_scans_proj j gp, post_scans_proj j go⟩

#print axioms widthTallies_poly
#print axioms script_tallies_eq
#print axioms rank_tallies_eq
#print axioms pairTallies_poly
#print axioms pairTallies_tally
#print axioms pull_scans_proj
#print axioms post_scans_proj
#print axioms scan_axes_main

end AdaptiveTape.StrokeMinor.ScanAxes
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

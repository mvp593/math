/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBasicWire
import AdaptiveNativeStrokeUndoScans

/-!
# Reversing `BasicWire.RawIssue` lists with `undoScans42` (chapters 03–04)

On `(tally (2^f), List BasicWire.RawIssue)` the `Poly` wire
`backIssue` pushes, over every issue, the step that keeps its ticket
list (`g.calls` mapped by `BasicWire.ordinal width`) unchanged and
applies `StrokeUndoScans42.undoScans42` to its raw-scan list, then
reverses the outer list.  This is exactly the priced gate-control
expansion `Gate.back gs = gs.reverse.map Gate.undo`: reversing the
gate order, undoing each gate's scans (coefficient negation, in scan
order within a gate), and preserving each gate's ticket list (correct
since `Gate.calls_undo`).  Proved exact on the already-mapped list
`gs.map (fun g => (g.calls.map (BasicWire.ordinal width),
ScanRaw.rawScans g))` for an arbitrary gate list `gs`, all parameters
`p k f m` varying (nothing hardcoded), gate opcodes per
`StrokeFanWireSlim40.gateCode` via `BasicWire`.

No downstream/WalshVisit imports. Namespace
`AdaptiveTape.StrokeMinor.StrokeBackIssue44`. No
`sorry`/`admit`/extra axioms; axioms printed below.
-/

namespace AdaptiveTape.StrokeMinor.StrokeBackIssue44

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.AstraPivot
open AdaptiveTape.StrokeMinor.BasicWire
open AdaptiveTape.StrokeMinor.ScanRaw
open AdaptiveTape.StrokeMinor.StrokeUndoScans42

noncomputable section
set_option maxHeartbeats 540000
set_option synthInstance.maxSize 512

variable {p k f m : ℕ} [NeZero (2 ^ f)]

/-- One issue step: preserve the ticket list, apply `undoScans42` at the
carried modulus tally to the raw-scan list. -/
def backIssueStep (q : Tally × RawIssue) : RawIssue :=
  (q.2.1, undoScans42 (q.1, q.2.2))

theorem backIssueStep_tally (n : ℕ) (z : RawIssue) :
    backIssueStep (tally n, z) = (z.1, undoScans42 (tally n, z.2)) := rfl

/-- **`backIssueStep` is `Poly`**: ticket projection paired with
`undoScans42_poly` (`StrokeUndoScans42`, on `RingFields38.negFieldT`
tally leaves) applied to `(tally, raw list)`. -/
theorem backIssueStep_poly : Poly backIssueStep := by
  have htix : Poly (fun q : Tally × RawIssue => q.2.1) := by fun_prop
  have harg : Poly (fun q : Tally × RawIssue => (q.1, q.2.2)) := by fun_prop
  exact htix.pair (harg.compose undoScans42_poly)

/-- **`backIssue`: undo every issue's raw scans (tickets preserved),
then reverse the issue list** — the `Poly` gate-control expansion of
`Gate.back` on raw issues. -/
def backIssue (q : Tally × List RawIssue) : List RawIssue :=
  (polyPush backIssueStep q).reverse

/-- **`backIssue` is `Poly`**, uniformly in the modulus tally and the
issue list (all parameters vary): `Poly.push` of `backIssueStep_poly`
composed with `.rev`, as in `BackCode40.backCode_poly`. -/
theorem backIssue_poly : Poly backIssue :=
  (Poly.push default default backIssueStep_poly).rev

/-- One mapped gate, undone at its ticket list: `backIssueStep` on
`(g.calls.map (ordinal width), rawScans g)` is the same issue for
`Gate.undo g` (tickets preserved by `Gate.calls_undo`, scans by
`undoScans42_rawScans_undo`). -/
theorem backIssueStep_map_gate (width : ℕ) (g : Gate p k (2 ^ f) m) :
    backIssueStep (tally (2 ^ f),
        (g.calls.map (ordinal width), rawScans g)) =
      (g.undo.calls.map (ordinal width), rawScans g.undo) := by
  rw [backIssueStep_tally, undoScans42_rawScans_undo, Gate.calls_undo]

/-- **Main theorem**: `backIssue` on the issues already mapped from an
arbitrary gate list `gs` by
`fun g => (g.calls.map (BasicWire.ordinal width), ScanRaw.rawScans g)`
is exactly the same mapping applied to `Gate.back gs`. -/
theorem backIssue_map_eq (width : ℕ) (gs : List (Gate p k (2 ^ f) m)) :
    backIssue (tally (2 ^ f),
        gs.map (fun g => (g.calls.map (ordinal width), rawScans g))) =
      (Gate.back gs).map
        (fun g => (g.calls.map (ordinal width), rawScans g)) := by
  simp only [backIssue, Gate.back, List.map_reverse, polyPush, List.map_map,
    Function.comp_def]
  apply congrArg List.reverse
  apply List.map_congr_left
  intro g _
  exact backIssueStep_map_gate width g

/-- Corollary from the coded basic wire: for a list of simple gates,
`backIssue` applied to `polyPush basic` over the gate codes is the
mapping of `Gate.back gs`. -/
theorem backIssue_basic_list (width : ℕ) (gs : List (Gate p k (2 ^ f) m))
    (h : ∀ g ∈ gs, simple g) :
    backIssue (tally (2 ^ f),
        polyPush basic ((tally width, tally m),
          gs.map StrokeFanWireSlim40.gateCode)) =
      (Gate.back gs).map
        (fun g => (g.calls.map (ordinal width), rawScans g)) := by
  rw [basic_list width gs h]
  exact backIssue_map_eq width gs

#print axioms backIssueStep_poly
#print axioms backIssue_poly
#print axioms backIssueStep_map_gate
#print axioms backIssue_map_eq
#print axioms backIssue_basic_list

end
end AdaptiveTape.StrokeMinor.StrokeBackIssue44
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePrepareWire
import AdaptiveNativeStrokeBackIssue

/-!
# Restore (reverse) the exact raw issues of the pinned stroke prepare (chapters 03–04)

The `Poly` wire `restoreRaw`, on a context-and-preparation argument
`((width tally, m tally), (modulus tally, geometry), pinned)`, first runs
`Control.prepareRaw` — the exact raw-issue expansion of the coded
`StrokeScript.prepare` gate list for the pinned endpoint `e` (via
`PrepareWire.prepareRaw_eq`, gate opcodes per
`StrokeFanWireSlim40.gateCode`) — and then runs
`StrokeBackIssue44.backIssue` at the carried modulus tally, undoing each
issue's raw scans in place and reversing the issue list.

The composite is exact on the pinned endpoint: its output is precisely the
same raw-issue mapping applied to `Gate.back` of the `prepare` script code
(via `BackIssue.backIssue_map_eq`), for all parameters `p k f m width`
varying (nothing hardcoded; only the hypotheses actually used by
`prepareRaw_eq`, namely `2 < p` and `[Fact p.Prime]`).  This is the priced
gate-control expansion of the restore direction, on the *prepare* script
code itself (not on a compiled form).

No downstream imports. Namespace
`AdaptiveTape.StrokeMinor.StrokeRestoreRaw46`. No
`sorry`/`admit`/extra axioms; axioms printed below.
-/

namespace AdaptiveTape.StrokeMinor.StrokeRestoreRaw46

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.AstraPivot
open AdaptiveTape.StrokeMinor.BasicWire
open AdaptiveTape.StrokeMinor.ScanRaw
open AdaptiveTape.StrokeMinor.Control
open AdaptiveTape.StrokeMinor.StrokeBackIssue44
open AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.StrokeMinor.Align36

noncomputable section
set_option maxHeartbeats 780000
set_option synthInstance.maxSize 512

variable {p k m f : ℕ} [Fact p.Prime] {s : Bool}

/-- Restore argument: a basic context paired with a preparation argument,
exactly the input type of `Control.prepareRaw`. -/
abbrev RestoreArg := BasicWire.Context × PrepArg

/-- **Restore wire**: prepare the exact raw issues of the pinned stroke,
then run `backIssue` at the carried modulus tally (`q.2.1.1`),
undoing every issue's raw scans and reversing the issue list. -/
def restoreRaw (q : RestoreArg) : List BasicWire.RawIssue :=
  backIssue (q.2.1.1, prepareRaw q)

/-- **`restoreRaw` is `Poly`**, uniformly in the context, modulus tally,
geometry and pinned argument (all parameters vary): the modulus projection
paired with `Control.prepareRaw_poly`, composed with `backIssue_poly`. -/
theorem restoreRaw_poly : Poly restoreRaw := by
  have hproj : Poly (fun q : RestoreArg => q.2.1.1) := by fun_prop
  have harg : Poly (fun q : RestoreArg => (q.2.1.1, prepareRaw q)) :=
    hproj.pair prepareRaw_poly
  exact harg.compose backIssue_poly

/-- **Main theorem**: on the pinned endpoint `e` (with `2 < p`), `restoreRaw`
outputs exactly the raw-issue mapping
`fun g => (g.calls.map (ordinal width), rawScans g)`
applied to `Gate.back` of the actual `StrokeScript.prepare` code for
`selPin e`, `point e`, `cval`.  Proved by `Control.prepareRaw_eq` followed
by `StrokeBackIssue44.backIssue_map_eq`; the target is `Gate.back` on the
prepare script, not on any compiled form. -/
theorem restoreRaw_eq (hp : 2 < p) (width : ℕ)
    (e : Endpt k (Fact.out : p.Prime).pos s) :
    restoreRaw ((tally width, tally m), (tally (2 ^ f), geometry p k), pinned e) =
      (Gate.back (StrokeScript.prepare (m := m) (selPin e) (point e)
          (cval (p := p) (f := f)) (prime_unit hp f)).code).map
        (fun g => (g.calls.map (ordinal width), rawScans g)) := by
  unfold restoreRaw
  rw [prepareRaw_eq (m := m) hp width e]
  exact backIssue_map_eq width _

/-- Length form: the restored list has exactly as many issues as the
forward prepare code (reversal + per-gate undo preserves length). -/
theorem restoreRaw_length (hp : 2 < p) (width : ℕ)
    (e : Endpt k (Fact.out : p.Prime).pos s) :
    (restoreRaw ((tally width, tally m),
        (tally (2 ^ f), geometry p k), pinned e)).length =
      (StrokeScript.prepare (m := m) (selPin e) (point e)
          (cval (p := p) (f := f)) (prime_unit hp f)).code.length := by
  rw [restoreRaw_eq hp width e, List.length_map, Gate.back]
  simp

#print axioms restoreRaw_poly
#print axioms restoreRaw_eq
#print axioms restoreRaw_length

end
end AdaptiveTape.StrokeMinor.StrokeRestoreRaw46
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeInstallSimple
import AdaptiveNativeStrokeSingletonPull
import AdaptiveNativeStrokeBasicWire
import AdaptiveNativeStrokeScanAxes

/-! # Full singleton `RawIssue` wire: InstallSimple + SingletonPull + ScanAxes

Per chapters 03-04 of `intmult-handoff/completion-proof` (priced gate control
expansion), for arbitrary varying `p k f m width j side c v` (nothing
hardcoded), this file combines

* `StrokeInstallWireSlim44Simple.installSimple_eq_map_raw` (switch+install
  gates are `BasicWire.simple`; their `Poly` wire outputs exactly the mapped
  `BasicWire.RawIssue`s `(g.calls.map (ordinal width), rawScans g)`),
* `SingletonPullS42.singlePullWire_main` (the final pull gate, whose
  `gateCode` opcode is `6` by `StrokeFanWireSlim40.gateCode`, outputs exactly
  `rawScans (.pull j (readOut c v).toAddMonoidHom)` on the records over
  `StrokeGatherFold.axesRank p k`), and
* `ScanAxes.pull_scans_proj` (the pull scans projected to
  `(side, tally (axisIndex p k a).val)` are exactly the `Poly`
  `pairTallies` word of the tally width),

into one `Code.Poly` wire `singleIssue` producing the full list of
`BasicWire.RawIssue`s for
`StrokeSingleton.singletonGates j c side v (StrokeGatherFold.axesRank p k)`,
i.e. the mapped `RawIssue` list over `switchGates ++ installGates ++ [pull]`
(with the pull entry `((.pull j _).calls.map (ordinal width), rawScans pull) = ([], rawScans pull)`
since `Gate.calls` of `pull` is `[]`).

Input tuple (all components tally-encoded, per the task spec), in order:
`(tally width, tally m, tally (2^f), tally p, tally j.val, tally c.val,
  encLabel v, axisRecords, side)`
where `axisRecords = (StrokeGatherFold.axesRank p k).map (fun a =>
(tally (axisIndex p k a).val, tally a.1.val, encWord a.2))`
(the pull wire consumes the same records with `codedWord = encWord`).
The `side` component is last, matching InstallSimple's input shape.

Namespace `AdaptiveTape.StrokeMinor.StrokeSingleIssueS45` (unique, file-specific
suffix `S45`).  No new dependencies on other workers beyond the three named
upstream wires; no Walsh imports; gate opcode convention is
`StrokeFanWireSlim40.gateCode` throughout (via the imported wires).
No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.StrokeSingleIssueS45

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.StrokeMinor.EntryWire (encWord encLabel)

noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

variable {p k f m : ℕ} [Fact p.Prime]

/-! ## Unified physical input -/

/-- Unified input to the full singleton issue wire:
`((tally width, tally m),
   InstallSimpleInput.Common-ish records, side)` reorganised as
`(widthT, mT, nT, pT, jT, cT, encLabel v, axisRecords, side)`, fully nested:
`Tally × Tally × Tally × Tally × Tally × Tally × List (List Tally) ×
  List (Tally × Tally × List Tally) × Bool`. -/
abbrev SingleIssueInput :=
  Tally × Tally × Tally × Tally × Tally × Tally × List (List Tally) ×
    List (Tally × Tally × List Tally) × Bool

/-- Extract the InstallSimple input from the unified input:
`((widthT, mT), ((nT, pT, jT, encLabel v, axisRecords), side))`. -/
def toInstallInput (q : SingleIssueInput) :
    StrokeInstallWireSlim44Simple.InstallSimpleInput :=
  ((q.1, q.2.1), (((q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.2.1),
      q.2.2.2.2.2.2.2.1), q.2.2.2.2.2.2.2.2))

theorem toInstallInput_poly : Poly toInstallInput := by
  unfold toInstallInput
  fun_prop

/-- Extract the SingletonPull input from the unified input:
`((nT, pT, cT, jT, encLabel v), axisRecords)`. -/
def toPullInput (q : SingleIssueInput) : SingletonPullS42.SingleInput :=
  ((q.2.2.1, q.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.2.1),
    q.2.2.2.2.2.2.2.1)

theorem toPullInput_poly : Poly toPullInput := by
  unfold toPullInput
  fun_prop

/-! ## The composed wire -/

/-- **Full singleton issue wire**: `installSimple` output (switch+install
`RawIssue`s) followed by the single pull `RawIssue`
`([], singlePullWire …)`.  `Poly` by composition (`Easy.append`, `Poly.cons`)
of the two upstream `Poly` wires. -/
def singleIssue (q : SingleIssueInput) : List BasicWire.RawIssue :=
  StrokeInstallWireSlim44Simple.installSimple (toInstallInput q) ++
    [([], SingletonPullS42.singlePullWire (toPullInput q))]

theorem singleIssue_poly : Poly singleIssue := by
  have hinst : Poly (fun q : SingleIssueInput =>
      StrokeInstallWireSlim44Simple.installSimple (toInstallInput q)) :=
    toInstallInput_poly.compose StrokeInstallWireSlim44Simple.installSimple_poly
  have hpull : Poly (fun q : SingleIssueInput =>
      [(([] : List (Tally × Tally)), SingletonPullS42.singlePullWire (toPullInput q))]) := by
    have h1 : Poly (fun q : SingleIssueInput =>
        ((([] : List (Tally × Tally)), SingletonPullS42.singlePullWire (toPullInput q)) :
          BasicWire.RawIssue)) :=
      (Easy.const ([] : List (Tally × Tally))).poly.pair
        (toPullInput_poly.compose SingletonPullS42.singlePullWire_poly)
    exact (h1.pair (Easy.const ([] : List BasicWire.RawIssue)).poly).compose Poly.cons
  unfold singleIssue
  exact (hinst.pair hpull).compose Easy.append.poly

/-! ## Exactness -/

/-- The actual unified input at `width, j, side, c, v` over the rank axes.
Component order: `(tally width, tally m, tally (2^f), tally p, tally j.val,
tally c.val, encLabel v, axisRecords, side)`. -/
def actualInput (width : ℕ) (j : Fin m) (side : Bool) (c : ZMod (2 ^ f))
    (v : Lbl p k) : SingleIssueInput :=
  (tally width, tally m, tally (2 ^ f), tally p, tally j.val, tally c.val,
    encLabel v,
    (StrokeGatherFold.axesRank p k).map (fun a =>
      (tally (axisIndex p k a).val, tally a.1.val, encWord a.2)),
    side)

/-- **Main theorem**: `singleIssue` is `Poly`, and on the actual unified
input `(tally width, tally m, tally (2^f), tally p, tally c.val↦j.val order
above, encLabel v, axisRecords over axesRank, side)` it outputs exactly the
mapped `BasicWire.RawIssue` list of the full
`StrokeSingleton.singletonGates j c side v (axesRank p k)`:
`(singletonGates j c side v axes).map (fun g =>
  (g.calls.map (BasicWire.ordinal width), ScanRaw.rawScans g))`.
The pull entry is `([], rawScans (.pull j (readOut c v).toAddMonoidHom))`
as `Gate.calls (.pull _ _) = []`.  Also the ScanAxes projection identity
holds: the pull scans projected by `ScanAxes.proj` equal `pairTallies`. -/
theorem singleIssue_main (width : ℕ) (j : Fin m) (side : Bool)
    (c : ZMod (2 ^ f)) (v : Lbl p k) :
    Poly singleIssue ∧
    singleIssue (actualInput width j side c v) =
      (StrokeSingleton.singletonGates (p := p) (k := k) (n := 2 ^ f) (m := m)
          j c side v (StrokeGatherFold.axesRank p k)).map
        (fun g => (g.calls.map (BasicWire.ordinal width), ScanRaw.rawScans g)) ∧
    (StrokeMicro.scans (.pull j (readOut c v).toAddMonoidHom)).map ScanAxes.proj =
      ScanAxes.pairTallies (tally (OAI.Computability.NearSquareRoot.Interchange.hammingReserve p k)) := by
  refine ⟨singleIssue_poly, ?_, ScanAxes.pull_scans_proj j _⟩
  -- Unfold the composed wire on the actual input.
  unfold singleIssue actualInput
  -- InstallSimple part: exact mapped list for switch+install gates.
  have hinst := StrokeInstallWireSlim44Simple.installSimple_eq_map_raw
    (p := p) (k := k) (f := f) (m := m) width j side v
    (StrokeGatherFold.axesRank p k)
  -- Pull part: exact rawScans of the final pull gate.
  have hpull := (SingletonPullS42.singlePullWire_main (p := p) (k := k) (f := f) (m := m)
    c v j).2
  -- The pull records in singlePullWire use `codedWord`; the unified input
  -- uses `encWord`, and `codedWord = encWord` definitionally (`rfl`-lemma).
  have hrec : (StrokeGatherFold.axesRank p k).map SingletonPullS42.recOf =
      (StrokeGatherFold.axesRank p k).map (fun a =>
        (tally (axisIndex p k a).val, tally a.1.val, encWord a.2)) := by
    apply List.map_congr_left
    intro a _
    unfold SingletonPullS42.recOf
    rw [AdaptiveTape.StrokeMinor.WordDistanceSlim38.codedWord_eq_encWord]
  rw [hrec] at hpull
  -- Now assemble: toInstallInput/toPullInput on actualInput reduce to the
  -- upstream actual inputs (by `rfl`-projection arithmetic).
  have htoI : toInstallInput (actualInput width j side c v) =
      ((tally width, tally m),
        (((tally (2 ^ f), tally p, tally j.val, encLabel v),
          (StrokeGatherFold.axesRank p k).map (fun a =>
            (tally (axisIndex p k a).val, tally a.1.val, encWord a.2))), side)) := rfl
  have htoP : toPullInput (actualInput width j side c v) =
      ((tally (2 ^ f), tally p, tally c.val, tally j.val, encLabel v),
        (StrokeGatherFold.axesRank p k).map (fun a =>
          (tally (axisIndex p k a).val, tally a.1.val, encWord a.2))) := rfl
  rw [show toInstallInput (tally width, tally m, tally (2 ^ f), tally p, tally j.val,
        tally c.val, encLabel v,
        (StrokeGatherFold.axesRank p k).map (fun a =>
          (tally (axisIndex p k a).val, tally a.1.val, encWord a.2)), side) =
      ((tally width, tally m),
        (((tally (2 ^ f), tally p, tally j.val, encLabel v),
          (StrokeGatherFold.axesRank p k).map (fun a =>
            (tally (axisIndex p k a).val, tally a.1.val, encWord a.2))), side)) from rfl,
    show toPullInput (tally width, tally m, tally (2 ^ f), tally p, tally j.val,
        tally c.val, encLabel v,
        (StrokeGatherFold.axesRank p k).map (fun a =>
          (tally (axisIndex p k a).val, tally a.1.val, encWord a.2)), side) =
      ((tally (2 ^ f), tally p, tally c.val, tally j.val, encLabel v),
        (StrokeGatherFold.axesRank p k).map (fun a =>
          (tally (axisIndex p k a).val, tally a.1.val, encWord a.2))) from rfl,
    hinst, hpull]
  -- The singleton gate list splits as switch ++ install ++ [pull], and the
  -- pull entry's calls are `[]`.
  have hmap2 : ((StrokeSingleton.switchGates (p := p) (k := k) (n := 2 ^ f) (m := m) j side ++
        StrokeSingleton.installGates (p := p) (k := k) (n := 2 ^ f) (m := m) j (mark v) (StrokeGatherFold.axesRank p k)).map
        (fun g => (g.calls.map (BasicWire.ordinal width), ScanRaw.rawScans g)) ++
      [(([] : List (Tally × Tally)), ScanRaw.rawScans (Gate.pull j (readOut c v).toAddMonoidHom : Gate p k (2 ^ f) m))]) =
    ((StrokeSingleton.switchGates (p := p) (k := k) (n := 2 ^ f) (m := m) j side ++
        StrokeSingleton.installGates (p := p) (k := k) (n := 2 ^ f) (m := m) j (mark v) (StrokeGatherFold.axesRank p k) ++
        (List.singleton (Gate.pull j (readOut c v).toAddMonoidHom : Gate p k (2 ^ f) m))).map
        (fun g => (g.calls.map (BasicWire.ordinal width), ScanRaw.rawScans g))) := by
    rw [List.map_append, List.map_append]
    congr 1
    simp [Gate.calls]
  exact hmap2

#print axioms toInstallInput_poly
#print axioms toPullInput_poly
#print axioms singleIssue_poly
#print axioms singleIssue_main

end
end AdaptiveTape.StrokeMinor.StrokeSingleIssueS45
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

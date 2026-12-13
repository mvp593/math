/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFirstControl
import AdaptiveNativeStrokePrepCode

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open AstraPivot NativeSite.AstraMint EntryWire VisitKeysSlim35 PrepareOrder35
noncomputable section
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 512
variable {p k f m : ℕ} [Fact p.Prime]

def firstMove : Lbl p k ⊕ Endpt k (Fact.out : p.Prime).pos false → Op p k m :=
  Sum.elim (fun _ => .idle) (fun e => .prepare e)

theorem firstCode_compile (hp : 2 < p) (d : Lbl p k ⊕ Endpt k (Fact.out : p.Prime).pos false) :
    firstCode (m := m) (f := f) hp d = (StrokeScript.compile hp f (firstMove (m := m) d)).code := by
  cases d with
  | inl v => rfl
  | inr e => exact (StrokePrep43.prepare_code43 hp e).symm

/-- The actual first-route scripts, with the retained-label idle rows included. -/
theorem firstCompiled (hp : 2 < p) (hk : 1 ≤ k) :
    ∃ rs : List (Key k (Fact.out : p.Prime).pos), rs.Perm Finset.univ.toList ∧
      packetKeys (core p k) = rs.map Incidence.key ∧ (prepList rs).Perm Finset.univ.toList ∧
      firstControl (tally m,tally (2^f),core p k) = (prepList rs).map (fun d =>
        (tally (labelIndex p k (prepareSrc hammingRectangle d)).val,
          (StrokeScript.compile hp f (firstMove (m := m) d)).code.map (fun g =>
            (g.calls.map (BasicWire.ordinal (hammingReserve p k)),ScanRaw.rawScans g)))) := by
  simpa only [firstCode_compile] using firstControl_exact (m := m) (f := f) hp hk

#print axioms firstCompiled
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

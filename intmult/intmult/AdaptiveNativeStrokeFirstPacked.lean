/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFirstCompiled
import AdaptiveNativeStrokeHeaderBank

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open AstraPivot NativeSite.AstraMint StrokeMicro StrokeLocalKeys EntryWire VisitKeysSlim35 PrepareOrder35
noncomputable section
set_option maxHeartbeats 730000
set_option synthInstance.maxSize 512

def packed (g : PlanInput → Shape.BankCode ScanRaw.Raw) (q : PlanInput) :=
  Shape.packBank ((q.2.1,q.2.2.2.2.2.1,q.1),g q)

theorem packed_poly {g : PlanInput → Shape.BankCode ScanRaw.Raw} (hg : Poly g) :
    Poly (packed g) := by
  have h : Easy (fun q : PlanInput => (q.2.1,q.2.2.2.2.2.1,q.1)) := by fun_prop
  exact (h.poly.pair hg).compose Shape.packBank_poly

variable {p k f m : ℕ} [Fact p.Prime]

theorem firstPacked (hp : 2 < p) (hk : 1 ≤ k) :
    ∃ rs : List (Key k (Fact.out : p.Prime).pos), rs.Perm Finset.univ.toList ∧
      packetKeys (core p k) = rs.map Incidence.key ∧ (prepList rs).Perm Finset.univ.toList ∧
      packed firstControl (tally m,tally (2^f),core p k) = (prepList rs).map (fun d =>
        (tally (labelIndex p k (prepareSrc hammingRectangle d)).val,
          (StrokeScript.compile hp f (firstMove (m := m) d)).code.map (fun g =>
            (g.calls.map (BasicWire.ordinal (hammingReserve p k)),
              ((scans g).map inverseField).map Shape.encode)))) := by
  obtain ⟨rs,h₁,h₂,h₃,h₄⟩ := firstCompiled (m := m) (f := f) hp hk
  refine ⟨rs,h₁,h₂,h₃,?_⟩
  unfold packed
  rw [h₄]
  simp only [List.map_map]
  exact Shape.packBank_eq (prepList rs)
    (fun d => tally (labelIndex p k (prepareSrc hammingRectangle d)).val)
    (fun d => (StrokeScript.compile hp f (firstMove (m := m) d)).code)
    (fun g => g.calls.map (BasicWire.ordinal (hammingReserve p k))) scans

#print axioms packed_poly
#print axioms firstPacked
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeEntryWire
import AdaptiveNativeStrokeMatrixWire
import AdaptiveNativeAstraPivotPosition

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange AstraPivot
open EntryWire MatrixWireSlim30 GetWire28
noncomputable section
set_option maxHeartbeats 650000

abbrev LabelFeed := Tally × List (List (List Tally))

def matrixHeader (q : LabelFeed) := (q.1,ruler q.2,matWire entryWire q)

theorem matrixHeader_poly : Poly matrixHeader :=
  Easy.fst.poly.pair ((Easy.ruler Easy.snd).poly.pair (matWire_poly entryWire_poly))

def labelFeed (p k : ℕ) : LabelFeed :=
  (tally p,List.ofFn fun i => encLabel ((labelIndex p k).symm i))

def physicalMatrix (p k : ℕ) [Fact p.Prime] :=
  (hammingLabelMatrix p (2^k)).submatrix (labelIndex p k).symm (labelIndex p k).symm

theorem matrixHeader_eq (p k : ℕ) [Fact p.Prime] :
    matrixHeader (labelFeed p k) =
      (tally p,tally (Fintype.card (Lbl p k)),encodeMatZMod (physicalMatrix p k)) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [matrixHeader,labelFeed,ruler,List.map_ofFn,Function.comp_def,List.ofFn_const,tally]
  · exact matWire_encodeMatZMod (f := entryWire) (tally p)
      (fun i => encLabel ((labelIndex p k).symm i)) (physicalMatrix p k)
      (fun i j => (entryWire_tally ((labelIndex p k).symm i) ((labelIndex p k).symm j)).1)

#print axioms matrixHeader_poly
#print axioms matrixHeader_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

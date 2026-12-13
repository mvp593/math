/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeRunWire
import AdaptiveNativeStrokeHammingWire
import AdaptiveNativeStrokeRankWire

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange AstraPivot
open RankWire30 SizeMass
noncomputable section
set_option maxHeartbeats 800000

def selected (q : LabelFeed) := compute (matrixHeader q)

theorem selected_poly : Poly selected := matrixHeader_poly.compose compute_poly

variable (p k : ℕ) [Fact p.Prime]

theorem selected_eq : selected (labelFeed p k) = encode (run (physicalMatrix p k)).2 := by
  rw [selected,matrixHeader_eq]
  exact compute_eq (physicalMatrix p k)

theorem selected_row (i : H p k) :
    rowLookup (selected (labelFeed p k),tally i.val) = tally (labelIndex p k ((AstraPivot.select p k).row i)).val := by
  rw [selected_eq]
  exact rowLookup_indexed30 (hammingLabelMatrix p (2^k)) (labelIndex p k) i

theorem selected_col (i : H p k) :
    colLookup (selected (labelFeed p k),tally i.val) = tally (labelIndex p k ((AstraPivot.select p k).col i)).val := by
  rw [selected_eq]
  exact colLookup_indexed30 (hammingLabelMatrix p (2^k)) (labelIndex p k) i

theorem selected_middle (i j : H p k) :
    midLookup (selected (labelFeed p k),tally i.val,tally j.val) = tally ((AstraPivot.select p k).middle i j).val := by
  rw [selected_eq]
  exact midLookup_indexed30 (hammingLabelMatrix p (2^k)) (labelIndex p k) i j

#print axioms selected_poly
#print axioms selected_row
#print axioms selected_col
#print axioms selected_middle
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeLabelFeed
import AdaptiveNativeStrokeLabelPack
import AdaptiveNativeStrokeSelectedWire

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange AstraPivot
open LabelPack30 RankWire30
noncomputable section
set_option maxHeartbeats 650000

/-- Input consists only of five unary geometry fields. Neither the
label order nor the certificate is supplied. -/
def compact (q : Geometry) := selected (feed wordsT q)

theorem compact_poly : Poly compact := (feed_poly wordsT_poly).compose selected_poly

variable (p k : ℕ) [Fact p.Prime]

theorem compact_eq : compact (geometry p k) = selected (labelFeed p k) :=
  congrArg selected (feed_eq wordsT_tally p k)

theorem compact_rank : (compact (geometry p k)).1.length = (hammingLabelMatrix p (2^k)).rank := by
  rw [compact_eq,selected_eq]
  simp only [SizeMass.encode,List.length_ofFn]
  exact run30_height_eq (hammingLabelMatrix p (2^k)) (labelIndex p k)

theorem compact_row (i : H p k) :
    rowLookup (compact (geometry p k),tally i.val) = tally (labelIndex p k ((AstraPivot.select p k).row i)).val :=
  by rw [compact_eq,selected_row]

theorem compact_col (i : H p k) :
    colLookup (compact (geometry p k),tally i.val) = tally (labelIndex p k ((AstraPivot.select p k).col i)).val :=
  by rw [compact_eq,selected_col]

theorem compact_middle (i j : H p k) :
    midLookup (compact (geometry p k),tally i.val,tally j.val) = tally ((AstraPivot.select p k).middle i j).val :=
  by rw [compact_eq,selected_middle]

#print axioms compact_poly
#print axioms compact_rank
#print axioms compact_row
#print axioms compact_col
#print axioms compact_middle
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

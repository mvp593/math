/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLabelHeaders
import AdaptiveNativeLabelLengths

namespace AdaptiveTape.NativeLabelWire
open NativeStrideGather NativePaddedRead NativeRetarget NativeLabelControls
variable {cutoff parameter : ℕ}

theorem marks_retarget (j : StrideStage cutoff parameter) :
    marks (strideLabels (retarget j)) = marks (strideLabels j) := by
  rw [marks_eq_of_uniform _ (strideLabels_record_length _) (strideLabels_label_length _),
    marks_eq_of_uniform (strideLabels j) (strideLabels_record_length _) (strideLabels_label_length _),
    strideLabels_map_fst,strideLabels_map_fst,strideLabels_length,strideLabels_length]
  rfl

theorem bits_retarget_length (j : StrideStage cutoff parameter) :
    (bits (strideLabels (retarget j))).length = (bits (strideLabels j)).length := by
  rw [bits_strideLabels_length,bits_strideLabels_length,strideLabels_length,strideLabels_length]
  rfl

#print axioms marks_retarget
#print axioms bits_retarget_length
end AdaptiveTape.NativeLabelWire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

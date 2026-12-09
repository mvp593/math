/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.RouteI.ShiftedContourDefs

@[expose] public section

namespace CatalanMeasure.GenD.Signed.RouteI.ShiftedContour

open Set Finset Real
open IntervalNodesData HCirc

/-! Kernel-checked unit-circle certificate, chunked into 256-cell blocks so that
no single Lean process holds the full 512-cell proof term (RAM). Each block is a
`decide +kernel` on the integer-clearing predicate `checkUnitInt`. -/

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem unitIntBlock0 : (List.range' 0 256).all checkUnitInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem unitIntBlock1 : (List.range' 256 256).all checkUnitInt = true := by
  decide +kernel

theorem unitInt_all {i : ℕ} (hi : i < 512) : checkUnitInt i = true := by
  have key : ∀ (a n : ℕ), (List.range' a n).all checkUnitInt = true →
      i ∈ List.range' a n → checkUnitInt i = true :=
    fun a n h mem => List.all_eq_true.mp h i mem
  by_cases h0 : i < 256
  · exact key 0 256 unitIntBlock0 (List.mem_range'.mpr ⟨i - 0, by omega, by omega⟩)
  · exact key 256 256 unitIntBlock1 (List.mem_range'.mpr ⟨i - 256, by omega, by omega⟩)

end CatalanMeasure.GenD.Signed.RouteI.ShiftedContour
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

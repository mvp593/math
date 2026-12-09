/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.RouteI.ShiftedContourDefs

@[expose] public section

namespace CatalanMeasure.GenD.Signed.RouteI.ShiftedContour

open Set Finset Real
open IntervalNodesData HCirc

/-! Kernel-checked circle certificate, chunked into 512-cell blocks so that no
single Lean process holds the full 2048-cell proof term (RAM). Each block is a
`decide +kernel` on the integer-clearing predicate `checkCellInt`. -/

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock0 : (List.range' 0 512).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock1 : (List.range' 512 512).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock2 : (List.range' 1024 512).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock3 : (List.range' 1536 512).all checkCellInt = true := by
  decide +kernel

theorem cellInt_all {i : ℕ} (hi : i < 2048) : checkCellInt i = true := by
  have key : ∀ (a n : ℕ), (List.range' a n).all checkCellInt = true →
      i ∈ List.range' a n → checkCellInt i = true :=
    fun a n h mem => List.all_eq_true.mp h i mem
  by_cases h0 : i < 512
  · exact key 0 512 cellIntBlock0 (List.mem_range'.mpr ⟨i - 0, by omega, by omega⟩)
  · by_cases h1 : i < 1024
    · exact key 512 512 cellIntBlock1 (List.mem_range'.mpr ⟨i - 512, by omega, by omega⟩)
    · by_cases h2 : i < 1536
      · exact key 1024 512 cellIntBlock2 (List.mem_range'.mpr ⟨i - 1024, by omega, by omega⟩)
      · exact key 1536 512 cellIntBlock3 (List.mem_range'.mpr ⟨i - 1536, by omega, by omega⟩)

end CatalanMeasure.GenD.Signed.RouteI.ShiftedContour
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

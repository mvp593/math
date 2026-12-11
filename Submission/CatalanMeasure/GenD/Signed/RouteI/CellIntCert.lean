/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.RouteI.ShiftedContourDefs

@[expose] public section

namespace CatalanMeasure.GenD.Signed.RouteI.ShiftedContour

open Set Finset Real
open IntervalNodesData HCirc

/-! Kernel-checked circle certificate at K=8192 cells, chunked into 512-cell blocks. -/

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

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock4 : (List.range' 2048 512).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock5 : (List.range' 2560 512).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock6 : (List.range' 3072 512).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock7 : (List.range' 3584 512).all checkCellInt = true := by
  decide +kernel

theorem cellInt_all {i : ℕ} (hi : i < 4096) : checkCellInt i = true := by
  have key : ∀ (a n : ℕ), (List.range' a n).all checkCellInt = true →
      i ∈ List.range' a n → checkCellInt i = true :=
    fun a n h mem => List.all_eq_true.mp h i mem
  by_cases h0 : i < 512
  · exact key 0 512 cellIntBlock0 (List.mem_range'.mpr ⟨i - 0, by omega, by omega⟩)
  · by_cases h1 : i < 1024
    · exact key 512 512 cellIntBlock1 (List.mem_range'.mpr ⟨i - 512, by omega, by omega⟩)
    · by_cases h2 : i < 1536
      · exact key 1024 512 cellIntBlock2 (List.mem_range'.mpr ⟨i - 1024, by omega, by omega⟩)
      · by_cases h3 : i < 2048
        · exact key 1536 512 cellIntBlock3 (List.mem_range'.mpr ⟨i - 1536, by omega, by omega⟩)
        · by_cases h4 : i < 2560
          · exact key 2048 512 cellIntBlock4 (List.mem_range'.mpr ⟨i - 2048, by omega, by omega⟩)
          · by_cases h5 : i < 3072
            · exact key 2560 512 cellIntBlock5 (List.mem_range'.mpr ⟨i - 2560, by omega, by omega⟩)
            · by_cases h6 : i < 3584
              · exact key 3072 512 cellIntBlock6 (List.mem_range'.mpr ⟨i - 3072, by omega, by omega⟩)
              · exact key 3584 512 cellIntBlock7 (List.mem_range'.mpr ⟨i - 3584, by omega, by omega⟩)

end CatalanMeasure.GenD.Signed.RouteI.ShiftedContour
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

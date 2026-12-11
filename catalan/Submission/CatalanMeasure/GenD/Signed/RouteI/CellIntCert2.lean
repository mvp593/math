/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.RouteI.CellIntCert

@[expose] public section

namespace CatalanMeasure.GenD.Signed.RouteI.ShiftedContour

open Set Finset Real
open IntervalNodesData HCirc

/-! Kernel-checked circle certificate second half, cells 4096-8191. -/

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock8 : (List.range' 4096 512).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock9 : (List.range' 4608 512).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock10 : (List.range' 5120 512).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock11 : (List.range' 5632 512).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock12 : (List.range' 6144 512).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock13 : (List.range' 6656 512).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock14 : (List.range' 7168 512).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock15 : (List.range' 7680 512).all checkCellInt = true := by
  decide +kernel

theorem cellInt_all8192 {i : ℕ} (hi : i < 8192) : checkCellInt i = true := by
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
              · by_cases h7 : i < 4096
                · exact key 3584 512 cellIntBlock7 (List.mem_range'.mpr ⟨i - 3584, by omega, by omega⟩)
                · by_cases h8 : i < 4608
                  · exact key 4096 512 cellIntBlock8 (List.mem_range'.mpr ⟨i - 4096, by omega, by omega⟩)
                  · by_cases h9 : i < 5120
                    · exact key 4608 512 cellIntBlock9 (List.mem_range'.mpr ⟨i - 4608, by omega, by omega⟩)
                    · by_cases h10 : i < 5632
                      · exact key 5120 512 cellIntBlock10 (List.mem_range'.mpr ⟨i - 5120, by omega, by omega⟩)
                      · by_cases h11 : i < 6144
                        · exact key 5632 512 cellIntBlock11 (List.mem_range'.mpr ⟨i - 5632, by omega, by omega⟩)
                        · by_cases h12 : i < 6656
                          · exact key 6144 512 cellIntBlock12 (List.mem_range'.mpr ⟨i - 6144, by omega, by omega⟩)
                          · by_cases h13 : i < 7168
                            · exact key 6656 512 cellIntBlock13 (List.mem_range'.mpr ⟨i - 6656, by omega, by omega⟩)
                            · by_cases h14 : i < 7680
                              · exact key 7168 512 cellIntBlock14 (List.mem_range'.mpr ⟨i - 7168, by omega, by omega⟩)
                              · exact key 7680 512 cellIntBlock15 (List.mem_range'.mpr ⟨i - 7680, by omega, by omega⟩)

end CatalanMeasure.GenD.Signed.RouteI.ShiftedContour
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

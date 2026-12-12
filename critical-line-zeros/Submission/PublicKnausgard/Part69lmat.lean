/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part69m0
import Submission.PublicKnausgard.Part69m1
import Submission.PublicKnausgard.Part69m2
import Submission.PublicKnausgard.Part69m3
import Submission.PublicKnausgard.Part69m4
import Submission.PublicKnausgard.Part69m5
import Submission.PublicKnausgard.Part69m6
import Submission.PublicKnausgard.Part69m7
import Submission.PublicKnausgard.Part69m8
import Submission.PublicKnausgard.Part69m9
import Submission.PublicKnausgard.Part69m10
import Submission.PublicKnausgard.Part69m11
import Submission.PublicKnausgard.Part69m12
import Submission.PublicKnausgard.Part69m13
import Submission.PublicKnausgard.Part69m14
import Submission.PublicKnausgard.Part69m15
import Submission.PublicKnausgard.Part69det
import Submission.PublicKnausgard.Part69core
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
namespace Distinct67.WPF
open Finset

/-- 16-row analogue of `MT.lmat_entry`: Delta of the `t`-th monomial taper on the kernel
of coordinate `a`, for `t < 16`. -/
theorem lmat16_entry (t : ℕ) (ht : t < 16) (a : ℕ) (ha : a < 249) :
    Delta (Raw.tap t) (1 / 2) 1 (MT.PP.keyKern (kd (MT.cd a))) =
      (((LN16tab.getD t []).getD a 0 : ℤ) : ℝ) / QL16 := by
  rw [MT.keyKern_cd a ha, Delta_smul, MT.Delta_dsem]
  interval_cases t
  · -- t = 0
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE0)
    rw [MT.cv_len a ha] at hent
    have hl := lrow16_0 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE0).getD y (0, 0)) = NUM16r0.getD y 0 := by
      intro y hy; simp [numRowE0, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM16r0.getD y 0 : ℤ) : ℝ) * QL16 =
      (((LN16tab.getD 0 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL16) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 0) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM16r0.getD y 0 : ℤ) : ℝ) / DL16 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 0 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (0 + 1) : ℚ) : ℝ) =
          ((NUM16r0.getD y 0 : ℤ) : ℝ) / DL16 := by
        by_cases hy45 : y < 45
        · have h := chkDir0 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast0 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL16 := by exact_mod_cast (show 0 < QL16 by decide)
    have hDL : (0 : ℝ) < DL16 := by exact_mod_cast (show 0 < DL16 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 1
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE1)
    rw [MT.cv_len a ha] at hent
    have hl := lrow16_1 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE1).getD y (0, 0)) = NUM16r1.getD y 0 := by
      intro y hy; simp [numRowE1, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM16r1.getD y 0 : ℤ) : ℝ) * QL16 =
      (((LN16tab.getD 1 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL16) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 1) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM16r1.getD y 0 : ℤ) : ℝ) / DL16 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 1 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (1 + 1) : ℚ) : ℝ) =
          ((NUM16r1.getD y 0 : ℤ) : ℝ) / DL16 := by
        by_cases hy45 : y < 45
        · have h := chkDir1 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast1 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL16 := by exact_mod_cast (show 0 < QL16 by decide)
    have hDL : (0 : ℝ) < DL16 := by exact_mod_cast (show 0 < DL16 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 2
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE2)
    rw [MT.cv_len a ha] at hent
    have hl := lrow16_2 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE2).getD y (0, 0)) = NUM16r2.getD y 0 := by
      intro y hy; simp [numRowE2, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM16r2.getD y 0 : ℤ) : ℝ) * QL16 =
      (((LN16tab.getD 2 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL16) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 2) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM16r2.getD y 0 : ℤ) : ℝ) / DL16 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 2 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (2 + 1) : ℚ) : ℝ) =
          ((NUM16r2.getD y 0 : ℤ) : ℝ) / DL16 := by
        by_cases hy45 : y < 45
        · have h := chkDir2 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast2 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL16 := by exact_mod_cast (show 0 < QL16 by decide)
    have hDL : (0 : ℝ) < DL16 := by exact_mod_cast (show 0 < DL16 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 3
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE3)
    rw [MT.cv_len a ha] at hent
    have hl := lrow16_3 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE3).getD y (0, 0)) = NUM16r3.getD y 0 := by
      intro y hy; simp [numRowE3, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM16r3.getD y 0 : ℤ) : ℝ) * QL16 =
      (((LN16tab.getD 3 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL16) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 3) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM16r3.getD y 0 : ℤ) : ℝ) / DL16 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 3 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (3 + 1) : ℚ) : ℝ) =
          ((NUM16r3.getD y 0 : ℤ) : ℝ) / DL16 := by
        by_cases hy45 : y < 45
        · have h := chkDir3 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast3 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL16 := by exact_mod_cast (show 0 < QL16 by decide)
    have hDL : (0 : ℝ) < DL16 := by exact_mod_cast (show 0 < DL16 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 4
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE4)
    rw [MT.cv_len a ha] at hent
    have hl := lrow16_4 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE4).getD y (0, 0)) = NUM16r4.getD y 0 := by
      intro y hy; simp [numRowE4, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM16r4.getD y 0 : ℤ) : ℝ) * QL16 =
      (((LN16tab.getD 4 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL16) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 4) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM16r4.getD y 0 : ℤ) : ℝ) / DL16 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 4 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (4 + 1) : ℚ) : ℝ) =
          ((NUM16r4.getD y 0 : ℤ) : ℝ) / DL16 := by
        by_cases hy45 : y < 45
        · have h := chkDir4 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast4 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL16 := by exact_mod_cast (show 0 < QL16 by decide)
    have hDL : (0 : ℝ) < DL16 := by exact_mod_cast (show 0 < DL16 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 5
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE5)
    rw [MT.cv_len a ha] at hent
    have hl := lrow16_5 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE5).getD y (0, 0)) = NUM16r5.getD y 0 := by
      intro y hy; simp [numRowE5, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM16r5.getD y 0 : ℤ) : ℝ) * QL16 =
      (((LN16tab.getD 5 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL16) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 5) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM16r5.getD y 0 : ℤ) : ℝ) / DL16 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 5 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (5 + 1) : ℚ) : ℝ) =
          ((NUM16r5.getD y 0 : ℤ) : ℝ) / DL16 := by
        by_cases hy45 : y < 45
        · have h := chkDir5 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast5 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL16 := by exact_mod_cast (show 0 < QL16 by decide)
    have hDL : (0 : ℝ) < DL16 := by exact_mod_cast (show 0 < DL16 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 6
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE6)
    rw [MT.cv_len a ha] at hent
    have hl := lrow16_6 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE6).getD y (0, 0)) = NUM16r6.getD y 0 := by
      intro y hy; simp [numRowE6, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM16r6.getD y 0 : ℤ) : ℝ) * QL16 =
      (((LN16tab.getD 6 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL16) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 6) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM16r6.getD y 0 : ℤ) : ℝ) / DL16 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 6 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (6 + 1) : ℚ) : ℝ) =
          ((NUM16r6.getD y 0 : ℤ) : ℝ) / DL16 := by
        by_cases hy45 : y < 45
        · have h := chkDir6 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast6 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL16 := by exact_mod_cast (show 0 < QL16 by decide)
    have hDL : (0 : ℝ) < DL16 := by exact_mod_cast (show 0 < DL16 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 7
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE7)
    rw [MT.cv_len a ha] at hent
    have hl := lrow16_7 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE7).getD y (0, 0)) = NUM16r7.getD y 0 := by
      intro y hy; simp [numRowE7, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM16r7.getD y 0 : ℤ) : ℝ) * QL16 =
      (((LN16tab.getD 7 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL16) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 7) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM16r7.getD y 0 : ℤ) : ℝ) / DL16 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 7 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (7 + 1) : ℚ) : ℝ) =
          ((NUM16r7.getD y 0 : ℤ) : ℝ) / DL16 := by
        by_cases hy45 : y < 45
        · have h := chkDir7 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast7 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL16 := by exact_mod_cast (show 0 < QL16 by decide)
    have hDL : (0 : ℝ) < DL16 := by exact_mod_cast (show 0 < DL16 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 8
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE8)
    rw [MT.cv_len a ha] at hent
    have hl := lrow16_8 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE8).getD y (0, 0)) = NUM16r8.getD y 0 := by
      intro y hy; simp [numRowE8, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM16r8.getD y 0 : ℤ) : ℝ) * QL16 =
      (((LN16tab.getD 8 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL16) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 8) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM16r8.getD y 0 : ℤ) : ℝ) / DL16 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 8 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (8 + 1) : ℚ) : ℝ) =
          ((NUM16r8.getD y 0 : ℤ) : ℝ) / DL16 := by
        by_cases hy45 : y < 45
        · have h := chkDir8 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast8 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL16 := by exact_mod_cast (show 0 < QL16 by decide)
    have hDL : (0 : ℝ) < DL16 := by exact_mod_cast (show 0 < DL16 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 9
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE9)
    rw [MT.cv_len a ha] at hent
    have hl := lrow16_9 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE9).getD y (0, 0)) = NUM16r9.getD y 0 := by
      intro y hy; simp [numRowE9, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM16r9.getD y 0 : ℤ) : ℝ) * QL16 =
      (((LN16tab.getD 9 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL16) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 9) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM16r9.getD y 0 : ℤ) : ℝ) / DL16 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 9 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (9 + 1) : ℚ) : ℝ) =
          ((NUM16r9.getD y 0 : ℤ) : ℝ) / DL16 := by
        by_cases hy45 : y < 45
        · have h := chkDir9 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast9 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL16 := by exact_mod_cast (show 0 < QL16 by decide)
    have hDL : (0 : ℝ) < DL16 := by exact_mod_cast (show 0 < DL16 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 10
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE10)
    rw [MT.cv_len a ha] at hent
    have hl := lrow16_10 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE10).getD y (0, 0)) = NUM16r10.getD y 0 := by
      intro y hy; simp [numRowE10, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM16r10.getD y 0 : ℤ) : ℝ) * QL16 =
      (((LN16tab.getD 10 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL16) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 10) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM16r10.getD y 0 : ℤ) : ℝ) / DL16 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 10 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (10 + 1) : ℚ) : ℝ) =
          ((NUM16r10.getD y 0 : ℤ) : ℝ) / DL16 := by
        by_cases hy45 : y < 45
        · have h := chkDir10 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast10 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL16 := by exact_mod_cast (show 0 < QL16 by decide)
    have hDL : (0 : ℝ) < DL16 := by exact_mod_cast (show 0 < DL16 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 11
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE11)
    rw [MT.cv_len a ha] at hent
    have hl := lrow16_11 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE11).getD y (0, 0)) = NUM16r11.getD y 0 := by
      intro y hy; simp [numRowE11, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM16r11.getD y 0 : ℤ) : ℝ) * QL16 =
      (((LN16tab.getD 11 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL16) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 11) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM16r11.getD y 0 : ℤ) : ℝ) / DL16 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 11 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (11 + 1) : ℚ) : ℝ) =
          ((NUM16r11.getD y 0 : ℤ) : ℝ) / DL16 := by
        by_cases hy45 : y < 45
        · have h := chkDir11 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast11 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL16 := by exact_mod_cast (show 0 < QL16 by decide)
    have hDL : (0 : ℝ) < DL16 := by exact_mod_cast (show 0 < DL16 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 12
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE12)
    rw [MT.cv_len a ha] at hent
    have hl := lrow16_12 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE12).getD y (0, 0)) = NUM16r12.getD y 0 := by
      intro y hy; simp [numRowE12, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM16r12.getD y 0 : ℤ) : ℝ) * QL16 =
      (((LN16tab.getD 12 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL16) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 12) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM16r12.getD y 0 : ℤ) : ℝ) / DL16 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 12 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (12 + 1) : ℚ) : ℝ) =
          ((NUM16r12.getD y 0 : ℤ) : ℝ) / DL16 := by
        by_cases hy45 : y < 45
        · have h := chkDir12 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast12 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL16 := by exact_mod_cast (show 0 < QL16 by decide)
    have hDL : (0 : ℝ) < DL16 := by exact_mod_cast (show 0 < DL16 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 13
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE13)
    rw [MT.cv_len a ha] at hent
    have hl := lrow16_13 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE13).getD y (0, 0)) = NUM16r13.getD y 0 := by
      intro y hy; simp [numRowE13, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM16r13.getD y 0 : ℤ) : ℝ) * QL16 =
      (((LN16tab.getD 13 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL16) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 13) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM16r13.getD y 0 : ℤ) : ℝ) / DL16 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 13 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (13 + 1) : ℚ) : ℝ) =
          ((NUM16r13.getD y 0 : ℤ) : ℝ) / DL16 := by
        by_cases hy45 : y < 45
        · have h := chkDir13 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast13 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL16 := by exact_mod_cast (show 0 < QL16 by decide)
    have hDL : (0 : ℝ) < DL16 := by exact_mod_cast (show 0 < DL16 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 14
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE14)
    rw [MT.cv_len a ha] at hent
    have hl := lrow16_14 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE14).getD y (0, 0)) = NUM16r14.getD y 0 := by
      intro y hy; simp [numRowE14, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM16r14.getD y 0 : ℤ) : ℝ) * QL16 =
      (((LN16tab.getD 14 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL16) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 14) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM16r14.getD y 0 : ℤ) : ℝ) / DL16 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 14 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (14 + 1) : ℚ) : ℝ) =
          ((NUM16r14.getD y 0 : ℤ) : ℝ) / DL16 := by
        by_cases hy45 : y < 45
        · have h := chkDir14 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast14 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL16 := by exact_mod_cast (show 0 < QL16 by decide)
    have hDL : (0 : ℝ) < DL16 := by exact_mod_cast (show 0 < DL16 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 15
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE15)
    rw [MT.cv_len a ha] at hent
    have hl := lrow16_15 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE15).getD y (0, 0)) = NUM16r15.getD y 0 := by
      intro y hy; simp [numRowE15, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM16r15.getD y 0 : ℤ) : ℝ) * QL16 =
      (((LN16tab.getD 15 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL16) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 15) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM16r15.getD y 0 : ℤ) : ℝ) / DL16 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 15 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (15 + 1) : ℚ) : ℝ) =
          ((NUM16r15.getD y 0 : ℤ) : ℝ) / DL16 := by
        by_cases hy45 : y < 45
        · have h := chkDir15 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast15 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL16 := by exact_mod_cast (show 0 < QL16 by decide)
    have hDL : (0 : ℝ) < DL16 := by exact_mod_cast (show 0 < DL16 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

end Distinct67.WPF
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

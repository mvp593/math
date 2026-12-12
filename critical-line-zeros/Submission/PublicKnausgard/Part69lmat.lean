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
import Submission.PublicKnausgard.Part69m16
import Submission.PublicKnausgard.Part69m17
import Submission.PublicKnausgard.Part69m18
import Submission.PublicKnausgard.Part69m19
import Submission.PublicKnausgard.Part69m20
import Submission.PublicKnausgard.Part69m21
import Submission.PublicKnausgard.Part69m22
import Submission.PublicKnausgard.Part69m23
import Submission.PublicKnausgard.Part69det
import Submission.PublicKnausgard.Part69core
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
namespace Distinct67.WPF
open Finset

/-- 24-row analogue of `MT.lmat_entry`: Delta of the `t`-th monomial taper on the kernel
of coordinate `a`, for `t < 24`. -/
theorem lmat24_entry (t : ℕ) (ht : t < 24) (a : ℕ) (ha : a < 249) :
    Delta (Raw.tap t) (1 / 2) 1 (MT.PP.keyKern (kd (MT.cd a))) =
      (((LN24tab.getD t []).getD a 0 : ℤ) : ℝ) / QL24 := by
  rw [MT.keyKern_cd a ha, Delta_smul, MT.Delta_dsem]
  interval_cases t
  · -- t = 0
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE0)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_0 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE0).getD y (0, 0)) = NUM24r0.getD y 0 := by
      intro y hy; simp [numRowE0, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r0.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 0 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 0) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r0.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 0 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (0 + 1) : ℚ) : ℝ) =
          ((NUM24r0.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir0 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast0 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 1
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE1)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_1 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE1).getD y (0, 0)) = NUM24r1.getD y 0 := by
      intro y hy; simp [numRowE1, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r1.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 1 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 1) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r1.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 1 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (1 + 1) : ℚ) : ℝ) =
          ((NUM24r1.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir1 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast1 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 2
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE2)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_2 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE2).getD y (0, 0)) = NUM24r2.getD y 0 := by
      intro y hy; simp [numRowE2, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r2.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 2 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 2) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r2.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 2 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (2 + 1) : ℚ) : ℝ) =
          ((NUM24r2.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir2 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast2 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 3
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE3)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_3 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE3).getD y (0, 0)) = NUM24r3.getD y 0 := by
      intro y hy; simp [numRowE3, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r3.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 3 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 3) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r3.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 3 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (3 + 1) : ℚ) : ℝ) =
          ((NUM24r3.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir3 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast3 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 4
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE4)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_4 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE4).getD y (0, 0)) = NUM24r4.getD y 0 := by
      intro y hy; simp [numRowE4, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r4.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 4 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 4) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r4.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 4 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (4 + 1) : ℚ) : ℝ) =
          ((NUM24r4.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir4 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast4 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 5
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE5)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_5 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE5).getD y (0, 0)) = NUM24r5.getD y 0 := by
      intro y hy; simp [numRowE5, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r5.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 5 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 5) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r5.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 5 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (5 + 1) : ℚ) : ℝ) =
          ((NUM24r5.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir5 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast5 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 6
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE6)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_6 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE6).getD y (0, 0)) = NUM24r6.getD y 0 := by
      intro y hy; simp [numRowE6, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r6.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 6 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 6) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r6.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 6 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (6 + 1) : ℚ) : ℝ) =
          ((NUM24r6.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir6 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast6 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 7
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE7)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_7 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE7).getD y (0, 0)) = NUM24r7.getD y 0 := by
      intro y hy; simp [numRowE7, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r7.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 7 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 7) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r7.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 7 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (7 + 1) : ℚ) : ℝ) =
          ((NUM24r7.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir7 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast7 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 8
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE8)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_8 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE8).getD y (0, 0)) = NUM24r8.getD y 0 := by
      intro y hy; simp [numRowE8, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r8.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 8 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 8) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r8.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 8 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (8 + 1) : ℚ) : ℝ) =
          ((NUM24r8.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir8 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast8 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 9
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE9)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_9 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE9).getD y (0, 0)) = NUM24r9.getD y 0 := by
      intro y hy; simp [numRowE9, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r9.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 9 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 9) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r9.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 9 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (9 + 1) : ℚ) : ℝ) =
          ((NUM24r9.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir9 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast9 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 10
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE10)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_10 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE10).getD y (0, 0)) = NUM24r10.getD y 0 := by
      intro y hy; simp [numRowE10, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r10.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 10 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 10) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r10.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 10 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (10 + 1) : ℚ) : ℝ) =
          ((NUM24r10.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir10 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast10 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 11
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE11)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_11 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE11).getD y (0, 0)) = NUM24r11.getD y 0 := by
      intro y hy; simp [numRowE11, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r11.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 11 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 11) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r11.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 11 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (11 + 1) : ℚ) : ℝ) =
          ((NUM24r11.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir11 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast11 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 12
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE12)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_12 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE12).getD y (0, 0)) = NUM24r12.getD y 0 := by
      intro y hy; simp [numRowE12, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r12.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 12 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 12) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r12.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 12 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (12 + 1) : ℚ) : ℝ) =
          ((NUM24r12.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir12 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast12 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 13
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE13)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_13 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE13).getD y (0, 0)) = NUM24r13.getD y 0 := by
      intro y hy; simp [numRowE13, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r13.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 13 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 13) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r13.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 13 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (13 + 1) : ℚ) : ℝ) =
          ((NUM24r13.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir13 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast13 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 14
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE14)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_14 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE14).getD y (0, 0)) = NUM24r14.getD y 0 := by
      intro y hy; simp [numRowE14, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r14.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 14 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 14) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r14.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 14 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (14 + 1) : ℚ) : ℝ) =
          ((NUM24r14.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir14 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast14 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 15
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE15)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_15 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE15).getD y (0, 0)) = NUM24r15.getD y 0 := by
      intro y hy; simp [numRowE15, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r15.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 15 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 15) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r15.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 15 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (15 + 1) : ℚ) : ℝ) =
          ((NUM24r15.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir15 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast15 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 16
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE16)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_16 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE16).getD y (0, 0)) = NUM24r16.getD y 0 := by
      intro y hy; simp [numRowE16, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r16.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 16 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 16) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r16.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 16 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (16 + 1) : ℚ) : ℝ) =
          ((NUM24r16.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir16 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast16 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 17
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE17)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_17 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE17).getD y (0, 0)) = NUM24r17.getD y 0 := by
      intro y hy; simp [numRowE17, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r17.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 17 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 17) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r17.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 17 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (17 + 1) : ℚ) : ℝ) =
          ((NUM24r17.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir17 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast17 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 18
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE18)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_18 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE18).getD y (0, 0)) = NUM24r18.getD y 0 := by
      intro y hy; simp [numRowE18, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r18.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 18 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 18) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r18.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 18 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (18 + 1) : ℚ) : ℝ) =
          ((NUM24r18.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir18 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast18 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 19
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE19)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_19 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE19).getD y (0, 0)) = NUM24r19.getD y 0 := by
      intro y hy; simp [numRowE19, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r19.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 19 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 19) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r19.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 19 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (19 + 1) : ℚ) : ℝ) =
          ((NUM24r19.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir19 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast19 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 20
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE20)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_20 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE20).getD y (0, 0)) = NUM24r20.getD y 0 := by
      intro y hy; simp [numRowE20, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r20.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 20 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 20) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r20.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 20 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (20 + 1) : ℚ) : ℝ) =
          ((NUM24r20.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir20 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast20 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 21
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE21)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_21 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE21).getD y (0, 0)) = NUM24r21.getD y 0 := by
      intro y hy; simp [numRowE21, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r21.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 21 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 21) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r21.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 21 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (21 + 1) : ℚ) : ℝ) =
          ((NUM24r21.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir21 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast21 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 22
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE22)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_22 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE22).getD y (0, 0)) = NUM24r22.getD y 0 := by
      intro y hy; simp [numRowE22, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r22.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 22 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 22) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r22.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 22 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (22 + 1) : ℚ) : ℝ) =
          ((NUM24r22.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir22 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast22 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 23
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE23)
    rw [MT.cv_len a ha] at hent
    have hl := lrow24_23 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE23).getD y (0, 0)) = NUM24r23.getD y 0 := by
      intro y hy; simp [numRowE23, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM24r23.getD y 0 : ℤ) : ℝ) * QL24 =
      (((LN24tab.getD 23 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL24) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 23) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM24r23.getD y 0 : ℤ) : ℝ) / DL24 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 23 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (23 + 1) : ℚ) : ℝ) =
          ((NUM24r23.getD y 0 : ℤ) : ℝ) / DL24 := by
        by_cases hy45 : y < 45
        · have h := chkDir23 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast23 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL24 := by exact_mod_cast (show 0 < QL24 by decide)
    have hDL : (0 : ℝ) < DL24 := by exact_mod_cast (show 0 < DL24 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

end Distinct67.WPF
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

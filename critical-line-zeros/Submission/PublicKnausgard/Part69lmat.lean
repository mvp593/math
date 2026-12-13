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
import Submission.PublicKnausgard.Part69m24
import Submission.PublicKnausgard.Part69m25
import Submission.PublicKnausgard.Part69m26
import Submission.PublicKnausgard.Part69m27
import Submission.PublicKnausgard.Part69m28
import Submission.PublicKnausgard.Part69m29
import Submission.PublicKnausgard.Part69m30
import Submission.PublicKnausgard.Part69m31
import Submission.PublicKnausgard.Part69m32
import Submission.PublicKnausgard.Part69m33
import Submission.PublicKnausgard.Part69m34
import Submission.PublicKnausgard.Part69m35
import Submission.PublicKnausgard.Part69m36
import Submission.PublicKnausgard.Part69m37
import Submission.PublicKnausgard.Part69m38
import Submission.PublicKnausgard.Part69m39
import Submission.PublicKnausgard.Part69det
import Submission.PublicKnausgard.Part69core
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
namespace Distinct67.WPF
open Finset

/-- 32-row analogue of `MT.lmat_entry`: Delta of the `t`-th monomial taper on the kernel
of coordinate `a`, for `t < 32`. -/
theorem lmat32_entry (t : ℕ) (ht : t < 40) (a : ℕ) (ha : a < 249) :
    Delta (Raw.tap t) (1 / 2) 1 (MT.PP.keyKern (kd (MT.cd a))) =
      (((LN32tab.getD t []).getD a 0 : ℤ) : ℝ) / QL32 := by
  rw [MT.keyKern_cd a ha, Delta_smul, MT.Delta_dsem]
  interval_cases t
  · -- t = 0
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE0)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_0 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE0).getD y (0, 0)) = NUM32r0.getD y 0 := by
      intro y hy; simp [numRowE0, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r0.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 0 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 0) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r0.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 0 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (0 + 1) : ℚ) : ℝ) =
          ((NUM32r0.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir0 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast0 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 1
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE1)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_1 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE1).getD y (0, 0)) = NUM32r1.getD y 0 := by
      intro y hy; simp [numRowE1, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r1.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 1 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 1) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r1.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 1 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (1 + 1) : ℚ) : ℝ) =
          ((NUM32r1.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir1 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast1 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 2
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE2)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_2 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE2).getD y (0, 0)) = NUM32r2.getD y 0 := by
      intro y hy; simp [numRowE2, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r2.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 2 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 2) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r2.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 2 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (2 + 1) : ℚ) : ℝ) =
          ((NUM32r2.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir2 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast2 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 3
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE3)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_3 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE3).getD y (0, 0)) = NUM32r3.getD y 0 := by
      intro y hy; simp [numRowE3, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r3.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 3 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 3) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r3.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 3 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (3 + 1) : ℚ) : ℝ) =
          ((NUM32r3.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir3 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast3 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 4
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE4)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_4 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE4).getD y (0, 0)) = NUM32r4.getD y 0 := by
      intro y hy; simp [numRowE4, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r4.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 4 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 4) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r4.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 4 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (4 + 1) : ℚ) : ℝ) =
          ((NUM32r4.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir4 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast4 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 5
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE5)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_5 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE5).getD y (0, 0)) = NUM32r5.getD y 0 := by
      intro y hy; simp [numRowE5, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r5.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 5 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 5) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r5.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 5 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (5 + 1) : ℚ) : ℝ) =
          ((NUM32r5.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir5 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast5 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 6
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE6)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_6 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE6).getD y (0, 0)) = NUM32r6.getD y 0 := by
      intro y hy; simp [numRowE6, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r6.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 6 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 6) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r6.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 6 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (6 + 1) : ℚ) : ℝ) =
          ((NUM32r6.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir6 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast6 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 7
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE7)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_7 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE7).getD y (0, 0)) = NUM32r7.getD y 0 := by
      intro y hy; simp [numRowE7, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r7.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 7 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 7) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r7.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 7 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (7 + 1) : ℚ) : ℝ) =
          ((NUM32r7.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir7 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast7 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 8
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE8)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_8 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE8).getD y (0, 0)) = NUM32r8.getD y 0 := by
      intro y hy; simp [numRowE8, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r8.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 8 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 8) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r8.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 8 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (8 + 1) : ℚ) : ℝ) =
          ((NUM32r8.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir8 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast8 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 9
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE9)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_9 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE9).getD y (0, 0)) = NUM32r9.getD y 0 := by
      intro y hy; simp [numRowE9, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r9.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 9 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 9) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r9.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 9 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (9 + 1) : ℚ) : ℝ) =
          ((NUM32r9.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir9 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast9 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 10
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE10)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_10 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE10).getD y (0, 0)) = NUM32r10.getD y 0 := by
      intro y hy; simp [numRowE10, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r10.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 10 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 10) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r10.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 10 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (10 + 1) : ℚ) : ℝ) =
          ((NUM32r10.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir10 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast10 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 11
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE11)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_11 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE11).getD y (0, 0)) = NUM32r11.getD y 0 := by
      intro y hy; simp [numRowE11, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r11.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 11 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 11) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r11.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 11 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (11 + 1) : ℚ) : ℝ) =
          ((NUM32r11.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir11 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast11 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 12
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE12)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_12 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE12).getD y (0, 0)) = NUM32r12.getD y 0 := by
      intro y hy; simp [numRowE12, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r12.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 12 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 12) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r12.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 12 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (12 + 1) : ℚ) : ℝ) =
          ((NUM32r12.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir12 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast12 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 13
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE13)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_13 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE13).getD y (0, 0)) = NUM32r13.getD y 0 := by
      intro y hy; simp [numRowE13, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r13.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 13 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 13) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r13.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 13 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (13 + 1) : ℚ) : ℝ) =
          ((NUM32r13.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir13 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast13 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 14
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE14)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_14 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE14).getD y (0, 0)) = NUM32r14.getD y 0 := by
      intro y hy; simp [numRowE14, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r14.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 14 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 14) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r14.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 14 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (14 + 1) : ℚ) : ℝ) =
          ((NUM32r14.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir14 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast14 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 15
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE15)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_15 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE15).getD y (0, 0)) = NUM32r15.getD y 0 := by
      intro y hy; simp [numRowE15, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r15.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 15 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 15) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r15.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 15 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (15 + 1) : ℚ) : ℝ) =
          ((NUM32r15.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir15 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast15 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 16
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE16)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_16 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE16).getD y (0, 0)) = NUM32r16.getD y 0 := by
      intro y hy; simp [numRowE16, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r16.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 16 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 16) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r16.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 16 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (16 + 1) : ℚ) : ℝ) =
          ((NUM32r16.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir16 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast16 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 17
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE17)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_17 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE17).getD y (0, 0)) = NUM32r17.getD y 0 := by
      intro y hy; simp [numRowE17, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r17.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 17 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 17) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r17.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 17 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (17 + 1) : ℚ) : ℝ) =
          ((NUM32r17.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir17 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast17 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 18
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE18)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_18 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE18).getD y (0, 0)) = NUM32r18.getD y 0 := by
      intro y hy; simp [numRowE18, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r18.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 18 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 18) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r18.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 18 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (18 + 1) : ℚ) : ℝ) =
          ((NUM32r18.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir18 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast18 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 19
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE19)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_19 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE19).getD y (0, 0)) = NUM32r19.getD y 0 := by
      intro y hy; simp [numRowE19, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r19.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 19 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 19) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r19.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 19 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (19 + 1) : ℚ) : ℝ) =
          ((NUM32r19.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir19 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast19 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 20
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE20)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_20 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE20).getD y (0, 0)) = NUM32r20.getD y 0 := by
      intro y hy; simp [numRowE20, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r20.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 20 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 20) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r20.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 20 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (20 + 1) : ℚ) : ℝ) =
          ((NUM32r20.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir20 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast20 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 21
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE21)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_21 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE21).getD y (0, 0)) = NUM32r21.getD y 0 := by
      intro y hy; simp [numRowE21, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r21.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 21 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 21) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r21.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 21 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (21 + 1) : ℚ) : ℝ) =
          ((NUM32r21.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir21 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast21 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 22
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE22)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_22 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE22).getD y (0, 0)) = NUM32r22.getD y 0 := by
      intro y hy; simp [numRowE22, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r22.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 22 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 22) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r22.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 22 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (22 + 1) : ℚ) : ℝ) =
          ((NUM32r22.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir22 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast22 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 23
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE23)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_23 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE23).getD y (0, 0)) = NUM32r23.getD y 0 := by
      intro y hy; simp [numRowE23, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r23.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 23 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 23) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r23.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 23 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (23 + 1) : ℚ) : ℝ) =
          ((NUM32r23.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir23 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast23 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 24
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE24)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_24 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE24).getD y (0, 0)) = NUM32r24.getD y 0 := by
      intro y hy; simp [numRowE24, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r24.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 24 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 24) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r24.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 24 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (24 + 1) : ℚ) : ℝ) =
          ((NUM32r24.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir24 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast24 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 25
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE25)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_25 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE25).getD y (0, 0)) = NUM32r25.getD y 0 := by
      intro y hy; simp [numRowE25, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r25.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 25 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 25) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r25.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 25 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (25 + 1) : ℚ) : ℝ) =
          ((NUM32r25.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir25 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast25 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 26
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE26)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_26 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE26).getD y (0, 0)) = NUM32r26.getD y 0 := by
      intro y hy; simp [numRowE26, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r26.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 26 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 26) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r26.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 26 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (26 + 1) : ℚ) : ℝ) =
          ((NUM32r26.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir26 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast26 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 27
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE27)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_27 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE27).getD y (0, 0)) = NUM32r27.getD y 0 := by
      intro y hy; simp [numRowE27, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r27.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 27 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 27) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r27.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 27 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (27 + 1) : ℚ) : ℝ) =
          ((NUM32r27.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir27 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast27 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 28
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE28)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_28 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE28).getD y (0, 0)) = NUM32r28.getD y 0 := by
      intro y hy; simp [numRowE28, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r28.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 28 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 28) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r28.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 28 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (28 + 1) : ℚ) : ℝ) =
          ((NUM32r28.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir28 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast28 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 29
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE29)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_29 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE29).getD y (0, 0)) = NUM32r29.getD y 0 := by
      intro y hy; simp [numRowE29, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r29.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 29 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 29) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r29.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 29 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (29 + 1) : ℚ) : ℝ) =
          ((NUM32r29.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir29 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast29 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 30
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE30)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_30 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE30).getD y (0, 0)) = NUM32r30.getD y 0 := by
      intro y hy; simp [numRowE30, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r30.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 30 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 30) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r30.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 30 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (30 + 1) : ℚ) : ℝ) =
          ((NUM32r30.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir30 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast30 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 31
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE31)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_31 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE31).getD y (0, 0)) = NUM32r31.getD y 0 := by
      intro y hy; simp [numRowE31, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r31.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 31 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 31) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r31.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 31 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (31 + 1) : ℚ) : ℝ) =
          ((NUM32r31.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir31 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast31 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 32
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE32)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_32 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE32).getD y (0, 0)) = NUM32r32.getD y 0 := by
      intro y hy; simp [numRowE32, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r32.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 32 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 32) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r32.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 32 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (32 + 1) : ℚ) : ℝ) =
          ((NUM32r32.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir32 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast32 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 33
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE33)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_33 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE33).getD y (0, 0)) = NUM32r33.getD y 0 := by
      intro y hy; simp [numRowE33, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r33.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 33 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 33) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r33.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 33 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (33 + 1) : ℚ) : ℝ) =
          ((NUM32r33.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir33 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast33 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 34
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE34)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_34 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE34).getD y (0, 0)) = NUM32r34.getD y 0 := by
      intro y hy; simp [numRowE34, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r34.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 34 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 34) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r34.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 34 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (34 + 1) : ℚ) : ℝ) =
          ((NUM32r34.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir34 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast34 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 35
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE35)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_35 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE35).getD y (0, 0)) = NUM32r35.getD y 0 := by
      intro y hy; simp [numRowE35, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r35.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 35 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 35) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r35.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 35 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (35 + 1) : ℚ) : ℝ) =
          ((NUM32r35.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir35 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast35 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 36
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE36)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_36 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE36).getD y (0, 0)) = NUM32r36.getD y 0 := by
      intro y hy; simp [numRowE36, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r36.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 36 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 36) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r36.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 36 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (36 + 1) : ℚ) : ℝ) =
          ((NUM32r36.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir36 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast36 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 37
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE37)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_37 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE37).getD y (0, 0)) = NUM32r37.getD y 0 := by
      intro y hy; simp [numRowE37, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r37.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 37 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 37) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r37.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 37 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (37 + 1) : ℚ) : ℝ) =
          ((NUM32r37.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir37 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast37 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 38
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE38)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_38 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE38).getD y (0, 0)) = NUM32r38.getD y 0 := by
      intro y hy; simp [numRowE38, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r38.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 38 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 38) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r38.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 38 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (38 + 1) : ℚ) : ℝ) =
          ((NUM32r38.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir38 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast38 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

  · -- t = 39
    have hent := MT.dotPN_eq (MT.cvD.getD a MT.cv0).1 (numRowE39)
    rw [MT.cv_len a ha] at hent
    have hl := lrow32_39 a ha
    rw [hent] at hl
    have hnum : ∀ y < 259, MT.eI ((numRowE39).getD y (0, 0)) = NUM32r39.getD y 0 := by
      intro y hy; simp [numRowE39, MT.eI_eq]
    rw [Finset.sum_congr rfl (fun y hy => by rw [hnum y (Finset.mem_range.mp hy)])] at hl
    have hent' : ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
        NUM32r39.getD y 0 : ℤ) : ℝ) * QL32 =
      (((LN32tab.getD 39 []).getD a 0 : ℤ) : ℝ) *
        (((MT.ddN (MT.cvD.getD a MT.cv0).2 : ℝ)) * DL32) := by exact_mod_cast hl
    have key : (∑ y ∈ Finset.range 259, ((MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
        Delta (Raw.tap 39) (1 / 2) 1 (MT.Wy y)) =
        ((∑ y ∈ Finset.range 259, MT.eI ((MT.cvD.getD a MT.cv0).1.getD y (0, 0)) *
          NUM32r39.getD y 0 : ℤ) : ℝ) / DL32 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y < 259 := Finset.mem_range.mp hy
      have hdet := Raw.detW_gen 39 y hy'
      have hnumy : ((MD.detW MD.kq (Raw.word y) (39 + 1) : ℚ) : ℝ) =
          ((NUM32r39.getD y 0 : ℤ) : ℝ) / DL32 := by
        by_cases hy45 : y < 45
        · have h := chkDir39 y hy45
          rw [h]; push_cast; ring
        · have h := chkFast39 y hy' (by omega)
          rw [MD.FastJ.detW_eq_detWFast, h]; push_cast; ring
      rw [MT.Wy, hdet, hnumy]
      push_cast; ring
    have hQ : (0 : ℝ) < QL32 := by exact_mod_cast (show 0 < QL32 by decide)
    have hDL : (0 : ℝ) < DL32 := by exact_mod_cast (show 0 < DL32 by decide)
    have hda : (0 : ℝ) < MT.ddN (MT.cvD.getD a MT.cv0).2 := by exact_mod_cast MT.dd_pos a ha
    rw [key]
    field_simp
    linear_combination hent'

end Distinct67.WPF
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

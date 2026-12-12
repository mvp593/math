/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.CatalanMeasure.GenD.Signed.RouteI.Measure270
namespace Astra.Mom
open Set Filter CatalanMeasure.GenD.Signed.RouteI.TerminalC CatalanMeasure.GenD.Signed.RouteI.T4Instance
  CatalanMeasure.GenD.Signed.RouteI.T4LeafDefs
  CatalanMeasure.GenD.Signed.RouteI.T4LeafAll CatalanMeasure.GenD.Signed.RouteI.ShiftGAsm
  CatalanMeasure.GenD.Signed.RouteI.ShiftGSecond CatalanMeasure.GenD.Signed.RouteI.ShiftGFirst
  CatalanMeasure.GenD CatalanMeasure.GenD.D58 CatalanMeasure.GenD.Signed.RouteI.UnsignedInstance
  CatalanMeasure.GenD.Signed.RouteI CatalanMeasure.GenD.Signed.RouteI.CompletedGas
  CatalanMeasure.GenD.Signed.RouteI.CapFields CatalanMeasure.GenD.Signed.RouteI.CapSourceData
  CatalanMeasure.GenD.Signed.RouteI.Family
  CatalanMeasure.GenD.Signed.PhysicalPick OAI.InternalCatalan CatalanMeasure.GenD.Analytic CatalanMeasure.Parametric

noncomputable section

open Measure270
open CatalanMeasure.GenD.Signed.RouteI.AnchorE2
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def F (s : ℝ) := s - 9 / 16 * s^2

def Good {p : ℕ} (N m : ℕ) (s : Fin p → ℝ) :=
  12 / 1000 * (58 * N : ℝ) ≤ m ∨ (∑ i, F (s i)) ≤ 322 / 1000 * p

abbrev da := trialSeqOf [-32,9] 12800
abbrev dv := trialSeqOf [64,-36] 12800

private theorem const_phys (L : List YCell) (t : ℝ) :
    physL L (fun _ => t) = massL L * t := by
  induction L with
  | nil => simp [physL, massL]
  | cons c L ih =>
    simp only [physL, massL, List.map_cons, List.sum_cons, add_mul] at ih ⊢
    rw [ih, YCell.phys, YCell.avg, intervalIntegral.integral_const, smul_eq_mul]
    have h := sub_ne_zero.mpr c.lo_lt.ne'
    field_simp

private theorem checkC : (78048 / 1000 : ℚ) ≤ colSum [36,128,-72] 6 (sumP col0) col0 := by
  decide +kernel

theorem lin_ref : 2 * barrierInner (aT capSource 0) da + barrierInner (aV capSource 0) dv ≤
    -6800625 / 1000000000 := by
  change 2 * barrierInner (rowT (refRowF 0)) da + barrierInner (anchorV (refRowF 0) (refColF 0)) dv ≤ _
  rw [inner_eq (la := [-32,9]) (lv := [64,-36]) (D := 12800) (Lc := 2)
    refRow_cells (by decide) (by decide) rfl (by intro i hi; change i < 2 at hi; interval_cases i <;> decide)]
  have hR : evalZ (zRof 2 [-32,9] [64,-36]) = fun _ => (-18 : ℝ) := by
    rw [show zRof 2 [-32,9] [64,-36] = [-18,0,0] by decide +kernel]
    funext x
    norm_num [evalZ]
  have hM : massL (refRowF 0) = 1 := aB_zero
  rw [hR, const_phys, hM, show zCof 2 [64,-36] = [36,128,-72] by decide +kernel]
  have hC : (78048 / 1000 : ℝ) ≤ ((refColF 0).map fun c => c.avg (evalZ [36,128,-72])).sum := by
    refine le_trans (b := (colSum [36,128,-72] 6 (sumP col0) col0 : ℝ)) (by
      have h := (Rat.cast_le (K := ℝ)).mpr checkC
      push_cast at h
      exact h) ?_
    simp only [refColF, ite_true]
    exact col_sum_ge (by decide) (by intro m hm hh; change m ≤ 3 at hh; interval_cases m <;> decide)
      col0_tot col0 col0_ok
  push_cast
  linarith only [hC]

#print axioms lin_ref
end
end Astra.Mom
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

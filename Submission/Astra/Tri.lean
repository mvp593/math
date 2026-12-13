/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.TriMode
import Submission.CatalanMeasure.GenD.Signed.RouteI.Measure270
namespace Astra.Tri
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


def F (s : ℝ) := s - s^2 + 43 / 125 * s^3
def threshold : Mode → ℝ | .low => 2535/10000 | .med => 2593/10000
def saving : Mode → ℚ | .low => 58/100 | .med => 11/100
def D : Mode → ℕ | .low => 800000 | .med => 1600000
def scale : Mode → ℝ | .low => 1/100 | .med => 1/200

def Good (b : Mode) {p : ℕ} (N m : ℕ) (s : Fin p → ℝ) :=
  14 / 1000 * (58 * N : ℝ) ≤ m ∨ (∑ i, F (s i)) ≤ threshold b * p

abbrev da (b : Mode) := trialSeqOf [-2645,1000,-129] (D b)
abbrev dv (b : Mode) := trialSeqOf [5032,-4000,1032] (D b)

private theorem const_phys (L : List YCell) (t : ℝ) :
    physL L (fun _ => t) = massL L * t := by
  induction L with
  | nil => simp [physL, massL]
  | cons c L ih =>
    simp only [physL, massL, List.map_cons, List.sum_cons, add_mul] at ih ⊢
    rw [ih, YCell.phys, YCell.avg, intervalIntegral.integral_const, smul_eq_mul]
    have h := sub_ne_zero.mpr c.lo_lt.ne'
    field_simp

private theorem checkC : (183034 / 10 : ℚ) ≤ colSum [12000,24000,-24000,8256] 12 (sumP col0) col0 := by
  decide +kernel

theorem lin_ref (b : Mode) : 2 * barrierInner (aT capSource 0) (da b) + barrierInner (aV capSource 0) (dv b) ≤
    -(106517 / 120000) * scale b := by
  change 2 * barrierInner (rowT (refRowF 0)) (da b) + barrierInner (anchorV (refRowF 0) (refColF 0)) (dv b) ≤ _
  rw [inner_eq (la := [-2645,1000,-129]) (lv := [5032,-4000,1032]) (D := D b) (Lc := 6)
    refRow_cells (by cases b <;> decide) (by decide) rfl (by intro i hi; change i < 3 at hi; interval_cases i <;> decide)]
  have hR : evalZ (zRof 6 [-2645,1000,-129] [5032,-4000,1032]) = fun _ => (-6000 : ℝ) := by
    rw [show zRof 6 [-2645,1000,-129] [5032,-4000,1032] = [-6000,0,0,0] by decide +kernel]
    funext x
    norm_num [evalZ]
  have hM : massL (refRowF 0) = 1 := aB_zero
  rw [hR, const_phys, hM, show zCof 6 [5032,-4000,1032] = [12000,24000,-24000,8256] by decide +kernel]
  have hC : (183034 / 10 : ℝ) ≤ ((refColF 0).map fun c => c.avg (evalZ [12000,24000,-24000,8256])).sum := by
    refine le_trans (b := (colSum [12000,24000,-24000,8256] 12 (sumP col0) col0 : ℝ)) (by
      have h := (Rat.cast_le (K := ℝ)).mpr checkC
      push_cast at h
      exact h) ?_
    simp only [refColF, ite_true]
    exact col_sum_ge (by decide) (by intro m hm hh; change m ≤ 4 at hh; interval_cases m <;> decide)
      col0_tot col0 col0_ok
  cases b <;> norm_num [D,scale] <;> linarith only [hC]

#print axioms lin_ref
end
end Astra.Tri
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

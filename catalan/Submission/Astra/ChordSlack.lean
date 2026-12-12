/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.LiftTilt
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
set_option maxHeartbeats 1600000

def gain : Option Mode → ℚ | none => 0 | some ι => saving ι

/-- The unshifted slope is the supporting slope at the one-point dual test,
rounded to nine places. Other modes still use their original rebates. -/
def tunedCost : ℝ := 3596893/1000000 + 338297753/1000000000

def lit (ι : Option Mode) : SigLits := { lC with
  σ := 338297753 / 1000000000 - gain ι / 58
  L0 := 11614 / 1000000000
  Q00 := 1716 / 1000000000
  Q01 := -1338 / 1000000000
  c0R := -2579740254/1000000000 - 6497/100000000 - 7/2000000 - 5748/100000000 + 1568/100000000
  c1R := -2574009165/1000000000 - 6497/100000000 - 7/2000000 - 5748/100000000 + 1568/100000000
  c0C := -2946894099/1000000000
  c1C := -2889101917/1000000000
  c2C := -2854411720/1000000000 }

def tiny (ι : Mode) (α β : ℝ) := ((lit (some ι)).σ : ℝ) * α - sigV (sigJ1 (lit (some ι)) β + adj ι (β / aeQ) α + 22801/100000000) (sigR1 (lit (some ι)) β) (sigC1 (lit (some ι)) β) α
def small (ι : Option Mode) (α β : ℝ) := ((lit ι).σ : ℝ) * α - sigV (sigJ1 (lit ι) β + 22801/100000000) (sigR1 (lit ι) β) (sigC1 (lit ι) β) α
def upper (ι : Option Mode) (α β : ℝ) := ((lit ι).σ : ℝ) * α - sigV (sigJ2 (lit ι) + 22801/100000000) (lit ι).c1R (sigC2 (lit ι) β) α

theorem tiny_pos (ι : Mode) (α : ℝ) (h : α ∈ Icc (0:ℝ) (14/1000)) : 0 < tiny ι α α := by
  cases ι <;> norm_num [tiny,sigJ1,sigV,sigR1,sigC1,adj,lit,gain,saving,lC,aeQ,MQ,hiQ,tQ,c2Q]
  · linarith only [sq_nonneg (α - 65235017/10000000000), h.1, h.2]
  · linarith only [sq_nonneg (α - 10207407/2500000000), h.1, h.2]

theorem small_pos (ι : Option Mode) (α : ℝ) (h : α ∈ Icc (14/1000:ℝ) aeQ) : 0 < small ι α α := by
  rcases ι with _|(_|_) <;> norm_num [small,sigJ1,sigV,sigR1,sigC1,lit,gain,saving,lC,aeQ,MQ,hiQ,tQ,c2Q] <;>
    linarith only [sq_nonneg (α - 7/500), h.1]

theorem upper_pos (ι : Option Mode) (α : ℝ) (h : α ∈ Icc (aeQ:ℝ) a1Q) : 0 < upper ι α α := by
  norm_num [Set.mem_Icc,aeQ,a1Q] at h
  rcases ι with _|(_|_) <;> norm_num [upper,sigJ2,sigV,sigC2,lit,gain,saving,lC,aeQ,a1Q,MQ,hiQ,tQ,c2Q]
  · linarith only [sq_nonneg (α - 709947949/10000000000), h.1, h.2]
  · linarith only [sq_nonneg (α - 749862803/10000000000), h.1, h.2]
  · linarith only [sq_nonneg (α - 89689751/1250000000), h.1, h.2]

theorem plain_pos (α : ℝ) (h : α ∈ Icc (0:ℝ) (14/1000)) : 0 < small none α α := by
  norm_num [small,sigJ1,sigV,sigR1,sigC1,lit,gain,lC,aeQ,MQ,hiQ,tQ,c2Q]
  linarith only [sq_nonneg (α - 35300409/10000000000), h.1, h.2]

def deficit (ι : Option Mode) (α β : ℝ) := wV (evalQ physNC β) (evalQ physFC β) (evalQ physRS β) (evalQ physNP β) α -
  ((lit ι).σ : ℝ) * α

def phase (β : ℝ) := phiS physF0 physU physFU 0 β β
def oneS (β : ℝ) := 2 * omS physP2 physDU2 0 β β

theorem delta_exists (ι : Option Mode) (β : ℝ) (h : β ∈ Icc (0:ℝ) (51 / 500)) :
    ∃ Δ : ℚ, 0 ≤ (Δ : ℝ) ∧ deficit ι β β + 231/1000000 ≤ (Δ : ℝ) ∧
      Real.sqrt (7877 / 10000 * ((Δ : ℝ) / 2)) ≤ phase β ∧
      Real.sqrt (2 * ((Δ : ℝ) / 2)) ≤ oneS β := by
  have h1 : 0 < phase β := by
    norm_num [phase,phiS,physF0,physU,physFU,a1Q]
    linarith only [h.2]
  have h2 : 0 < oneS β := by
    norm_num [oneS,omS,physP2,physDU2,a1Q]
    linarith only [h.2]
  have g1 : deficit ι β β + 231/1000000 < phase β ^ 2 * 20000 / 7877 := by
    rcases ι with _|(_|_) <;> norm_num [deficit,wV,evalQ,physNC,physFC,physRS,physNP,loQ,tQ,c2Q,lit,gain,saving,
      phase,phiS,physF0,physU,physFU,a1Q]
    · linarith only [sq_nonneg (β - 490 / 10000),h.1,h.2]
    · linarith only [sq_nonneg (β - 514 / 10000),h.1,h.2]
    · linarith only [sq_nonneg (β - 496 / 10000),h.1,h.2]
  have g2 : deficit ι β β + 231/1000000 < oneS β ^ 2 := by
    rcases ι with _|(_|_) <;> norm_num [deficit,wV,evalQ,physNC,physFC,physRS,physNP,loQ,tQ,c2Q,lit,gain,saving,
      oneS,omS,physP2,physDU2,a1Q]
    all_goals linarith only [sq_nonneg (β - 804 / 10000),h.1,h.2]
  obtain ⟨Δ, hΔ, hΔ'⟩ := exists_rat_btwn (show max 0 (deficit ι β β + 231/1000000) <
      min (phase β ^ 2 * 20000 / 7877) (oneS β ^ 2) from
      max_lt (by positivity) (lt_min g1 g2))
  obtain ⟨h0,h3⟩ := max_lt_iff.mp hΔ
  obtain ⟨h4,h5⟩ := lt_min_iff.mp hΔ'
  exact ⟨Δ,h0.le,h3.le, Real.sqrt_le_iff.mpr ⟨h1.le,by linarith only [h4]⟩,
    Real.sqrt_le_iff.mpr ⟨h2.le,by linarith only [h5]⟩⟩

#print axioms tiny_pos
#print axioms small_pos
#print axioms upper_pos
#print axioms delta_exists
end
end Astra.Tri
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

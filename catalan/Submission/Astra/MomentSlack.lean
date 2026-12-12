/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.MomentTilt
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
set_option maxHeartbeats 1600000

def lit : SigLits := { lC with σ := 336304 / 1000000 - 32 / 5800 }

def tiny (α β : ℝ) := (lit.σ : ℝ) * α - sigV (sigJ1 lit β + adj (β / aeQ) α) (sigR1 lit β) (sigC1 lit β) α
def small (α β : ℝ) := (lit.σ : ℝ) * α - sigV (sigJ1 lit β) (sigR1 lit β) (sigC1 lit β) α
def upper (α β : ℝ) := (lit.σ : ℝ) * α - sigV (sigJ2 lit) lit.c1R (sigC2 lit β) α

theorem tiny_pos (α : ℝ) (h : α ∈ Icc (0:ℝ) (12/1000)) : 0 < tiny α α := by
  norm_num [tiny,sigJ1,sigV,sigR1,sigC1,adj,lit,lC,aeQ,MQ,hiQ,tQ,c2Q]
  linarith only [sq_nonneg (α - 564 / 100000), h.1, h.2]

theorem small_pos (α : ℝ) (h : α ∈ Icc (12/1000:ℝ) aeQ) : 0 < small α α := by
  norm_num [small,sigJ1,sigV,sigR1,sigC1,lit,lC,aeQ,MQ,hiQ,tQ,c2Q]
  linarith only [sq_nonneg (α - 12 / 1000), h.1]

theorem upper_pos (α : ℝ) (h : α ∈ Icc (aeQ:ℝ) a1Q) : 0 < upper α α := by
  norm_num [upper,sigJ2,sigV,sigC2,lit,lC,aeQ,a1Q,MQ,hiQ,tQ,c2Q]
  norm_num [Set.mem_Icc,aeQ,a1Q] at h
  linarith only [sq_nonneg (α - 739 / 10000), h.1, h.2]

def deficit (α β : ℝ) := wV (evalQ physNC β) (evalQ physFC β) (evalQ physRS β) (evalQ physNP β) α -
  (lit.σ : ℝ) * α

def phase (β : ℝ) := phiS physF0 physU physFU 0 β β
def oneS (β : ℝ) := 2 * omS physP2 physDU2 0 β β

theorem delta_exists (β : ℝ) (h : β ∈ Icc (0:ℝ) (51 / 500)) :
    ∃ Δ : ℚ, 0 ≤ (Δ : ℝ) ∧ deficit β β + 1/10000 ≤ (Δ : ℝ) ∧
      Real.sqrt (7877 / 10000 * ((Δ : ℝ) / 2)) ≤ phase β ∧
      Real.sqrt (2 * ((Δ : ℝ) / 2)) ≤ oneS β := by
  have h1 : 0 < phase β := by
    norm_num [phase,phiS,physF0,physU,physFU,a1Q]
    linarith only [h.2]
  have h2 : 0 < oneS β := by
    norm_num [oneS,omS,physP2,physDU2,a1Q]
    linarith only [h.2]
  have g1 : deficit β β + 1/10000 < phase β ^ 2 * 20000 / 7877 := by
    norm_num [deficit,wV,evalQ,physNC,physFC,physRS,physNP,loQ,tQ,c2Q,lit,
      phase,phiS,physF0,physU,physFU,a1Q]
    linarith only [sq_nonneg (β - 504 / 10000),h.1,h.2]
  have g2 : deficit β β + 1/10000 < oneS β ^ 2 := by
    norm_num [deficit,wV,evalQ,physNC,physFC,physRS,physNP,loQ,tQ,c2Q,lit,
      oneS,omS,physP2,physDU2,a1Q]
    linarith only [sq_nonneg (β - 804 / 10000),h.1,h.2]
  obtain ⟨Δ, hΔ, hΔ'⟩ := exists_rat_btwn (show max 0 (deficit β β + 1/10000) <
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
end Astra.Mom
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

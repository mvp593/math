/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.TriSlack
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
open CatalanMeasure.GenD.Signed.RouteI.IntervalNodesData

abbrev Test := ∀ (N p m : ℕ), (Fin p → ℝ) → (Fin m → ℝ) → (Fin p → ℝ) → Prop
abbrev Low (ι : Mode) (Q : Test) := SelectedLowOrPick P58 (3 / 4) δc (tQ : ℝ) (58 * ((c2Q : ℝ) + (lit ι).σ)) Gd Q
abbrev Cmp (ι : Mode) (Q : Test) := SelectedComparisonOnPick P58 (3 / 4) δc (tQ : ℝ) (58 * ((c2Q : ℝ) + (lit ι).σ)) Gd Q

def frac (N m : ℕ) := (m:ℝ) / (P58.n N:ℝ)

theorem lowCell (ι : Mode) {lo β : ℝ} (hlo : 0 ≤ lo) (hlh : lo ≤ β) (hhi : β ≤ 51/500)
    (hcell : ∀ α ∈ Icc lo β, deficit ι α β ≤ deficit ι β β + 1/10000)
    {Q : Test} (hQ : ∀ N p m x y s, Q N p m x y s → frac N m ∈ Icc lo β) : Low ι Q := by
  have hβ : β ∈ Icc (0:ℝ) (51/500) := ⟨hlo.trans hlh,hhi⟩
  obtain ⟨Δ,hΔ,hΔ',hs,hs'⟩ := delta_exists ι β hβ
  let D0 := nearRp Δ ((c2Q : ℝ) + (lit ι).σ) (evalQ physRS) (evalQ physNP) β hβ (near_hr β) (near_hnp β)
  have hN : D0.normCap ≤ evalQ physNC β := by
    dsimp only [D0]; rw [nearRp_normCap]; unfold normCap2 tauN
    norm_num [K590.normCap, evalQ, physNC]; nlinarith
  have hF : D0.fieldCap ≤ evalQ physFC β := by
    dsimp only [D0]; rw [nearRp_fieldCap]; unfold tauN
    norm_num [K590.fieldCap, evalQ, physFC, X2cap, Y2ray]; linarith
  have hV : ∀ α ∈ Icc lo β, wV (evalQ physNC β) (evalQ physFC β) (evalQ physRS β) (evalQ physNP β) α ≤
      ((lit ι).σ : ℝ) * α + Δ := fun α hα => by
    rw [add_comm]; exact sub_le_iff_le_add.mp ((hcell α hα).trans hΔ')
  have hlog : (loQ : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num [loQ] at this ⊢; linarith
  have hW1 : ∀ α ∈ Icc lo β, α ≤ 1 := fun α hα => hα.2.trans (hhi.trans (by norm_num))
  let D := reWindowSecond D0 (Icc lo β) (by
    intro a s ha ha0 hs0
    have hb := oldBound_budget_of_wV P58_gC0 P58_gC1 (ℓ := Real.log 2) (β := s) rfl hlog (hV a ha)
    have e1 : (1 - a) * D0.fieldCap ≤ (1 - a) * evalQ physFC β :=
      mul_le_mul_of_nonneg_left hF (by linarith [hW1 a ha])
    unfold oldBound at hb
    show (-gC0 P58 + gC1 P58 * a - a ^ 2 + s - s ^ 2) * Real.log 2 + D0.normCap + (1 - a) * D0.fieldCap +
      (a - s) * evalQ physRS β + s * (evalQ physNP β - Real.log 2) ≤ _
    linarith only [hb,hN,e1])
  have hS : (physU : ℝ) + (β / (a1Q : ℝ)) * physFU ≤ ∑' k : ℕ, testT.F (k + 1) * D0.p (k + 1) :=
    hSp_of physU physFU (by norm_num [physU]) (by exact_mod_cast FU_le)
  have hp2 : (physP2 : ℝ) + (β / (a1Q : ℝ)) * physDU2 ≤ D0.p 2 :=
    hp2p_of physP2 physDU2 (by norm_num [physP2]) (by exact_mod_cast du2_le)
  refine low_on_cell P58_gC0 P58_gC1 (ζ := 3/4) (by norm_num) (γ := β) (W := Icc lo β) hΔ
    (nC := evalQ physNC β) (fC := evalQ physFC β) (rs := evalQ physRS β)
    (np := evalQ physNP β) (residual := evalQ physRS β) (nearCap := evalQ physNP β - Real.log 2)
    D rfl rfl hN hF (fun α hα => hα.2) (fun α hα => hlo.trans hα.1) hW1 hV
    (F0 := physF0) (U := physU) (FU := physFU) (s := phase β)
    (p2lo := physP2 + (β / a1Q) * physDU2) (s' := oneS β) (β := β) nearData.hF0
    ?_ ?_ hS hp2 hs hs' nearData.hole hQ
  · intro α hα
    unfold phase phiS
    have h0 : 0 ≤ (physF0 : ℝ) := by norm_num [physF0]
    linarith only [mul_le_mul_of_nonneg_left hα.2 h0]
  · intro α hα
    unfold oneS omS
    linarith only [hα.2]

theorem low_all (ι : Mode) {Q : Test} (hQ : ∀ N p m x y s, Q N p m x y s → frac N m ∈ Icc (0:ℝ) (51/500)) : Low ι Q := by
  have hAB : (0:ℝ) < 51/500 := by norm_num
  obtain ⟨n,hn,h⟩ := net_cells hAB (S := fun α β => deficit ι β β + 1/10000 - deficit ι α β)
    (by unfold deficit wV; simp only [physNC,physFC,physRS,physNP,evalQ]; fun_prop)
    (fun α _ => by linarith)
  let R : Fin n → Test := fun i N _ m _ _ _ => frac N m ∈ Icc (cLo 0 (51/500) n i) (cHi 0 (51/500) n i)
  have all : ∀ i, Low ι (R i) := fun i => by
    have hsub := cell_sub i.2 hn hAB.le
    have hlh := cLo_le_cHi hAB.le hn i
    exact lowCell ι (hsub ⟨le_rfl,hlh⟩).1 hlh (hsub ⟨hlh,le_rfl⟩).2
      (fun α hα => sub_nonneg.mp (h i i.2 α hα)) (fun _ _ _ _ _ _ hr => hr)
  intro ε hε
  filter_upwards [eventually_all.mpr (fun i => all i ε hε)] with N hN
  intro p m hpm x y s hx hx0 hy hy0 hyG hs hzi hsi hcase hq
  obtain ⟨i,hi,hi'⟩ := cells_cover hAB hn (hQ N p m x y s hq)
  exact hN ⟨i,hi⟩ p m hpm x y s hx hx0 hy hy0 hyG hs hzi hsi hcase hi'

#print axioms low_all
end
end Astra.Tri
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

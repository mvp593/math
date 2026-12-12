/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.OptSlack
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
abbrev Low (ι : Option Mode) (Q : Test) := SelectedLowOrPick P58 (3 / 4) δc ((tQ : ℝ) + 16781998/100000000000) (58 * ((c2Q : ℝ) + (lit ι).σ)) Gd Q
abbrev Cmp (ι : Option Mode) (Q : Test) := SelectedComparisonOnPick P58 (3 / 4) δc ((tQ : ℝ) + 16781998/100000000000) (58 * ((c2Q : ℝ) + (lit ι).σ)) Gd Q

def frac (N m : ℕ) := (m:ℝ) / (P58.n N:ℝ)

theorem strict_low_on_cell {P : Parameters} [Shape58 P] (hg0 : gC0 P = 6 / 29) (hg1 : gC1 P = 47 / 29)
    {G : ℝ → Prop} {ζ γ : ℝ} (hζ : 0 ≤ ζ) {δ : ℝ → ℝ} {W : Set ℝ} {σ Δ : ℚ} (hΔ0 : 0 ≤ (Δ : ℝ))
    {nC fC rs np : ℝ} {residual nearCap : ℝ}
    (D : SecondTrialBoundsEnd P W (colCell P ζ γ) (nodeD P δ) ((tQ : ℝ) - Δ) residual nearCap
      ((c2Q : ℝ) + σ) G)
    (hres : residual = rs) (hnear : nearCap = np - Real.log 2)
    (hN : D.normCap ≤ nC) (hF : D.fieldCap ≤ fC)
    (hWγ : ∀ α ∈ W, α ≤ γ) (hW0 : ∀ α ∈ W, 0 ≤ α) (hW1 : ∀ α ∈ W, α ≤ 1)
    (hV : ∀ α ∈ W, wV nC fC rs np α ≤ σ * α + ((Δ:ℝ) - 16781998/100000000000))
    {F0 U FU s p2lo s' β : ℝ} (hF0 : F0 = testF 0)
    (hphi : ∀ α ∈ W, 0 ≤ phiS F0 U FU s α β)
    (hom : ∀ α ∈ W, 0 ≤ 5 / 6 * (48 / 58) - (1 - (1 - α + p2lo - s') / 2 + 1 / 1000))
    (hS : U + (β / a1Q) * FU ≤ ∑' k : ℕ, testT.F (k + 1) * D.p (k + 1))
    (hp2 : p2lo ≤ D.p 2)
    (hs : Real.sqrt (7877 / 10000 * ((Δ : ℝ) / 2)) ≤ s) (hs' : Real.sqrt (2 * ((Δ : ℝ) / 2)) ≤ s')
    (hole : PhaseHole)
    {Q : ∀ (N p m : ℕ), (Fin p → ℝ) → (Fin m → ℝ) → (Fin p → ℝ) → Prop}
    (hQ : ∀ N p m x y s, Q N p m x y s → ((m : ℝ) / (P.n N : ℝ)) ∈ W) :
    SelectedLowOrPick P ζ δ ((tQ : ℝ) + 16781998/100000000000) (58 * ((c2Q : ℝ) + σ)) G Q := by
  have hlo : (loQ : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num [loQ] at this ⊢; linarith
  subst hF0
  subst hres
  have hnp : np = nearCap + Real.log 2 := by linarith
  subst hnp
  refine selected_low_or_pick hζ hWγ D testT (nodeD_eq δ) (ξ := 1 / 1000) (d := 1) (Δ := fun _ => (Δ : ℝ))
    (by norm_num) one_pos ?_ ?_ ?_ (Filter.Eventually.of_forall fun N x hx => by simp [testT] at hx)
    (fun y _ hy => by simpa [testT] using hy.le) hQ
    (fun w e hinj h0 h1 _ hstat => pickWindow_of_phaseHole hole hinj h0 h1 e hstat)
  · intro α hα β' hβ'
    have hb := oldBound_budget_of_wV (P := P) hg0 hg1 (ℓ := Real.log 2) (β := β') rfl hlo (hV α hα)
    have e1 : (1 - α) * D.fieldCap ≤ (1 - α) * fC := mul_le_mul_of_nonneg_left hF (by linarith [hW1 α hα])
    unfold oldBound at hb ⊢
    have e : 58 * ((c2Q : ℝ) + σ) / 58 * α = ((c2Q : ℝ) + σ) * α := by ring
    rw [e]
    linarith
  · intro α hα
    have hsq : Real.sqrt (testT.H * ((Δ : ℝ) / 2)) ≤ s :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right testH_le (by positivity))).trans hs
    have := hphase_arith (F0 := testF 0) (U := U) (FU := FU) (s := s) (τ := β / a1Q) (α := α)
      (Hh := testT.H) (Δ := (Δ : ℝ)) hS hsq (hphi α hα) phase_rhs_le
    have h0 : testT.h₀ = 0 := rfl
    have hF : testT.F 0 = testF 0 := rfl
    simp only [h0, hF]
    simpa using this
  · intro α hα
    exact hone_arith hp2 hs' (hom α hα)

theorem lowCell (ι : Option Mode) {lo β : ℝ} (hlo : 0 ≤ lo) (hlh : lo ≤ β) (hhi : β ≤ 51/500)
    (hcell : ∀ α ∈ Icc lo β, deficit ι α β ≤ deficit ι β β + 1/40000)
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
      ((lit ι).σ : ℝ) * α + ((Δ:ℝ) - 16781998/100000000000) := fun α hα => by
    have h := hcell α hα
    unfold deficit at h hΔ'
    linarith only [h,hΔ']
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
  refine strict_low_on_cell P58_gC0 P58_gC1 (ζ := 3/4) (by norm_num) (γ := β) (W := Icc lo β) hΔ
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

theorem low_all (ι : Option Mode) {Q : Test} (hQ : ∀ N p m x y s, Q N p m x y s → frac N m ∈ Icc (0:ℝ) (51/500)) : Low ι Q := by
  have hAB : (0:ℝ) < 51/500 := by norm_num
  obtain ⟨n,hn,h⟩ := net_cells hAB (S := fun α β => deficit ι β β + 1/40000 - deficit ι α β)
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

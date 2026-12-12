/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.LiftData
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

theorem bare_on_cell {P : Parameters} [Shape58 P] {d : ℝ → ℝ} {G : ℝ → Prop} {gasI : ℝ}
    {anchI : Fin 2 → ℝ} (B : capSource.CapBundle Trunc.exact d G gasI anchI)
    (hang : ∀ σ, B.angCap σ ≤ kappa σ) (hgas : gasConst capSource ≤ gasI)
    (hgasB : B.gasICap ≤ gasConst capSource) (hM : markCap B ≤ -976 / 1000)
    {da0 da1 dv0 dv1 : ℕ → ℝ} {K : ℕ} (ha0 : ∀ k, K ≤ k → da0 k = 0) (ha1 : ∀ k, K ≤ k → da1 k = 0)
    (hv0 : ∀ k, K ≤ k → dv0 k = 0) (hv1 : ∀ k, K ≤ k → dv1 k = 0)
    (l : SigLits) (hI1 : anchorVal 0 + gasConst capSource ≤ l.I1)
    (hL0 : 2 * barrierInner (aT capSource 0) da0 + barrierInner (aV capSource 0) dv0 ≤ l.L0)
    (hL1 : 2 * barrierInner (aT capSource 0) da1 + barrierInner (aV capSource 0) dv1 ≤ l.L1)
    (hQ00 : barrierInner da0 da0 + barrierInner dv0 dv0 / 2 ≤ l.Q00)
    (hQ01 : barrierInner da0 da1 + barrierInner dv0 dv1 / 2 ≤ l.Q01)
    (hQ11 : barrierInner da1 da1 + barrierInner dv1 dv1 / 2 ≤ l.Q11)
    {τ γ r c J ζ : ℝ} (hτ : 0 ≤ τ) (hζ : 0 ≤ ζ) (hγ0 : 0 ≤ γ)
    (hrc : ∀ x ∈ CapSource.rowDom, capSource.freeRow Trunc.exact 0 x + fRm da0 da1 dv0 dv1 τ x ≤ r)
    (hcc : ∀ s ∈ Ioo (0 : ℝ) 1, capSource.colField 0 s + fCm dv0 dv1 τ s +
      γ * Real.log (1 + ζ * s) ≤ c)
    (hJ : l.I1 + (l.L0 + l.Q00) + τ * (l.L1 + 2 * l.Q01) + τ ^ 2 * l.Q11 ≤ J)
    {W : Set ℝ} (hW0 : ∀ α ∈ W, 0 ≤ α) (hW1 : ∀ α ∈ W, α ≤ 51 / 500) (hWγ : ∀ α ∈ W, α ≤ γ)
    (hV : ∀ α ∈ W, sigV (J + 16781998/100000000000) r c α ≤ l.σ * α)
    {δ : ℝ → ℝ} (hdδ : ∀ u, d u = δ (realCoordinateInv u) / 58)
    (hG : ∀ y, G y → (0 < y → y ∈ CapSource.ordDom Sign.pos) ∧
      (y < 0 → -y ∈ CapSource.ordDom Sign.neg))
    {Q : ∀ (N p m : ℕ), (Fin p → ℝ) → (Fin m → ℝ) → (Fin p → ℝ) → Prop}
    (hQ : ∀ N p m x y s, Q N p m x y s → ((m : ℝ) / (P.n N : ℝ)) ∈ W) :
    SelectedComparisonOnPick P ζ δ ((tQ : ℝ) + 16781998/100000000000) (58 * ((c2Q : ℝ) + l.σ)) G Q := by
  obtain ⟨K0, hK0, hb0⟩ := anchor_moment_bound (ref_cell capSource_admissible 0) (colCell_capSource 0)
  have hA0 : ∀ k, k ≠ 0 → |aT capSource 0 k| ≤ K0 / k := fun k hk => (hb0 k hk).1
  have hV0 : ∀ k, k ≠ 0 → |aV capSource 0 k| ≤ K0 / k := fun k hk => (hb0 k hk).2
  have hwa : ∀ k, K ≤ k → da0 k + τ * da1 k = 0 := fun k hk => by simp [ha0 k hk, ha1 k hk]
  have hwv : ∀ k, K ≤ k → dv0 k + τ * dv1 k = 0 := fun k hk => by simp [hv0 k hk, hv1 k hk]
  obtain ⟨Ca, hCa0, hCa⟩ := finsupp_moment hwa
  obtain ⟨Cv, hCv0, hCv⟩ := finsupp_moment hwv
  have hmA : ∀ k, k ≠ 0 → |aT capSource 0 k + (da0 k + τ * da1 k)| ≤ (K0 + Ca + Cv) / k := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    have := hA0 k hk; have := hCa k hk
    calc _ ≤ |aT capSource 0 k| + |da0 k + τ * da1 k| := abs_add_le _ _
      _ ≤ K0 / k + Ca / k := add_le_add (hA0 k hk) (hCa k hk)
      _ ≤ _ := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hk0.le
  have hmV : ∀ k, k ≠ 0 → |aV capSource 0 k + (dv0 k + τ * dv1 k)| ≤ (K0 + Ca + Cv) / k := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    calc _ ≤ |aV capSource 0 k| + |dv0 k + τ * dv1 k| := abs_add_le _ _
      _ ≤ K0 / k + Cv / k := add_le_add (hV0 k hk) (hCv k hk)
      _ ≤ _ := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hk0.le
  have sTa := (summable_of_moment_bound hA0).1
  have sTv := (summable_of_moment_bound hV0).1
  refine selected_comparison capSource_admissible foldSeed_capSource colCell_capSource B hang hgas 0
    (A := fun k => aT capSource 0 k + (da0 k + τ * da1 k))
    (V := fun k => aV capSource 0 k + (dv0 k + τ * dv1 k))
    (fR := fRm da0 da1 dv0 dv1 τ) (fC := fCm dv0 dv1 τ) (K := K0 + Ca + Cv) hmA hmV ?_ ?_ ?_ ?_
    hζ hγ0 hrc hcc (I := anchorIntercept (aB capSource 0) (fun k => aT capSource 0 k + (da0 k + τ * da1 k))
      (fun k => aV capSource 0 k + (dv0 k + τ * dv1 k))) le_rfl hWγ ?_ hdδ hG hQ
  · intro x hx hx0
    have hx1 : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
    unfold anchorRowField fRm
    rw [T_add' hA0 hCa hx1, S_add' hV0 hCv hx1]
    ring
  · intro s hs
    have hs1 : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le.trans' (by linarith [hs.1]) , hs.2.le⟩
    unfold anchorColumnField fCm
    rw [T_add' hV0 hCv hs1]
    ring
  · obtain ⟨Ma, -, hMa⟩ := trial_bound hCa
    obtain ⟨Mv, -, hMv⟩ := trial_bound hCv
    refine ⟨2 * Ma + Mv, fun x hx => ?_⟩
    have hx1 : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    have h1 := (hMa x hx1).1
    have h2 := (hMv x hx1).2
    unfold fRm
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · obtain ⟨Mv, -, hMv⟩ := trial_bound hCv
    refine ⟨2 * Mv, fun x hx => ?_⟩
    have hx1 : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2.le⟩
    have h1 := (hMv x hx1).1
    unfold fCm
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2]
  · intro α hα
    have hI := hI_move (aB capSource 0) (a := aT capSource 0) (v := aV capSource 0)
      (summable_of_moment_bound hA0).2 (summable_of_moment_bound hV0).2 ha0 ha1 hv0 hv1 hτ hL0 hL1
      hQ00 hQ01 hQ11
    have hanch : anchorVal 0 = anchorIntercept (aB capSource 0) (aT capSource 0) (aV capSource 0) := rfl
    have hJ' : anchorIntercept (aB capSource 0) (fun k => aT capSource 0 k + (da0 k + τ * da1 k))
        (fun k => aV capSource 0 k + (dv0 k + τ * dv1 k)) + B.gasICap ≤ J := by
      rw [hanch] at hI1
      linarith [hI, hI1, hgasB, hJ]
    have := hbud_of_sigV B (aB_zero) (hW0 α hα) (hW1 α hα) hM
      (I := anchorIntercept (aB capSource 0) (fun k => aT capSource 0 k + (da0 k + τ * da1 k))
        (fun k => aV capSource 0 k + (dv0 k + τ * dv1 k)) + 16781998/100000000000) (J := J+16781998/100000000000)
      (by linarith only [hJ']) (hV α hα)
    have e : 58 * ((c2Q : ℝ) + l.σ) * α / 58 = ((c2Q : ℝ) + l.σ) * α := by ring
    rw [e]
    unfold capBudget at this ⊢
    linarith only [this]

section CmpSec

variable {P : Parameters} [Shape58 P] {G : ℝ → Prop} {δ : ℝ → ℝ} {gasI : ℝ} {anchI : Fin 2 → ℝ}
  (B : capSource.CapBundle Trunc.exact (nodeD P δ) G gasI anchI)
  (hang : ∀ σ, B.angCap σ ≤ kappa σ) (hgas : gasConst capSource ≤ gasI)
  (hgasB : B.gasICap ≤ gasConst capSource) (hM : markCap B ≤ -976 / 1000)
  {da0 da1 dv0 dv1 : ℕ → ℝ} {K : ℕ} (ha0 : ∀ k, K ≤ k → da0 k = 0) (ha1 : ∀ k, K ≤ k → da1 k = 0)
  (hv0 : ∀ k, K ≤ k → dv0 k = 0) (hv1 : ∀ k, K ≤ k → dv1 k = 0)
  (l : SigLits) (hI1 : anchorVal 0 + gasConst capSource ≤ l.I1)
  (hL0 : 2 * barrierInner (aT capSource 0) da0 + barrierInner (aV capSource 0) dv0 ≤ l.L0)
  (hL1 : 2 * barrierInner (aT capSource 0) da1 + barrierInner (aV capSource 0) dv1 ≤ l.L1)
  (hQ00 : barrierInner da0 da0 + barrierInner dv0 dv0 / 2 ≤ l.Q00)
  (hQ01 : barrierInner da0 da1 + barrierInner dv0 dv1 / 2 ≤ l.Q01)
  (hQ11 : barrierInner da1 da1 + barrierInner dv1 dv1 / 2 ≤ l.Q11)
  {ζ : ℝ} (hζ : 0 ≤ ζ)
  (R0 : ∀ x ∈ CapSource.rowDom, capSource.freeRow Trunc.exact 0 x + fRm da0 da1 dv0 dv1 0 x ≤ l.c0R)
  (R1 : ∀ x ∈ CapSource.rowDom, capSource.freeRow Trunc.exact 0 x + fRm da0 da1 dv0 dv1 1 x ≤ l.c1R)
  (C0 : ∀ s ∈ Ioo (0 : ℝ) 1, capSource.colField 0 s + fCm dv0 dv1 0 s ≤ l.c0C)
  (C1 : ∀ s ∈ Ioo (0 : ℝ) 1, capSource.colField 0 s + fCm dv0 dv1 1 s +
    (aeQ : ℝ) * Real.log (1 + ζ * s) ≤ l.c1C)
  (C2 : ∀ s ∈ Ioo (0 : ℝ) 1, capSource.colField 0 s + fCm dv0 dv1 1 s +
    (a1Q : ℝ) * Real.log (1 + ζ * s) ≤ l.c2C)
  (hG : ∀ y, G y → (0 < y → y ∈ CapSource.ordDom Sign.pos) ∧ (y < 0 → -y ∈ CapSource.ordDom Sign.neg))

include B hang hgas hgasB hM ha0 ha1 hv0 hv1 hI1 hL0 hL1 hQ00 hQ01 hQ11 hζ R0 R1 C0 C1 C2 hG

/-- The comparison bound on a cell of the first signed piece `[0, α_e]` (right end `hi`, `τ = hi/α_e`). -/
theorem bare1 {lo hi : ℝ} (hlo : 0 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ aeQ)
    (hV : ∀ α ∈ Icc lo hi, sigV (sigJ1 l hi + 16781998/100000000000) (sigR1 l hi) (sigC1 l hi) α ≤ l.σ * α)
    {Q : ∀ (N p m : ℕ), (Fin p → ℝ) → (Fin m → ℝ) → (Fin p → ℝ) → Prop}
    (hQ : ∀ N p m x y s, Q N p m x y s → ((m : ℝ) / (P.n N : ℝ)) ∈ Icc lo hi) :
    SelectedComparisonOnPick P ζ δ ((tQ : ℝ) + 16781998/100000000000) (58 * ((c2Q : ℝ) + l.σ)) G Q := by
  have hae : (0 : ℝ) < aeQ := by norm_num [aeQ]
  have hτ0 : 0 ≤ hi / aeQ := div_nonneg (hlo.trans hlh) hae.le
  have hτ1 : hi / aeQ ≤ 1 := by rw [div_le_one hae]; exact hhi
  have hγ : (hi / aeQ) * aeQ = hi := by field_simp
  have hae1 : (aeQ : ℝ) ≤ 51 / 500 := by norm_num [aeQ]
  refine bare_on_cell B hang hgas hgasB hM ha0 ha1 hv0 hv1 l hI1 hL0 hL1 hQ00 hQ01 hQ11 (τ := hi / aeQ)
    (γ := hi) (r := (1 - hi / aeQ) * l.c0R + (hi / aeQ) * l.c1R)
    (c := (1 - hi / aeQ) * l.c0C + (hi / aeQ) * l.c1C) (J := sigJ1 l hi) hτ0 hζ (hlo.trans hlh)
    (rowChord ha0 ha1 hv0 hv1 R0 R1 hτ0 hτ1) ?_ ?_ (W := Icc lo hi) (fun α hα => hlo.trans hα.1)
    (fun α hα => hα.2.trans (hhi.trans hae1)) (fun α hα => hα.2) ?_ (nodeD_eq δ) hG hQ
  · have := colChord1 hv0 hv1 (ζ := ζ) C0 C1 hτ0 hτ1
    rw [hγ] at this
    exact this
  · unfold sigJ1; apply le_of_eq; ring
  · intro α hα
    have := hV α hα
    unfold sigR1 sigC1 at this
    convert this using 2 <;> ring

/-- The comparison bound on a cell of the second signed piece `[α_e, α₁]` (`τ = 1`, `γ = hi`). -/
theorem bare2 {lo hi : ℝ} (hlo : (aeQ : ℝ) ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ a1Q)
    (hV : ∀ α ∈ Icc lo hi, sigV (sigJ2 l + 16781998/100000000000) l.c1R (sigC2 l hi) α ≤ l.σ * α)
    {Q : ∀ (N p m : ℕ), (Fin p → ℝ) → (Fin m → ℝ) → (Fin p → ℝ) → Prop}
    (hQ : ∀ N p m x y s, Q N p m x y s → ((m : ℝ) / (P.n N : ℝ)) ∈ Icc lo hi) :
    SelectedComparisonOnPick P ζ δ ((tQ : ℝ) + 16781998/100000000000) (58 * ((c2Q : ℝ) + l.σ)) G Q := by
  have hae : (0 : ℝ) < aeQ := by norm_num [aeQ]
  have ha1Q : (a1Q : ℝ) = 51 / 500 := by norm_num [a1Q]
  have hlo0 : 0 ≤ lo := hae.le.trans hlo
  refine bare_on_cell B hang hgas hgasB hM ha0 ha1 hv0 hv1 l hI1 hL0 hL1 hQ00 hQ01 hQ11 (τ := 1)
    (γ := hi) (r := l.c1R) (c := l.c1C + ((hi - aeQ) / ((a1Q : ℝ) - aeQ)) * (l.c2C - l.c1C))
    (J := sigJ2 l) zero_le_one hζ (hlo0.trans hlh) ?_ ?_ ?_ (W := Icc lo hi) (fun α hα => hlo0.trans hα.1)
    (fun α hα => hα.2.trans (hhi.trans (le_of_eq ha1Q))) (fun α hα => hα.2) ?_ (nodeD_eq δ) hG hQ
  · have := rowChord ha0 ha1 hv0 hv1 R0 R1 zero_le_one le_rfl
    simpa using this
  · exact colChord2 C1 C2 (hlo.trans hlh) hhi
  · unfold sigJ2; apply le_of_eq; ring
  · intro α hα
    have := hV α hα
    unfold sigC2 at this
    exact this

end CmpSec
#print axioms bare1
#print axioms bare2
end
end Astra.Tri
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

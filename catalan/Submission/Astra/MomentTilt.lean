/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Moment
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

def adj (τ α : ℝ) := -40 / 1000000 + 262 / 1000000 * τ - 673 / 100000 * α

theorem da_cut : ∀ k, 3 ≤ k → da k = 0 := fun k => trialSeqOf_support [-32,9] 12800 (k := k)
theorem dv_cut : ∀ k, 3 ≤ k → dv k = 0 := fun k => trialSeqOf_support [64,-36] 12800 (k := k)

private theorem inner2 (u : ℕ → ℝ) (a b : ℤ) :
    barrierInner u (trialSeqOf [a,b] 12800) = u 1 * a / 12800 + u 2 * b / 25600 := by
  rw [barrierInner_trial]
  norm_num [Finset.sum_range_succ, List.getD]
  ring

theorem tilt_cost (τ : ℝ) (ht : 0 ≤ τ) :
    2 * barrierInner (fun k => aT capSource 0 k + (da0S k + τ * da1S k)) da +
    barrierInner (fun k => aV capSource 0 k + (dv0S k + τ * dv1S k)) dv +
    barrierTrialNormSq da + barrierTrialNormSq dv / 2 ≤ -6779 / 1000000 + 262 / 1000000 * τ := by
  have h := lin_ref
  rw [barrierTrialNormSq_eq_inner, barrierTrialNormSq_eq_inner]
  unfold da dv at h ⊢
  simp only [inner2] at h ⊢
  rw [show da0S 1 = ((-13017218 : ℤ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) by rfl]
  rw [show da0S 2 = ((63867943 : ℤ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) by rfl]
  rw [show da1S 1 = ((-15484165531 : ℤ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) by rfl]
  rw [show da1S 2 = ((5596938571 : ℤ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) by rfl]
  rw [show dv0S 1 = ((25473410 : ℤ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) by rfl]
  rw [show dv0S 2 = ((48815882 : ℤ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) by rfl]
  rw [show dv1S 1 = ((33790556183 : ℤ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) by rfl]
  rw [show dv1S 2 = ((-26639715636 : ℤ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) by rfl]
  norm_num [trialSeqOf, List.getD] at h ⊢
  linarith only [h, ht]

private theorem T2 (x : ℝ) {u : ℕ → ℝ} (h : ∀ k, 3 ≤ k → u k = 0) :
    barrierTrialT u x = u 1 * x + u 2 * (2*x^2-1) / 2 := by
  unfold barrierTrialT
  rw [tsum_eq_sum (s := Finset.range 2) (fun k hk => by
    rw [Finset.mem_range] at hk; rw [h _ (by omega)]; simp)]
  norm_num [Finset.sum_range_succ, Polynomial.Chebyshev.T_two]

private theorem S2 (x : ℝ) : barrierTrialS dv x = dv 1 * x + dv 2 * x^2 / 2 := by
  unfold barrierTrialS
  rw [tsum_eq_sum (s := Finset.range 2) (fun k hk => by
    rw [Finset.mem_range] at hk; rw [dv_cut _ (by omega)]; simp)]
  norm_num [Finset.sum_range_succ]

private theorem row2 (x : ℝ) : -2 * barrierTrialT da x - barrierTrialS dv x = 9 / 12800 := by
  rw [T2 x da_cut, S2]
  norm_num [da, dv, trialSeqOf, List.getD]
  ring

private theorem col2 (s : ℝ) : 2 * barrierTrialT dv s = F s / 100 + 9 / 3200 := by
  rw [T2 s dv_cut]
  norm_num [F, dv, trialSeqOf, List.getD]
  ring

private theorem add_bound {A B : ℕ → ℝ} {K L : ℝ}
    (hA : ∀ k, k ≠ 0 → |A k| ≤ K / k) (hB : ∀ k, k ≠ 0 → |B k| ≤ L / k) :
    ∀ k : ℕ, k ≠ 0 → |A k + B k| ≤ (K + L) / k := fun k hk => by
  rw [add_div]
  exact (abs_add_le _ _).trans (add_le_add (hA k hk) (hB k hk))

private theorem shift_arith {ν α τ p Z I I' : ℝ} (R C L M D ε : ℝ)
    (hν : 0 < ν) (hα : 0 ≤ α) (hp : p = ν * (1 - α)) (hZ : Z ≤ 322 / 1000 * p)
    (hc : I' ≤ I + (-6779 / 1000000 + 262 / 1000000 * τ)) :
    I' - D + (R + p * (9 / 12800)) / ν + (C + (Z / 100 + p * (9 / 3200))) / ν - L - M + ε / 4 ≤
    I - D + R / ν + C / ν - L - M + (ε / 4 + adj τ α) := by
  have h1 : Z / 100 / ν ≤ 322 / 100000 * (1 - α) := by
    rw [div_le_iff₀ hν]; rw [hp] at hZ; linarith only [hZ]
  have h2 : p * (9 / 12800) / ν = (1 - α) * (9 / 12800) := by rw [hp]; field_simp
  have h3 : p * (9 / 3200) / ν = (1 - α) * (9 / 3200) := by rw [hp]; field_simp
  simp only [add_div, adj]
  linarith only [hc, h1, h2, h3, hα]

theorem tilt_tangent (b : ℝ) {A V : ℕ → ℝ} {K τ : ℝ}
    (hA : ∀ k, k ≠ 0 → |A k| ≤ K / k) (hV : ∀ k, k ≠ 0 → |V k| ≤ K / k)
    (hc : 2 * barrierInner A da + barrierInner V dv + barrierTrialNormSq da +
      barrierTrialNormSq dv / 2 ≤ -6779 / 1000000 + 262 / 1000000 * τ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∀ (p : ℕ), (p : ℝ) ≤ ν →
      ∀ (x s : Fin p → ℝ), (∀ i, x i ∈ Ioo (-1 : ℝ) 1) → (∀ j, s j ∈ Ioo (0 : ℝ) 1) →
      Function.Injective x → Function.Injective s → (∑ i, F (s i)) ≤ 322 / 1000 * p →
      ∀ α : ℝ, 0 ≤ α → (p : ℝ) = ν * (1 - α) →
      pinOffDiagonalInteraction ν 1 x s ≤
        anchorIntercept b A V - (3 / 2 : ℝ) * ((p : ℝ) / ν - b) ^ 2 * Real.log 2 +
          (∑ i, anchorRowField b A V (x i)) / ν + (∑ j, anchorColumnField b V (s j)) / ν -
          (∑ i, Real.log (1 - x i)) / (2 * ν ^ 2) - (∑ j, Real.log (1 - s j)) / ν ^ 2 +
          (ε / 4 + adj τ α) := by
  obtain ⟨Ka, _, ha⟩ := finsupp_moment da_cut
  obtain ⟨Kv, _, hv⟩ := finsupp_moment dv_cut
  have h1 := summable_of_moment_bound (u := fun k => A k + da k) (add_bound hA ha)
  have h2 := summable_of_moment_bound (u := fun k => V k + dv k) (add_bound hV hv)
  obtain ⟨n,hn,ht⟩ := free_pin_anchor_tangent b (fun k => A k + da k) (fun k => V k + dv k) h1.1 h2.1 h1.2 h2.2 (ε := ε / 4) (by positivity)
  refine ⟨n,hn,?_⟩
  intro ν hν p hp x s hx hs hxi hsi hF α hα he
  have hν0 := hn.trans_le hν
  have hR : ∀ i, anchorRowField b (fun k => A k + da k) (fun k => V k + dv k) (x i) =
      anchorRowField b A V (x i) + 9 / 12800 := by
    intro i
    have hi := abs_le.mpr ⟨(hx i).1.le,(hx i).2.le⟩
    unfold anchorRowField
    rw [T_add' hA ha hi, S_add' hV hv hi]
    linarith only [row2 (x i)]
  have hC : ∀ i, anchorColumnField b (fun k => V k + dv k) (s i) =
      anchorColumnField b V (s i) + (F (s i) / 100 + 9 / 3200) := by
    intro i
    have hi : |s i| ≤ 1 := by rw [abs_of_pos (hs i).1]; exact (hs i).2.le
    unfold anchorColumnField
    rw [T_add' hV hv hi]
    linarith only [col2 (s i)]
  refine (ht ν hν p hp x s hx hs hxi hsi).trans ?_
  simp only [hR, hC, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_div]
  refine shift_arith _ _ _ _ _ ε hν0 hα he hF ?_
  unfold anchorIntercept
  rw [barrierTrialNormSq_add (summable_of_moment_bound hA).2 da_cut,
    barrierTrialNormSq_add (summable_of_moment_bound hV).2 dv_cut]
  linarith only [hc]

#print axioms tilt_tangent
#print axioms tilt_cost
end
end Astra.Mom
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

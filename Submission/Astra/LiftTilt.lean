/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Tri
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

def adj (ι : Mode) (τ α : ℝ) : ℝ := match ι with
  | .low => -51 / 1000000 + 347 / 1000000 * τ - 878 / 100000 * α
  | .med => -704 / 100000000 + 174 / 1000000 * τ - 4421 / 1000000 * α

def offset (ι : Mode) (τ : ℝ) := adj ι τ 0 - scale ι * (threshold ι + 5/8)

theorem da_cut (ι : Mode) : ∀ k, 4 ≤ k → da ι k = 0 :=
  fun k => trialSeqOf_support [-2645,1000,-129] (D ι) (k := k)
theorem dv_cut (ι : Mode) : ∀ k, 4 ≤ k → dv ι k = 0 :=
  fun k => trialSeqOf_support [5032,-4000,1032] (D ι) (k := k)

private theorem inner3 (u : ℕ → ℝ) (a b c : ℤ) (d : ℕ) :
    barrierInner u (trialSeqOf [a,b,c] d) =
    u 1 * ((a:ℝ) / d) + u 2 * ((b:ℝ) / d) / 2 + u 3 * ((c:ℝ) / d) / 3 := by
  rw [barrierInner_trial]
  norm_num [Finset.sum_range_succ, List.getD]

theorem tilt_cost (ι : Mode) (τ : ℝ) (ht : 0 ≤ τ) :
    2 * barrierInner (fun k => aT capSource 0 k + (Astra.Lift.amended k + τ * da1S k)) (da ι) +
    barrierInner (fun k => aV capSource 0 k + (dv0S k + τ * dv1S k)) (dv ι) +
    barrierTrialNormSq (da ι) + barrierTrialNormSq (dv ι) / 2 ≤ offset ι τ := by
  have h := lin_ref ι
  rw [barrierTrialNormSq_eq_inner, barrierTrialNormSq_eq_inner]
  unfold da dv at h ⊢
  simp only [inner3] at h ⊢
  rw [show Astra.Lift.amended 1 = ((-22298758 : ℤ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) by rfl]
  rw [show Astra.Lift.amended 2 = ((88548539 : ℤ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) by rfl]
  rw [show da1S 1 = ((-15484165531 : ℤ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) by rfl]
  rw [show da1S 2 = ((5596938571 : ℤ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) by rfl]
  rw [show dv0S 1 = ((25473410 : ℤ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) by rfl]
  rw [show dv0S 2 = ((48815882 : ℤ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) by rfl]
  rw [show dv1S 1 = ((33790556183 : ℤ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) by rfl]
  rw [show dv1S 2 = ((-26639715636 : ℤ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) by rfl]
  rw [show Astra.Lift.amended 3 = ((42633384 : ℤ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) by rfl]
  rw [show da1S 3 = ((1384126757 : ℤ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) by rfl]
  rw [show dv0S 3 = ((-115712906 : ℤ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) by rfl]
  rw [show dv1S 3 = ((-16168369275 : ℤ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) by rfl]
  cases ι <;> norm_num [trialSeqOf, List.getD, D, scale, threshold, adj, offset] at h ⊢ <;>
    linarith only [h, ht]

private theorem T3 (x : ℝ) {u : ℕ → ℝ} (h : ∀ k, 4 ≤ k → u k = 0) :
    barrierTrialT u x = u 1 * x + u 2 * (2*x^2-1) / 2 + u 3 * (4*x^3-3*x) / 3 := by
  unfold barrierTrialT
  rw [tsum_eq_sum (s := Finset.range 3) (fun k hk => by
    rw [Finset.mem_range] at hk; rw [h _ (by omega)]; simp)]
  have ht : Polynomial.Chebyshev.T ℝ 3 = 2 * Polynomial.X * Polynomial.Chebyshev.T ℝ 2 - Polynomial.X := by
    simpa using Polynomial.Chebyshev.T_add_one ℝ 2
  norm_num [Finset.sum_range_succ, ht, Polynomial.Chebyshev.T_two]
  left; ring

private theorem S3 (ι : Mode) (x : ℝ) : barrierTrialS (dv ι) x =
    dv ι 1 * x + dv ι 2 * x^2 / 2 + dv ι 3 * x^3 / 3 := by
  unfold barrierTrialS
  rw [tsum_eq_sum (s := Finset.range 3) (fun k hk => by
    rw [Finset.mem_range] at hk; rw [dv_cut ι _ (by omega)]; simp)]
  norm_num [Finset.sum_range_succ]

private theorem row3 (ι : Mode) (x : ℝ) :
    -2 * barrierTrialT (da ι) x - barrierTrialS (dv ι) x = scale ι / 8 := by
  rw [T3 x (da_cut ι), S3]
  cases ι <;> norm_num [da, dv, D, scale, trialSeqOf, List.getD] <;> ring

private theorem col3 (ι : Mode) (s : ℝ) :
    2 * barrierTrialT (dv ι) s = F s * scale ι + scale ι / 2 := by
  rw [T3 s (dv_cut ι)]
  cases ι <;> norm_num [F, dv, D, scale, trialSeqOf, List.getD] <;> ring

private theorem add_bound {A B : ℕ → ℝ} {K L : ℝ}
    (hA : ∀ k, k ≠ 0 → |A k| ≤ K / k) (hB : ∀ k, k ≠ 0 → |B k| ≤ L / k) :
    ∀ k : ℕ, k ≠ 0 → |A k + B k| ≤ (K + L) / k := fun k hk => by
  rw [add_div]
  exact (abs_add_le _ _).trans (add_le_add (hA k hk) (hB k hk))

private theorem shift_arith (ι : Mode) {ν α τ p Z I I' : ℝ} (R C L M D ε : ℝ)
    (hν : 0 < ν) (hα : 0 ≤ α) (hp : p = ν * (1 - α)) (hZ : Z ≤ threshold ι * p)
    (hc : I' ≤ I + offset ι τ) :
    I' - D + (R + p * (scale ι / 8)) / ν + (C + (Z * scale ι + p * (scale ι / 2))) / ν - L - M + ε / 4 ≤
    I - D + R / ν + C / ν - L - M + (ε / 4 + adj ι τ α) := by
  have h1 : Z * scale ι / ν ≤ threshold ι * scale ι * (1 - α) := by
    rw [div_le_iff₀ hν]; rw [hp] at hZ
    linarith only [mul_le_mul_of_nonneg_right hZ (show 0 ≤ scale ι by cases ι <;> norm_num [scale])]
  have h2 : p * (scale ι / 8) / ν = (1 - α) * (scale ι / 8) := by rw [hp]; field_simp
  have h3 : p * (scale ι / 2) / ν = (1 - α) * (scale ι / 2) := by rw [hp]; field_simp
  simp only [add_div]
  cases ι <;> norm_num [offset,adj,scale,threshold] at h1 h2 h3 hc ⊢ <;>
    linarith only [hc,h1,h2,h3,hα]

theorem tilt_tangent (ι : Mode) (b : ℝ) {A V : ℕ → ℝ} {K τ : ℝ}
    (hA : ∀ k, k ≠ 0 → |A k| ≤ K / k) (hV : ∀ k, k ≠ 0 → |V k| ≤ K / k)
    (hc : 2 * barrierInner A (da ι) + barrierInner V (dv ι) + barrierTrialNormSq (da ι) +
      barrierTrialNormSq (dv ι) / 2 ≤ offset ι τ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∀ (p : ℕ), (p : ℝ) ≤ ν →
      ∀ (x s : Fin p → ℝ), (∀ i, x i ∈ Ioo (-1 : ℝ) 1) → (∀ j, s j ∈ Ioo (0 : ℝ) 1) →
      Function.Injective x → Function.Injective s → (∑ i, F (s i)) ≤ threshold ι * p →
      ∀ α : ℝ, 0 ≤ α → (p : ℝ) = ν * (1 - α) →
      pinOffDiagonalInteraction ν 1 x s ≤
        anchorIntercept b A V - (3 / 2 : ℝ) * ((p : ℝ) / ν - b) ^ 2 * Real.log 2 +
          (∑ i, anchorRowField b A V (x i)) / ν + (∑ j, anchorColumnField b V (s j)) / ν -
          (∑ i, Real.log (1 - x i)) / (2 * ν ^ 2) - (∑ j, Real.log (1 - s j)) / ν ^ 2 +
          (ε / 4 + adj ι τ α) := by
  obtain ⟨Ka, _, ha⟩ := finsupp_moment (da_cut ι)
  obtain ⟨Kv, _, hv⟩ := finsupp_moment (dv_cut ι)
  have h1 := summable_of_moment_bound (u := fun k => A k + (da ι) k) (add_bound hA ha)
  have h2 := summable_of_moment_bound (u := fun k => V k + (dv ι) k) (add_bound hV hv)
  obtain ⟨n,hn,ht⟩ := free_pin_anchor_tangent b (fun k => A k + (da ι) k) (fun k => V k + (dv ι) k) h1.1 h2.1 h1.2 h2.2 (ε := ε / 4) (by positivity)
  refine ⟨n,hn,?_⟩
  intro ν hν p hp x s hx hs hxi hsi hF α hα he
  have hν0 := hn.trans_le hν
  have hR : ∀ i, anchorRowField b (fun k => A k + (da ι) k) (fun k => V k + (dv ι) k) (x i) =
      anchorRowField b A V (x i) + scale ι / 8 := by
    intro i
    have hi := abs_le.mpr ⟨(hx i).1.le,(hx i).2.le⟩
    unfold anchorRowField
    rw [T_add' hA ha hi, S_add' hV hv hi]
    linarith only [row3 ι (x i)]
  have hC : ∀ i, anchorColumnField b (fun k => V k + (dv ι) k) (s i) =
      anchorColumnField b V (s i) + (F (s i) * scale ι + scale ι / 2) := by
    intro i
    have hi : |s i| ≤ 1 := by rw [abs_of_pos (hs i).1]; exact (hs i).2.le
    unfold anchorColumnField
    rw [T_add' hV hv hi]
    linarith only [col3 ι (s i)]
  refine (ht ν hν p hp x s hx hs hxi hsi).trans ?_
  simp only [hR, hC, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul]
  refine shift_arith ι _ _ _ _ _ ε hν0 hα he hF ?_
  unfold anchorIntercept
  rw [barrierTrialNormSq_add (summable_of_moment_bound hA).2 (da_cut ι),
    barrierTrialNormSq_add (summable_of_moment_bound hV).2 (dv_cut ι)]
  linarith only [hc]

#print axioms tilt_tangent
#print axioms tilt_cost
end
end Astra.Tri
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

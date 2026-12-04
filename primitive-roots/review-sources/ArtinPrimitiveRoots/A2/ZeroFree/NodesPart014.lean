import ArtinPrimitiveRoots.A2.ZeroFree.NodesPart013

/-!
# Section 6: conductor growth, convexity, and zero detection
-/

set_option autoImplicit false

open NumberField IsDedekindDomain
open NumberField.Units Filter MeasureTheory Asymptotics
open scoped Classical
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

open scoped ComplexOrder
open Metric Set Complex
open scoped Topology
set_option maxHeartbeats 1000000
namespace Proofs.A2Z1
open Metric Set Complex
open scoped Topology

/-- A centered closed-disk form of Borel--Carathéodory, including the zero-margin case. -/
theorem borel_caratheodory_centered {f : ℂ → ℂ} {c : ℂ} {R r M : ℝ}
    (hR : 0 < R) (hr : 0 ≤ r) (hsmall : r < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R))
    (hRe : ∀ z ∈ Metric.closedBall c R, (f z).re ≤ M) :
    ∀ z ∈ Metric.closedBall c r,
      ‖f z - f c‖ ≤ (2 * r / (R - r)) * (M - (f c).re) := by
  have hfc : (f c).re ≤ M := hRe c (by simp [Metric.mem_closedBall, hR.le])
  let d : ℝ := M - (f c).re
  let q : ℝ := 2 * r / (R - r)
  have hd : 0 ≤ d := sub_nonneg.mpr hfc
  let g : ℂ → ℂ := fun w => f w - f c
  have hfd : DifferentiableOn ℂ f (Metric.ball c R) :=
    hf.differentiableOn.mono Metric.ball_subset_closedBall
  have hgd : DifferentiableOn ℂ g (Metric.ball c R) := hfd.sub_const (f c)
  intro z hz
  by_cases hr0 : r = 0
  · have hdist : dist z c = 0 := by
      apply le_antisymm
      · simpa [hr0] using hz
      · exact dist_nonneg
    have hzc : z = c := dist_eq_zero.mp hdist
    simp [hzc, hr0]
  · have hrpos : 0 < r := lt_of_le_of_ne hr (by
      intro h
      exact hr0 h.symm)
    have hqpos : 0 < q := by
      dsimp [q]
      exact div_pos (mul_pos (by norm_num) hrpos) (sub_pos.mpr hsmall)
    change ‖g z‖ ≤ q * d
    by_contra hnot
    have hbadTarget : q * d < ‖g z‖ := lt_of_not_ge hnot
    let δ : ℝ := (‖g z‖ - q * d) / (2 * q)
    have hδ : 0 < δ := by
      dsimp [δ]
      exact div_pos (sub_pos.mpr hbadTarget) (mul_pos (by norm_num) hqpos)
    have hReG : ∀ w ∈ Metric.ball c R, (g w).re ≤ d + δ := by
      intro w hw
      have hw' := Metric.ball_subset_closedBall hw
      have h := hRe w hw'
      dsimp [d]
      change (f w).re - (f c).re ≤ M - (f c).re + δ
      linarith
    have hbc := OAI.SevenEighths.LogarithmicControl.borel_caratheodory_closedBall
      (g := g) (c := c) (r := r) (R := R) (M := d + δ) (A := 0)
      hr hsmall (by linarith [hd, hδ]) (by norm_num) hgd hReG (by simp [g]) hz
    have hbc' : ‖g z‖ ≤ 2 * (d + δ) * r / (R - r) := by simpa using hbc
    have hline : ‖g z‖ ≤ q * d + (‖g z‖ - q * d) / 2 := by
      calc
        ‖g z‖ ≤ 2 * (d + δ) * r / (R - r) := hbc'
        _ = q * (d + δ) := by dsimp [q]; ring
        _ = q * d + (‖g z‖ - q * d) / 2 := by
          dsimp [δ]
          field_simp [hqpos.ne']
    nlinarith [hline, hbadTarget]

/-- Three-circles interpolation from the vertical-strip Hadamard theorem. -/
theorem three_circles_from_three_lines {f : ℂ → ℂ} {c : ℂ}
    {r₁ r r₂ M₁ M₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r) (hr₂ : r ≤ r₂) (houter : r < r₂)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c r₂))
    (h₁ : ∀ z, ‖z - c‖ = r₁ → ‖f z‖ ≤ M₁)
    (h₂ : ∀ z, ‖z - c‖ = r₂ → ‖f z‖ ≤ M₂) :
    ∀ z, ‖z - c‖ = r →
      ‖f z‖ ≤ Real.rpow M₁
          (Real.log (r₂ / r) / Real.log (r₂ / r₁)) *
        Real.rpow M₂ (1 - Real.log (r₂ / r) / Real.log (r₂ / r₁)) := by
  intro z hz
  have hr₁₂ : r₁ < r₂ := lt_of_le_of_lt hr houter
  have hrpos : 0 < r := hr₁.trans_le hr
  have hr₂pos : 0 < r₂ := hrpos.trans_le hr₂
  by_cases heq : r₁ = r
  · have hlogpos : 0 < Real.log (r₂ / r₁) :=
      Real.log_pos ((lt_div_iff₀ hr₁).2 (by nlinarith [hr₁₂]))
    have hratio : Real.log (r₂ / r) / Real.log (r₂ / r₁) = 1 := by
      rw [← heq]
      exact div_self (ne_of_gt hlogpos)
    have hz1 : ‖z - c‖ = r₁ := by simpa [heq] using hz
    simpa [hratio] using h₁ z hz1
  · have hr₁r : r₁ < r := lt_of_le_of_ne hr (by
      intro h
      exact heq h)
    let l : ℝ := Real.log r₁
    let u : ℝ := Real.log r₂
    let S : Set ℂ := Complex.HadamardThreeLines.verticalStrip l u
    let Sc : Set ℂ := Complex.HadamardThreeLines.verticalClosedStrip l u
    let g : ℂ → ℂ := fun w => f (c + Complex.exp w)
    have hl : l < u := by
      dsimp [l, u]
      exact Real.log_lt_log hr₁ hr₁₂
    have hclosure : closure S ⊆ Sc := by
      apply closure_minimal
      · intro w hw
        change w.re ∈ Set.Ioo l u at hw
        exact ⟨hw.1.le, hw.2.le⟩
      · exact isClosed_Icc.preimage Complex.continuous_re
    have hmapClosed : ∀ w ∈ Sc, c + Complex.exp w ∈ Metric.closedBall c r₂ := by
      intro w hw
      change w.re ∈ Set.Icc l u at hw
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp only [add_sub_cancel_left, Complex.norm_exp]
      calc
        Real.exp w.re ≤ Real.exp (Real.log r₂) := Real.exp_le_exp.mpr (by simpa [u] using hw.2)
        _ = r₂ := Real.exp_log hr₂pos
    have hmap : ∀ w ∈ closure S, c + Complex.exp w ∈ Metric.closedBall c r₂ :=
      fun w hw => hmapClosed w (hclosure hw)
    have hg : DifferentiableOn ℂ g (closure S) := by
      dsimp [g]
      apply hf.differentiableOn.fun_comp
        (((differentiable_const c).add Complex.differentiable_exp).differentiableOn)
        hmap
    have hd : DiffContOnCl ℂ g S := hg.diffContOnCl
    have hB : BddAbove ((norm ∘ g) '' Sc) := by
      obtain ⟨B, hB⟩ := (isCompact_closedBall c r₂).bddAbove_image hf.continuousOn.norm
      refine ⟨B, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      apply hB
      exact ⟨c + Complex.exp w, hmapClosed w hw, by simp [g]⟩
    have h1edge : ∀ w, w ∈ Complex.re ⁻¹' {l} → ‖g w‖ ≤ M₁ := by
      intro w hw
      have hwre : w.re = l := by simpa [l] using hw
      apply h₁ (c + Complex.exp w)
      simpa [Complex.norm_exp, hwre, l, Real.exp_log hr₁] using
        (show ‖Complex.exp w‖ = r₁ by simp [Complex.norm_exp, hwre, l, Real.exp_log hr₁])
    have h2edge : ∀ w, w ∈ Complex.re ⁻¹' {u} → ‖g w‖ ≤ M₂ := by
      intro w hw
      have hwre : w.re = u := by simpa [u] using hw
      apply h₂ (c + Complex.exp w)
      simpa [Complex.norm_exp, hwre, u, Real.exp_log hr₂pos] using
        (show ‖Complex.exp w‖ = r₂ by simp [Complex.norm_exp, hwre, u, Real.exp_log hr₂pos])
    have hzpos : 0 < ‖z - c‖ := by rw [hz]; exact hrpos
    have hzne : z - c ≠ 0 := norm_pos_iff.mp hzpos
    let w := Complex.log (z - c)
    have hwre : w.re = Real.log r := by
      dsimp [w]
      rw [Complex.log_re, hz]
    have hwmem : w ∈ Sc := by
      change l ≤ w.re ∧ w.re ≤ u
      rw [hwre]
      constructor
      · dsimp [l]
        exact Real.log_le_log hr₁ hr
      · dsimp [u]
        exact Real.log_le_log hrpos hr₂
    have hα :
        (Real.log r - Real.log r₁) / (Real.log r₂ - Real.log r₁) =
          1 - Real.log (r₂ / r) / Real.log (r₂ / r₁) := by
      have h2 := Real.log_div hr₂pos.ne' hrpos.ne'
      have h1 := Real.log_div hr₂pos.ne' hr₁.ne'
      have hunit :
          Real.log r₂ / (Real.log r₂ - Real.log r₁) -
              Real.log r₁ / (Real.log r₂ - Real.log r₁) = 1 := by
        rw [← sub_div]
        exact div_self (ne_of_gt (sub_pos.mpr hl))
      rw [h2, h1]
      simp only [sub_div]
      linarith [hunit]
    have hβ :
        1 - (Real.log r - Real.log r₁) / (Real.log r₂ - Real.log r₁) =
          Real.log (r₂ / r) / Real.log (r₂ / r₁) := by rw [hα]; ring_nf
    have hlines := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
      hl hwmem hd hB h1edge h2edge
    rw [hwre, hβ, hα] at hlines
    simpa [g, w, Complex.exp_log hzne] using hlines

end Proofs.A2Z1

end ArtinPrimitiveRoots.A2

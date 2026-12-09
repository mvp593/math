/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Integration of Chen's residual-excess tail. Shift the layer cake by the
onset of exponential decay; the probability bound is not integrated where
it is larger than one. -/

namespace TightCorner
open MeasureTheory Set Filter

/-- A tail with exponent `A - d*x` costs at most `(A+1)/d` in expectation. -/
theorem integral_le_of_exponential_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    {d A : ℝ} (hd : 0 < d) (hA : 0 ≤ A)
    (ht : ∀ x : ℝ, 0 ≤ x → μ.real {ω | x < f ω} ≤ Real.exp (-d * x + A)) :
    (∫ ω, f ω ∂μ) ≤ (A + 1) / d := by
  let c := A / d
  let g (ω : Ω) := max (f ω - c) 0
  have hc : 0 ≤ c := div_nonneg hA hd.le
  have hdc : d * c = A := by
    dsimp [c]
    rw [mul_comm, div_mul_cancel₀ _ hd.ne']
  have hg : Integrable g μ := by
    exact (hf.sub (integrable_const c)).sup (integrable_const 0)
  have hmean : (∫ ω, f ω ∂μ) ≤ c + ∫ ω, g ω ∂μ := by
    have hconst : (∫ _ : Ω, c ∂μ) = c := by simp [integral_const]
    rw [← hconst, ← integral_add (integrable_const c) hg]
    apply integral_mono hf ((integrable_const c).add hg)
    intro ω
    have h := le_max_left (f ω - c) (0 : ℝ)
    change f ω ≤ c + max (f ω - c) 0
    linarith
  have hgmean : (∫ ω, g ω ∂μ) ≤ 1 / d := by
    rw [hg.integral_eq_integral_meas_lt (Eventually.of_forall (fun ω => le_max_right _ _))]
    have hex := integrableOn_exp_mul_Ioi (a := -d) (neg_neg_of_pos hd) 0
    calc
      _ ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-d * x) := by
        apply integral_mono_of_nonneg (Eventually.of_forall (fun x => measureReal_nonneg)) hex
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
        have hx' : 0 < x := hx
        have hs : {ω | x < g ω} = {ω | x + c < f ω} := by
          ext ω
          change x < max (f ω - c) 0 ↔ x + c < f ω
          simpa only [lt_max_iff, not_lt_of_ge hx'.le, or_false] using
            (lt_sub_iff_add_lt : x < f ω - c ↔ x + c < f ω)
        rw [hs]
        have he : -d * (x + c) + A = -d * x := by
          simp only [mul_add, neg_mul, hdc]
          ring
        rw [← he]
        exact ht (x + c) (add_nonneg hx'.le hc)
      _ = 1 / d := by rw [integral_exp_mul_Ioi (neg_neg_of_pos hd)]; simp
  rw [add_div]
  exact hmean.trans (add_le_add le_rfl hgmean)

/-- The form needed by the finite role test, whose probability is represented
as an integral of `if ... then 1 else 0`. -/
theorem integral_le_of_exponential_indicator_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hm : Measurable f) {d A : ℝ} (hd : 0 < d) (hA : 0 ≤ A)
    (ht : ∀ x : ℝ, 0 ≤ x →
      (∫ ω, if x < f ω then (1 : ℝ) else 0 ∂μ) ≤ Real.exp (-d * x + A)) :
    (∫ ω, f ω ∂μ) ≤ (A + 1) / d := by
  apply integral_le_of_exponential_tail hf hd hA
  intro x hx
  have hs : MeasurableSet {ω | x < f ω} := measurableSet_lt measurable_const hm
  have he := integral_indicator_one (μ := μ) hs
  simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply] at he
  rw [← he]
  exact ht x hx

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

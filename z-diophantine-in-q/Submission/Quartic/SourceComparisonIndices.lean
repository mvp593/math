/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceComparisonGroup
import Quartic.SourceChartIndices

namespace Quartic.SourceComparison
open WeierstrassCurve.Affine

/-- A reciprocal chart has a unique index in the doubled group. Unlike
the base-point charts this allows the index zero. -/
theorem reciprocalPoint_existsUnique_index (r j : SourceField) (h : j ^ 2 + sourceD * r ^ 4 = 1) :
    ∃! u : ℤ, reciprocalPoint r j h = u • sourcePoint := by
  have hex : ∃ u : ℤ, reciprocalPoint r j h = u • sourcePoint := by
    by_cases hr : r = 0
    · exact ⟨0, by simp [reciprocalPoint, hr]⟩
    · rw [reciprocalPoint, dite_eq_right hr, Point.mk]
      exact (sourceChart_isSquare_iff _ (div_ne_zero one_ne_zero (pow_ne_zero _ hr))).mp
        ⟨r⁻¹, by field_simp⟩
  obtain ⟨u, hu⟩ := hex
  exact ⟨u, hu, fun v hv => sourcePoint_zsmul_injective (hv.symm.trans hu)⟩

/-- Conversely every signed index, including zero, has a reciprocal chart. -/
theorem reciprocalPoint_realizes_zsmul (n : ℤ) :
    ∃ (r j : SourceField) (h : j ^ 2 + sourceD * r ^ 4 = 1),
      reciprocalPoint r j h = n • sourcePoint := by
  cases hP : n • sourcePoint with
  | zero =>
    exact ⟨0, 1, by norm_num, by simp [reciprocalPoint]; rfl⟩
  | some x y hp =>
    have hy := hp.left
    rw [equation_iff] at hy
    simp only [sourceCurve, zero_mul, add_zero] at hy
    have hx : x ≠ 0 := by
      intro hx
      have hy₀ : y = 0 := by simpa [hx] using hy
      have h₂ := (sourceCurve_affine_double_zero_iff hp).mpr hy₀
      rw [← hP, ← add_zsmul] at h₂
      have hn : n = 0 := by
        have h := sourcePoint_zsmul_injective (h₂.trans (zero_zsmul sourcePoint).symm)
        omega
      exact Point.some_ne_zero hp (hP.symm.trans (by simp [hn]))
    obtain ⟨s, hs⟩ := (sourceChart_isSquare_iff hp hx).mpr ⟨n, hP.symm⟩
    have hs₀ : s ≠ 0 := by
      intro hz
      exact hx (by simpa [hz] using hs)
    have hsx : x = s ^ 2 := by simpa [pow_two] using hs
    let r := s⁻¹
    let j := y * r ^ 3
    have hr : r ≠ 0 := inv_ne_zero hs₀
    have hxr : 1 / r ^ 2 = x := by simp [r, hsx]
    have hj : j / r ^ 3 = y := mul_div_cancel_right₀ _ (pow_ne_zero 3 hr)
    have hc : j ^ 2 + sourceD * r ^ 4 = 1 := by
      rw [← hxr, ← hj] at hy
      field_simp at hy
      linear_combination hy
    refine ⟨r, j, hc, ?_⟩
    rw [reciprocalPoint, dite_eq_right hr, Point.mk, Point.some.injEq]
    exact ⟨hxr, hj⟩

/-- A valid base chart and any signed first index yield a scaled comparison
chart whose alternate index is the first index minus the base index. -/
theorem exists_comparison_of_indices {p : SourceBasicChart} (hp : p.Valid) {n : ℤ}
    (hn : hp.point = n • sourcePoint) (u : ℤ) :
    ∃ (r g j k : SourceField) (e : ReciprocalEquations p.H p.J p.X r g j k),
      reciprocalPoint r j e.first = u • sourcePoint ∧
      reciprocalPoint g k e.second = (u - n) • sourcePoint := by
  obtain ⟨r, j, h, hu⟩ := reciprocalPoint_realizes_zsmul u
  obtain ⟨g, k, e⟩ := exists_reciprocalEquations hp.h_ne_zero hp.h_sq hp.j_sq h
  refine ⟨r, g, j, k, e, hu, ?_⟩
  have he : reciprocalPoint g k e.second = reciprocalPoint r j e.first - hp.point :=
    e.translate hp.h_ne_zero hp.h_sq hp.j_sq hp.on_curve
  rw [he, hu, hn, sub_zsmul]
  exact sub_eq_add_neg _ _

/-- All four comparison charts have signed indices `u, u-n` in `ℤP`,
with `n ≠ 0` the index of the corresponding base chart. -/
theorem indices_of_oldRows (c : ℚ) (x : Fin 258 → ℚ) (h : OldRows c x) (k : Fin 4) :
    let p := sourceBasicChart x k
    let hp := sourceBasicChart_valid c x h k
    let e := (reciprocal_of_oldRows c x h k).1
    ∃ u n : ℤ, reciprocalPoint (V x k / p.H) (I x k / p.H) e.first = u • sourcePoint ∧
      hp.point = n • sourcePoint ∧ n ≠ 0 ∧
      reciprocalPoint (Q x k / p.H) (K x k / p.H) e.second = (u - n) • sourcePoint := by
  dsimp only
  obtain ⟨u, hu, _⟩ := reciprocalPoint_existsUnique_index _ _ (reciprocal_of_oldRows c x h k).1.first
  obtain ⟨n, ⟨hn, hn₀⟩, _⟩ := (sourceBasicChart_valid c x h k).point_existsUnique_index
  refine ⟨u, n, hu, hn, hn₀, ?_⟩
  have he := translate_of_oldRows c x h k
  dsimp only at he
  rw [he, hu, hn, sub_zsmul]
  exact sub_eq_add_neg _ _

end Quartic.SourceComparison
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

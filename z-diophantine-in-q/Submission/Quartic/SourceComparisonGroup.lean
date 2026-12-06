/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceComparisonAlgebra

/-! Group-law interpretation of the identity-inclusive comparison charts. -/
namespace Quartic.SourceComparison
open WeierstrassCurve.Affine
noncomputable section

private theorem conic_on_curve {r j : SourceField} (hr : r ≠ 0)
    (h : j ^ 2 + sourceD * r ^ 4 = 1) : Equation sourceCurve (1/r^2) (j/r^3) := by
  rw [equation_iff]
  simp only [sourceCurve, zero_mul, add_zero]
  field_simp
  linear_combination h

/-- At zero reciprocal abscissa coordinate the represented point is `O`. -/
def reciprocalPoint (r j : SourceField) (h : j ^ 2 + sourceD * r ^ 4 = 1) :
    Point sourceCurve :=
  if hr : r = 0 then 0 else Point.mk (conic_on_curve hr h)

private theorem negY_eq (x y : SourceField) : negY sourceCurve x y = -y := by
  simp [negY, sourceCurve]

private theorem addX_eq (x y m : SourceField) : addX sourceCurve x y m = m^2-x-y := by
  simp [addX, sourceCurve]

private theorem addY_eq (x y u m : SourceField) :
    addY sourceCurve x y u m = -(m*(addX sourceCurve x y m-x)+u) := by
  rw [addY, negY_eq, negAddY]

/-- The normalized comparison charts are related by subtraction of the
base point. This uses the chord, the equal-abscissa tangent, and both
identity branches, with no argument from density of affine points. -/
theorem ReciprocalEquations.translate {a b c r g j k : SourceField}
    (e : ReciprocalEquations a b c r g j k) (ha : a ≠ 0)
    (hc : a ^ 2 = c) (hb : b ^ 2 = c ^ 2 - sourceD)
    (hbase : Equation sourceCurve c (a*b)) :
    reciprocalPoint g k e.second = reciprocalPoint r j e.first - Point.mk hbase := by
  obtain ⟨ht, he⟩ := e.unscaled ha hc hb
  have hplus : 1 - c * r ^ 2 = g * (a*j + b*r) := by
    linear_combination -ht + g * e.num
  have hn : Nonsingular sourceCurve c (-(a*b)) := by
    have hh := (nonsingular_neg (W' := sourceCurve) c (a*b)).mpr
      (equation_iff_nonsingular.mp hbase)
    rwa [negY_eq] at hh
  have hnegative : -(Point.mk hbase : Point sourceCurve) = Point.some c (-(a*b)) hn := by
    simp only [Point.mk, Point.neg_some, negY_eq]
  by_cases hr : r = 0
  · have hx : c * g ^ 2 = 1 := by simpa [hr] using ht
    have hg : g ≠ 0 := by intro hz; simp [hz] at hx
    have hy : a*k + b*g = 0 := by simpa [hr] using he
    have hX : 1 / g ^ 2 = c := (div_eq_iff (pow_ne_zero _ hg)).2 hx.symm
    have hY : k / g ^ 3 = -(a*b) := by
      apply (div_eq_iff (pow_ne_zero _ hg)).2
      apply mul_left_cancel₀ ha
      linear_combination hy + (b*g) * hx + (b*g^3) * hc
    rw [sub_eq_add_neg, hnegative]
    simp only [reciprocalPoint, dite_eq_right hg, dite_eq_left hr]
    change Point.mk (conic_on_curve hg e.second) = Point.some c (-(a*b)) hn
    rw [Point.mk, Point.some.injEq]
    exact ⟨hX, hY⟩
  by_cases hg : g = 0
  · have hx : c * r ^ 2 = 1 := by simpa [hg] using ht
    have hy : a*j = b*r := sub_eq_zero.mp (by simpa [hg] using e.num.symm : a*j-b*r = 0)
    have hX : 1 / r ^ 2 = c := (div_eq_iff (pow_ne_zero _ hr)).2 hx.symm
    have hY : j / r ^ 3 = a*b := by
      apply (div_eq_iff (pow_ne_zero _ hr)).2
      apply mul_left_cancel₀ ha
      linear_combination hy - (b*r) * hx - (b*r^3) * hc
    have hp : reciprocalPoint r j e.first = Point.mk hbase := by
      simp only [reciprocalPoint, dite_eq_right hr, Point.mk, Point.some.injEq]
      exact ⟨hX, hY⟩
    rw [hp, sub_self]
    exact dite_eq_left hg
  let m := 1/(a*r*g) - b/a
  have hx : 1 / g ^ 2 = m ^ 2 - c - 1 / r ^ 2 := by
    dsimp [m]
    field_simp
    linear_combination ht - r^2*g^2*hb + (r^2 + g^2 + c*r^2*g^2)*hc
  have hy : k / g ^ 3 = -(m * (1/g^2-c) - a*b) := by
    dsimp [m]
    field_simp
    linear_combination r*he - ht - b*r*g^3*hc
  rw [sub_eq_add_neg, hnegative,
    add_comm (reciprocalPoint r j e.first) (Point.some c (-(a*b)) hn)]
  simp only [reciprocalPoint, dite_eq_right hg, dite_eq_right hr, Point.mk]
  by_cases hx₀ : c = 1/r^2
  · have hx₁ : c * r ^ 2 = 1 := ((eq_div_iff (pow_ne_zero _ hr)).mp hx₀)
    have hj : a*j + b*r = 0 := by
      rw [hx₁, sub_self] at hplus
      exact (mul_eq_zero.mp hplus.symm).resolve_left hg
    have hy₀ : j / r ^ 3 = -(a*b) := by
      apply (div_eq_iff (pow_ne_zero _ hr)).2
      apply mul_left_cancel₀ ha
      linear_combination hj + b*r*hx₁ + b*r^3*hc
    have hb₀ : b ≠ 0 := by
      intro hb₀
      rw [hb₀, zero_mul, add_zero] at hj
      exact conic_denominator_ne_zero e.first ((mul_eq_zero.mp hj).resolve_left ha)
    have hnn : -(a*b) ≠ negY sourceCurve c (-(a*b)) := by
      rw [negY_eq, neg_neg]
      intro h
      exact mul_ne_zero ha hb₀ (by linear_combination -h/2)
    have hs₀ : m = (3*c^2-sourceD)/(-2*(a*b)) := by
      have hq : (c + sourceD*r^2)*g = -2*b*r := by linear_combination e.num + hj
      have hh : (-2*b)/(r*g) = c^2+sourceD := by
        apply (div_eq_iff (mul_ne_zero hr hg)).2
        apply mul_left_cancel₀ hr
        linear_combination -hq - (c*g)*hx₁
      apply (eq_div_iff (mul_ne_zero (by norm_num) (mul_ne_zero ha hb₀))).2
      calc
        m * (-2*(a*b)) = (-2*b)/(r*g)+2*b^2 := by dsimp [m]; field_simp; ring
        _ = 3*c^2-sourceD := by linear_combination hh + 2*hb
    have hs : slope sourceCurve c c (-(a*b)) (-(a*b)) = m := by
      rw [slope_of_Y_ne rfl hnn, negY_eq, hs₀]
      simp only [sourceCurve, mul_zero, zero_mul, add_zero, sub_zero]
      congr 1 <;> ring
    have hsame : (Point.mk (conic_on_curve hr e.first) : Point sourceCurve) =
        Point.some c (-(a*b)) hn := by
      simp only [Point.mk, Point.some.injEq]
      exact ⟨hx₀.symm, hy₀⟩
    rw [show Point.some (1/r^2) (j/r^3) _ = Point.some c (-(a*b)) hn from hsame,
      Point.add_self_of_Y_ne hnn, Point.some.injEq, hs, addY_eq]
    have hax : 1/g^2 = addX sourceCurve c c m := by rw [addX_eq]; rwa [← hx₀] at hx
    exact ⟨hax, by rw [← hax]; simpa only [sub_eq_add_neg] using hy⟩
  · have hs : slope sourceCurve c (1/r^2) (-(a*b)) (j/r^3) = m := by
      rw [slope_of_X_ne hx₀]
      apply (div_eq_iff (sub_ne_zero.mpr hx₀)).2
      have heq : c-1/r^2 = -(g*(a*j+b*r))/r^2 := by
        field_simp
        linear_combination -hplus
      calc
        -(a*b) - j/r^3 = (-(a*j+b*r) + b*r*(1-c*r^2))/(a*r^3) := by
          apply (eq_div_iff (mul_ne_zero ha (pow_ne_zero _ hr))).2
          calc
            _ = -a^2*b*r^3 - a*j := by field_simp
            _ = _ := by linear_combination -b*r^3*hc
        _ = m*(c-1/r^2) := by rw [hplus, heq]; dsimp [m]; field_simp; ring
    rw [Point.add_of_X_ne hx₀, Point.some.injEq, hs, addY_eq]
    have hax : 1/g^2 = addX sourceCurve c (1/r^2) m := by rw [addX_eq]; exact hx
    exact ⟨hax, by rw [← hax]; simpa only [sub_eq_add_neg] using hy⟩

/-- The exact source rows represent four pairs related by subtraction
of their decoded base points. -/
theorem translate_of_oldRows (c : ℚ) (x : Fin 258 → ℚ) (h : OldRows c x) (k : Fin 4) :
    let p := sourceBasicChart x k
    let hp := sourceBasicChart_valid c x h k
    let e := (reciprocal_of_oldRows c x h k).1
    reciprocalPoint (Q x k / p.H) (K x k / p.H) e.second =
      reciprocalPoint (V x k / p.H) (I x k / p.H) e.first - hp.point := by
  dsimp only
  let hp := sourceBasicChart_valid c x h k
  exact (reciprocal_of_oldRows c x h k).1.translate hp.h_ne_zero hp.h_sq hp.j_sq hp.on_curve

end
end Quartic.SourceComparison
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.FixedDifferenceAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Quartic.FixedDifference

variable {K : Type*} [Field K]

/-- The chord slope, with the fixed endpoint `(a,-b)`, satisfies a
polynomial relation which also holds for the tangent slope at `(a,-b)`. -/
theorem slope_relation_of_chord {a b d x y m : K}
    (hx : x ≠ a) (hb : b^2 = a^3-a*d) (hy : y = m*(x-a)-b)
    (hc : y^2 = x^3-d*x) :
    m^2*(x-a)-2*b*m = x^2+a*x+a^2-d := by
  rw [hy] at hc
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (x-a)*(m^2*(x-a)-2*b*m-(x^2+a*x+a^2-d)) = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr hx)
  linear_combination hc-hb

/-- Cleared-denominator converse for both the chord and the tangent. Once the
slope relation is known, the three residuals have short polynomial certificates. -/
theorem quadrics_of_slope {a b d x X y Y m : K}
    (hx : x ≠ 0) (hX : X ≠ 0) (hb : b^2 = a^3-a*d)
    (hs : m^2*(x-a)-2*b*m = x^2+a*x+a^2-d)
    (hy : y = m*(x-a)-b) (hX' : X = m^2-x-a) (hY : Y = -(m*(X-x)+y)) :
    let S := y/x
    let T := Y/X
    let f := x⁻¹
    let g := X⁻¹
    Lf a b d T*f = Qf a b d S T ∧ Lg a b d S*g = Qg a b d S T ∧
      R a b d S T f g = 0 := by
  let A := plus a d
  let B := minus a d
  let U := a^3*m^2-2*a^2*b*m-4*a^2*d+a*d*m^2
  let V := -3*a^2*m^2+4*a*d-d*m^2
  have hn := mul_ne_zero hx hX
  dsimp only
  refine ⟨sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left hn),
    sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left hn),
    (mul_eq_zero.mp ?_).resolve_left hn⟩
  · calc
      _ = 2*b*d*(a*Y-b*X)-(a*A*y*Y+b*A*y*X-b*B*Y*x+4*a^2*d*x*X) := by
        dsimp [A, B, Lf, Qf]
        field_simp
      _ = 0 := by
        rw [hY, hy, hX']
        dsimp [A, B, U, V, plus, minus]
        linear_combination U*hs+V*hb
  · calc
      _ = 2*b*d*(a*y+b*x)-(-(a*A*y*Y)-b*B*y*X+b*A*Y*x-4*a^2*d*x*X) := by
        dsimp [A, B, Lg, Qg]
        field_simp
      _ = 0 := by
        rw [hY, hy, hX']
        dsimp [A, B, U, V, plus, minus]
        linear_combination -U*hs-V*hb
  · calc
      _ = d^2+a*d*(x+X)+a*y*Y+b*(y*X-Y*x)+d*x*X := by
        unfold R z
        field_simp
        ring
      _ = 0 := by
        rw [hY, hy, hX']
        linear_combination (-a*m^2+2*b*m+d)*hs+3*m^2*hb

end Quartic.FixedDifference
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

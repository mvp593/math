/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.FixedDifferenceRecovery

/-! Chord and tangent computations for the fixed-difference chart on
`y² = x³ - d*x`. These are separate from the affine group law. -/
namespace Quartic.FixedDifference

variable {K : Type*} [Field K]
variable {a b d S T f g : K}

/-- Away from `x(H) = a`, the two chart identities give the usual chord
formula with the second point `(a,-b)`. -/
theorem chord_coordinates (ha : a ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (hu : 1-a*f ≠ 0) (hb : b^2 = a^3-a*d) (hc : d*f^2+S^2*f = 1)
    (hline : (a*T-b)*f+(a*S+b)*g = S+T)
    (hx : f*g*(a*S+b)^2 = a*(1-a*f)^2) :
    let m := (S+b*f)/(1-a*f)
    g⁻¹ = m^2-f⁻¹-a ∧ T/g = -(m*(g⁻¹-f⁻¹)+S/f) := by
  let u := 1-a*f
  let m := (S+b*f)/u
  have hp : a*(f*(S+b*f)^2-(1+a*f)*u^2) = f^2*(a*S+b)^2 := by
    dsimp [u]
    linear_combination (a-a^2*f)*hc + (a*f^3-f^2)*hb
  have hu' : u ≠ 0 := hu
  change g⁻¹ = m^2-f⁻¹-a ∧ T/g = -(m*(g⁻¹-f⁻¹)+S/f)
  refine ⟨?_, ?_⟩
  · have hz : (a*f*g*u^2)*(m^2-f⁻¹-a-g⁻¹) = 0 := calc
      _ = g*(a*(f*(S+b*f)^2-(1+a*f)*u^2))-a*f*u^2 := by
        dsimp [m]
        field_simp
        ring
      _ = 0 := by rw [hp]; dsimp [u]; linear_combination f*hx
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hf) hg) (pow_ne_zero 2 hu')))).symm
  · have hz : (f*g*u)*(T/g + (m*(g⁻¹-f⁻¹)+S/f)) = 0 := calc
      _ = f*T*u+g*S*u+(S+b*f)*(f-g) := by
        dsimp [m]
        field_simp
        ring
      _ = 0 := by dsimp [u]; linear_combination -f*hline
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (mul_ne_zero hf hg) hu'))

variable [CharZero K]

/-- At `x(H) = a` the reconstructed coordinates are those of the tangent
through `-P`. The abscissa identity forces `H = -P`, not `P`. -/
theorem tangent_coordinates (hb0 : b ≠ 0) (hd : d ≠ 0)
    (hf : f ≠ 0) (hg : g ≠ 0) (hff : a*f = 1)
    (hb : b^2 = a^3-a*d) (hphi : phi a d S T = 0) (hr : R a b d S T f g = 0)
    (hx : f*g*(a*S+b)^2 = a*(1-a*f)^2) :
    let m := (3*a^2-d)/(-2*b)
    S/f = -b ∧ g⁻¹ = m^2-a-a ∧ T/g = -(m*(g⁻¹-a)-b) := by
  let A := plus a d
  let N := a^4-6*d*a^2+d^2
  let m := (3*a^2-d)/(-2*b)
  have ha : a ≠ 0 := by intro ha; rw [ha, zero_mul] at hff; exact zero_ne_one hff
  have hS : a*S+b = 0 := by
    rw [hff, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero] at hx
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx).resolve_left (mul_ne_zero hf hg))
  have hS' := eq_neg_of_add_eq_zero_left hS
  have hT : 2*b*A*T+N = 0 := by
    have hh : a^2*phi a d S T = -a*(2*b*A*T+N) := calc
      _ = a*(a*S)^2*T^2-minus a d*((a*S)^2+a^2*T^2)+2*a*A*(a*S)*T+4*a^3*d := by
        unfold phi
        ring
      _ = _ := by
        rw [hS']
        dsimp [A, plus, minus, N]
        linear_combination (a*T^2-(a^2-d))*hb
    rw [hphi, mul_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (neg_ne_zero.mpr ha)
  have hR' : d*A*g+2*a*d-b^2-2*a*b*T = 0 := by
    unfold R z at hr
    dsimp [A, plus]
    linear_combination a*hr-(d^2*g+a*d)*hff-(a*T+b)*hS
  have hG : A^2*g = 4*b^2 := by
    have hz : d*(A^2*g-4*b^2) = 0 := by
      dsimp [A, plus, N] at hR' hT ⊢
      linear_combination (a^2+d)*hR'+a*hT-(3*d-a^2)*hb
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hd)
  have hx' : g⁻¹ = A^2/(4*b^2) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb0))).2
    rw [← hG]
    field_simp
  have hmX : g⁻¹ = m^2-a-a := by
    rw [hx']
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : K) ≠ 0) (pow_ne_zero 2 hb0))
    calc
      _ = A^2 := by field_simp
      _ = (3*a^2-d)^2-8*a*b^2 := by
        dsimp [A, plus]
        linear_combination 8*a*hb
      _ = _ := by dsimp [m]; field_simp; ring
  change S/f = -b ∧ g⁻¹ = m^2-a-a ∧ T/g = -(m*(g⁻¹-a)-b)
  refine ⟨(div_eq_iff hf).2 ?_, hmX, ?_⟩
  · linear_combination f*hS-S*hff
  · rw [div_eq_mul_inv T g, hx']
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (8 : K) ≠ 0) (pow_ne_zero 3 hb0))
    calc
      _ = 2*b*T*A^2 := by field_simp; ring
      _ = 8*b^4+(3*a^2-d)*(A^2-4*a*b^2) := by
        dsimp [A, plus, N] at hT ⊢
        linear_combination (a^2+d)*hT+(-8*b^2+4*a*d+4*a^3)*hb
      _ = _ := by dsimp [m]; field_simp; ring

end Quartic.FixedDifference
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

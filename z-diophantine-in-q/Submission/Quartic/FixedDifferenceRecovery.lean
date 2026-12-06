/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.FixedDifferenceAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Quartic.FixedDifference

variable {K : Type*} [Field K]
variable {a b d S T f g : K}

private theorem exceptional_phi (hb : b^2 = a^3-a*d) (hS : a*S = -b) (hT : a*T = b) :
    a^3*phi a d S T = a^2*disc a d := by
  calc
    _ = (a*S)^2*(a*T)^2-a*minus a d*((a*S)^2+(a*T)^2)+2*a*plus a d*(a*S)*(a*T)+4*a^4*d := by
      unfold phi
      ring
    _ = _ := by
      rw [hS, hT]
      unfold plus minus disc
      linear_combination (b^2-a*d-3*a^3)*hb

private theorem exceptional_num_g (hb : b^2 = a^3-a*d) (hT : a*T = b) :
    a^2*Ng a b d S T = a*(2*b*d) := by
  calc
    _ = a*plus a d*(a*T)-a^2*minus a d*S-b*(a*T)^2+a*S*(a*T)^2 := by unfold Ng; ring
    _ = _ := by rw [hT]; unfold plus minus; linear_combination (a*S-b)*hb

private theorem exceptional_num_f (hb : b^2 = a^3-a*d) (hS : a*S = -b) :
    a^2*Nf a b d S T = a*(2*b*d) := by
  calc
    _ = -a*plus a d*(a*S)+a^2*minus a d*T-b*(a*S)^2-a*T*(a*S)^2 := by unfold Nf; ring
    _ = _ := by rw [hS]; unfold plus minus; linear_combination (-b-a*T)*hb

private theorem exceptional_coeff (ha : a ≠ 0) (hd : d ≠ 0) (hp : plus a d ≠ 0) :
    d^2*a⁻¹+a*d ≠ 0 := by
  have h : a*(d^2*a⁻¹+a*d) = d*plus a d := by unfold plus; field_simp; ring
  intro hz
  rw [hz, mul_zero] at h
  exact mul_ne_zero hd hp h.symm

variable [CharZero K]

/-- The three equations reconstruct both reciprocal abscissas even at the
vanishing leading coefficients. The hypotheses on fixed constants match
`check_fixed_difference_chart.py`, and hold for the v27 source point. -/
theorem reconstruct (ha : a ≠ 0) (hb0 : b ≠ 0) (hd : d ≠ 0)
    (hp : plus a d ≠ 0) (hc : disc a d ≠ 0) (hb : b^2 = a^3-a*d)
    (hf : Lf a b d T*f = Qf a b d S T) (hg : Lg a b d S*g = Qg a b d S T)
    (hr : R a b d S T f g = 0) :
    phi a d S T = 0 ∧ f = Nf a b d S T / (2*b*d) ∧ g = Ng a b d S T / (2*b*d) := by
  let j := 2*b*d
  let u := Nf a b d S T / j
  let v := Ng a b d S T / j
  have hj : j ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hb0) hd
  have hnf : Nf a b d S T = j*u := by dsimp [u]; field_simp
  have hng : Ng a b d S T = j*v := by dsimp [v]; field_simp
  have hm := master a b d S T hb f g
  simp only [hf, hg, hr, sub_self, mul_zero, add_zero, zero_sub] at hm
  have hphi : phi a d S T = 0 := by
    have hz : a*d^2*disc a d*phi a d S T = 0 := by linear_combination hm
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hd)) hc)
  have hfu : Lf a b d T*u = Qf a b d S T := by
    have h := first a b d S T hb
    rw [hnf, hphi, mul_zero] at h
    unfold Lf
    change 2*b*d*(a*T-b)*u = Qf a b d S T
    dsimp [j] at h
    linear_combination h
  have hgv : Lg a b d S*v = Qg a b d S T := by
    have h := second a b d S T hb
    rw [hng, hphi, mul_zero] at h
    unfold Lg
    dsimp [j] at h
    linear_combination h
  have hruv : R a b d S T u v = 0 := by
    have h := compatibility a b d S T hb
    rw [hnf, hng, hphi, mul_zero] at h
    have hz : 4*b^2*R a b d S T u v = 0 := by
      unfold R
      dsimp [j] at h
      linear_combination h
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb0))
  have f_generic (hLf : Lf a b d T ≠ 0) : f = u :=
    mul_left_cancel₀ hLf (hf.trans hfu.symm)
  have g_generic (hLg : Lg a b d S ≠ 0) : g = v :=
    mul_left_cancel₀ hLg (hg.trans hgv.symm)
  have t_exception (hLf : Lf a b d T = 0) : a*T = b :=
    sub_eq_zero.mp ((mul_eq_zero.mp hLf).resolve_left hj)
  have s_exception (hLg : Lg a b d S = 0) : a*S = -b :=
    eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hLg).resolve_left hj)
  have not_both (hLf : Lf a b d T = 0) (hLg : Lg a b d S = 0) : False := by
    have h := exceptional_phi hb (s_exception hLg) (t_exception hLf)
    rw [hphi, mul_zero] at h
    exact mul_ne_zero (pow_ne_zero 2 ha) hc h.symm
  refine ⟨hphi, ?_, ?_⟩
  · by_cases hLf : Lf a b d T = 0
    · have hgv' := g_generic (not_both hLf)
      have hv : v = a⁻¹ := by
        have h := exceptional_num_g (S := S) hb (t_exception hLf)
        rw [hng] at h
        apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha) hj)
        calc
          _ = a*j := by linear_combination h
          _ = _ := by field_simp
      have hcoeff : d^2*v+a*d ≠ 0 := hv ▸ exceptional_coeff ha hd hp
      rw [hgv'] at hr
      apply mul_left_cancel₀ hcoeff
      unfold R at hr hruv
      linear_combination hr - hruv
    · exact f_generic hLf
  · by_cases hLg : Lg a b d S = 0
    · have hfu' := f_generic (fun hz => not_both hz hLg)
      have hu : u = a⁻¹ := by
        have h := exceptional_num_f (T := T) hb (s_exception hLg)
        rw [hnf] at h
        apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha) hj)
        calc
          _ = a*j := by linear_combination h
          _ = _ := by field_simp
      have hcoeff : d^2*u+a*d ≠ 0 := hu ▸ exceptional_coeff ha hd hp
      rw [hfu'] at hr
      apply mul_left_cancel₀ hcoeff
      unfold R at hr hruv
      linear_combination hr - hruv
    · exact g_generic hLg

/-- Geometric data for the two reconstructed points, in denominator-free form. -/
theorem coordinates (ha : a ≠ 0) (hb0 : b ≠ 0) (hd : d ≠ 0)
    (hp : plus a d ≠ 0) (hc : disc a d ≠ 0) (hb : b^2 = a^3-a*d)
    (hf : Lf a b d T*f = Qf a b d S T) (hg : Lg a b d S*g = Qg a b d S T)
    (hr : R a b d S T f g = 0) :
    (d*f^2+S^2*f = 1) ∧ (d*g^2+T^2*g = 1) ∧
      ((a*T-b)*f+(a*S+b)*g = S+T) ∧
      (f*g*(a*S+b)^2 = a*(1-a*f)^2) := by
  obtain ⟨hphi, hfrepr, hgrepr⟩ := reconstruct ha hb0 hd hp hc hb hf hg hr
  let j := 2*b*d
  have hj : j ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hb0) hd
  have hn : Nf a b d S T = j*f := by
    rw [hfrepr]
    change _ = j * (Nf a b d S T / j)
    field_simp
  have hm : Ng a b d S T = j*g := by
    rw [hgrepr]
    change _ = j * (Ng a b d S T / j)
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := curve_f a b d S T hb
    rw [hn, hphi, mul_zero] at h
    apply mul_left_cancel₀ (mul_ne_zero ha (pow_ne_zero 2 hj))
    dsimp [j] at h ⊢
    linear_combination h
  · have h := curve_g a b d S T hb
    rw [hm, hphi, mul_zero] at h
    apply mul_left_cancel₀ (mul_ne_zero ha (pow_ne_zero 2 hj))
    dsimp [j] at h ⊢
    linear_combination h
  · have h := translation_y a b d S T hb
    rw [hn, hm] at h
    apply mul_left_cancel₀ hj
    dsimp [j] at h ⊢
    linear_combination h
  · have h := translation_x a b d S T hb
    rw [hn, hm, hphi, mul_zero] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 hj)
    dsimp [j] at h ⊢
    linear_combination h

end Quartic.FixedDifference
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

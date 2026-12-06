/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceFormalLog

namespace Quartic

open ZInQ ZInQ.Mult WeierstrassCurve WeierstrassCurve.Affine WithZero

variable {K : Type*} [Field K] [Valued K ℤᵐ⁰] [CompleteSpace K]
variable {p e : ℕ} [Fact p.Prime]

/-- The weaker relative log error sufficient for the sum-height argument.
    At an odd prime the ramification index is one; at a dyadic place the
    coefficient denominators on the support are odd, so no restriction on
    the ramification index is needed. -/
theorem sourceEvalLog_eq_mul_principal_unit (hpe : p = 2 ∨ e = 1)
    (hrc : ResidueChar K p e) {A z : K} (hA : 0 ≤ vK K A)
    {m : ℤ} (hm : 1 ≤ m) (hz : vK K z = m) :
    ∃ ε : K, Vge (vK K) (2*m) ε ∧ evalLog A z = z*(1+ε) := by
  have hz₁ : 1 ≤ vK K z := by rw [hz]; exact_mod_cast hm
  have hz₀ : z ≠ 0 := by
    intro he
    rw [he, (vK K).map_zero] at hz
    exact WithTop.top_ne_coe hz
  have hs := summable_log hrc hA hz₁
  have hterm (r : ℕ) : Vge (vK K) (3*m) (logCoeffA A (r+2) * z^(r+2)) := by
    by_cases hr : 3 ≤ r
    · by_cases heven : Even (r+2)
      · rw [logCoeffA_eq_zero_of_even heven, zero_mul]
        exact Vge.zero _
      have hval : (e : ℤ)*padicValNat p (r+2) ≤ (r : ℤ)-1 := by
        by_cases hp2 : p = 2
        · subst p
          have hnd : ¬ 2 ∣ r+2 := fun hd => heven (even_iff_two_dvd.mpr hd)
          have hzero : padicValNat 2 (r+2) = 0 := by
            rw [Nat.padicValNat_def]
            exact Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hnd))
          rw [hzero, Nat.cast_zero, mul_zero]
          omega
        · have he := hpe.resolve_left hp2
          have hp := (Fact.out : p.Prime).two_le
          have hval := padicValNat_bernoulli (p := p) (r := r+2) (by omega)
          have hval₀ : (0 : ℤ) ≤ padicValNat p (r+2) := by positivity
          have hp' : (2 : ℤ) ≤ (p : ℤ)-1 := by omega
          have hv := mul_le_mul_of_nonneg_right hp' hval₀
          push_cast at hval
          rw [he, Nat.cast_one, one_mul]
          linarith only [hval, hv, (show (3 : ℤ) ≤ r by exact_mod_cast hr)]
      refine (vge_logTerm hrc hA (Vge.of_eq hz) (r+2)).mono ?_
      simp only [Nat.cast_add, Nat.cast_ofNat]
      have hmul := mul_le_mul_of_nonneg_left hm (show 0 ≤ (r : ℤ)-1 by omega)
      linarith only [hmul, hval]
    · have hh : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hh with rfl | rfl | rfl <;>
        norm_num [logCoeffA, invDiffCoeff, (Vge.zero (v := vK K) (3*m))]
  have herr : Vge (vK K) (3*m) (evalLog A z-z) := by
    rw [evalLog_sub_self hrc hA hz₁]
    let err (r : ℕ) := logCoeffA A (r+2) * z^(r+2)
    have hs' : Summable err := (summable_nat_add_iff (f := fun r => logCoeffA A r * z^r) 2).mpr hs
    have hz3 : vK K (z^3) = (3*m : ℤ) := val_pow_coe hz 3
    rw [Vge, ← hz3]
    exact le_vK_tsum hs' (fun i => by rw [hz3]; exact hterm i)
  refine ⟨(evalLog A z-z)/z, ?_, ?_⟩
  · exact (herr.div_val' hz).mono (by omega)
  · field_simp
    ring

/-- The inverse square of the logarithm has the same negative-power
    part as the inverse square of the formal parameter. -/
theorem sourceEvalLog_inverse_sq_integral (hpe : p = 2 ∨ e = 1)
    (hrc : ResidueChar K p e) {A z : K} (hA : 0 ≤ vK K A)
    {m : ℤ} (hm : 1 ≤ m) (hz : vK K z = m) :
    vK K (evalLog A z) = m ∧ Vge (vK K) 0 (1/(evalLog A z)^2 - 1/z^2) := by
  obtain ⟨ε, hε, he⟩ := sourceEvalLog_eq_mul_principal_unit hpe hrc hA hm hz
  have hε₁ := hε.mono (by omega : 1 ≤ 2*m)
  have hu := val_one_add hε₁
  have hval : vK K (evalLog A z) = m := by
    rw [he, (vK K).map_mul, hz, hu, add_zero]
  refine ⟨hval, ?_⟩
  have hz₀ : z ≠ 0 := (vK K).ne_top_iff.mp (hz ▸ WithTop.coe_ne_top)
  have h2 : Vge (vK K) 0 (2 : K) := vge_natCast 2
  have hsum := h2.add (hε.mono (by omega : 0 ≤ 2*m))
  have hnum : Vge (vK K) (2*m) (-(ε*(2+ε))) := by
    simpa only [add_zero] using (hε.mul hsum).neg
  have hden : vK K (z^2 * (1+ε)^2) = (2*m : ℤ) := by
    rw [val_mul_coe (val_pow_coe hz 2) (val_pow_coe hu 2)]
    norm_num
  have halg : 1/(evalLog A z)^2 - 1/z^2 = -(ε*(2+ε))/(z^2*(1+ε)^2) := by
    rw [he]
    field_simp [hz₀, one_add_ne_zero hε₁]
    ring
  rw [halg]
  exact (hnum.div_val' hden).mono (by omega)

/-- Integral principal part for an abscissa. The polynomial relation is
    the Weierstrass equation in the parameter `z = -x/y`, with its
    denominators cleared. -/
theorem sourceAbscissa_log_principal_part (hpe : p = 2 ∨ e = 1)
    (hrc : ResidueChar K p e) {A x z : K} (hA : 0 ≤ vK K A)
    {m k : ℤ} (hm : 1 ≤ m) (hz : vK K z = m) (hk : k ≤ 0) (hx : vK K x = k)
    (heq : z^2 * (x^2+A) = x) :
    vK K (evalLog A z) = m ∧ Vge (vK K) 0 (x-1/(evalLog A z)^2) := by
  obtain ⟨hval, hprincipal⟩ := sourceEvalLog_inverse_sq_integral hpe hrc hA hm hz
  refine ⟨hval, ?_⟩
  have hx₀ : x ≠ 0 := (vK K).ne_top_iff.mp (hx ▸ WithTop.coe_ne_top)
  have hz₀ : z ≠ 0 := (vK K).ne_top_iff.mp (hz ▸ WithTop.coe_ne_top)
  have halg : x-1/z^2 = -(A/x) := by
    field_simp [hx₀, hz₀]
    linear_combination heq
  have hAx : Vge (vK K) 0 (x-1/z^2) := by
    rw [halg]
    have hA₀ : Vge (vK K) 0 A := hA
    exact (hA₀.div_val' hx).neg.mono (by omega)
  have hh := hAx.sub hprincipal
  rwa [show x-1/z^2-(1/(evalLog A z)^2-1/z^2) = x-1/(evalLog A z)^2 by ring] at hh

/-- At a formal affine point, the abscissa and inverse squared logarithm
    agree modulo integral elements, including at the dyadic place. -/
theorem sourceFormalAbscissa_principal_part (hpe : p = 2 ∨ e = 1)
    (hrc : ResidueChar K p e) {A x y : K} (hA : 0 ≤ vK K A)
    (hxy : (shortCurve A).toAffine.Nonsingular x y) (hx : vK K x < 0) :
    ∃ m : ℤ, 1 ≤ m ∧ vK K x = (-2*m : ℤ) ∧
      vK K (ellLog (.some x y hxy)) = m ∧
      Vge (vK K) 0 (x-1/(ellLog (.some x y hxy))^2) := by
  obtain ⟨m, hm, hx', -, hy₀, hz, -, -⟩ := formal_val_x_y hA hxy hx
  have heq : (zCoord (.some x y hxy))^2 * (x^2+A) = x := by
    rw [zCoord_some]
    field_simp [hy₀]
    have hy := (shortCurve_equation_iff A x y).mp hxy.1
    linear_combination -x * hy
  exact ⟨m, hm, hx', sourceAbscissa_log_principal_part hpe hrc hA hm hz (by omega) hx' heq⟩

/-- A single formal multiple defines the local scale of the logarithm.
    In the height proof one can take any index in the nonempty formal
    subset, without first proving finiteness of a reduction group. -/
theorem sourceEllLog_common_scale [DecidableEq K] [CharZero K]
    (hrc : ResidueChar K p e) {A : K} (hA : 0 ≤ vK K A)
    {P : (shortCurve A).toAffine.Point} {d : ℤ} (hd : d ≠ 0)
    (hP : d • P ∈ W1 (vK K) A) (hlog : ellLog (d • P) ≠ 0) :
    ∃ L : K, L ≠ 0 ∧ ∀ n : ℤ, n • P ∈ W1 (vK K) A → ellLog (n • P) = (n : K)*L := by
  have hd' : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hd
  refine ⟨ellLog (d • P)/(d : K), div_ne_zero hlog hd', ?_⟩
  intro n hn
  have h₁ := ellLog_zsmul hrc hA hP n
  have h₂ := ellLog_zsmul hrc hA hn d
  have hcomm : d • (n • P) = n • (d • P) := by
    rw [← mul_smul, ← mul_smul, mul_comm]
  rw [hcomm, h₁] at h₂
  rw [← mul_div_assoc]
  exact (eq_div_iff hd').mpr ((mul_comm _ _).trans h₂.symm)

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

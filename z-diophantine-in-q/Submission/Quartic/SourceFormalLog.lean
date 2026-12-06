/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ZInQKernel.Multiplication.Local.Ratio

/-! The v21 contact argument uses a ratio of plain formal parameters.
The formal logarithm identities are reused from the pinned local slice. -/
namespace Quartic
open ZInQ ZInQ.Mult WeierstrassCurve WeierstrassCurve.Affine WithZero

noncomputable section

variable {K : Type*} [Field K] [Valued K ℤᵐ⁰] [CompleteSpace K]
variable {p : ℕ} [Fact p.Prime]

/-- Relative order `4m` for the *full* log compared to its linear term.
In particular `p = 149` is covered, not just the very large primes. -/
theorem sourceEvalLog_eq_mul_unit (hp : 5 < p) (hrc : ResidueChar K p 1)
    {A z : K} (hA : 0 ≤ vK K A) {m : ℤ} (hm : 1 ≤ m) (hz : vK K z = m) :
    ∃ ε : K, Vge (vK K) (4 * m) ε ∧ evalLog A z = z * (1 + ε) := by
  have hz₁ : 1 ≤ vK K z := by rw [hz]; exact_mod_cast hm
  have hz₀ : z ≠ 0 := by
    intro he
    rw [he, (vK K).map_zero] at hz
    exact WithTop.top_ne_coe hz
  have hs := summable_log hrc hA hz₁
  have hterm (r : ℕ) : Vge (vK K) (5 * m) (logCoeffA A (r + 2) * z ^ (r + 2)) := by
    by_cases hr : 3 ≤ r
    · have hval := padicValNat_bernoulli (p := p) (r := r + 2) (by omega)
      have hval₀ : (0 : ℤ) ≤ padicValNat p (r + 2) := by positivity
      have hp' : (6 : ℤ) ≤ (p : ℤ) - 1 := by
        have hpr : p ≠ 6 := by
          intro he
          have hh := (Fact.out : p.Prime)
          rw [he] at hh
          exact (by decide : ¬ Nat.Prime 6) hh
        omega
      have hval₁ : (6 : ℤ) * padicValNat p (r + 2) ≤ (r : ℤ) + 1 := by
        push_cast at hval
        linarith [mul_le_mul_of_nonneg_right hp' hval₀]
      have hb : (padicValNat p (r + 2) : ℤ) ≤ (r : ℤ) - 3 := by omega
      refine (vge_logTerm hrc hA (Vge.of_eq hz) (r + 2)).mono ?_
      simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, one_mul]
      have hprod := mul_le_mul_of_nonneg_left hm (show 0 ≤ (r : ℤ) - 3 by omega)
      linarith
    · have hh : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hh with rfl | rfl | rfl <;>
        norm_num [logCoeffA, invDiffCoeff, (Vge.zero (v := vK K) (5 * m))]
  have herr : Vge (vK K) (5 * m) (evalLog A z - z) := by
    rw [evalLog_sub_self hrc hA hz₁]
    let err (r : ℕ) := logCoeffA A (r + 2) * z ^ (r + 2)
    have hs' : Summable err := (summable_nat_add_iff (f := fun r => logCoeffA A r * z ^ r) 2).mpr hs
    have hπ : vK K (p : K) = 1 := by simpa using hrc.val_p
    exact le_vK_tsum_of_int hs' hπ (5 * m) hterm
  refine ⟨(evalLog A z - z) / z, ?_, ?_⟩
  · exact (herr.div_val' hz).mono (by omega)
  · field_simp
    ring

/-- The cross-multiplied group relation suffices for the full-log ratio;
neither point needs to be supplied as an integer multiple of a generator.
This is the form needed for the half-integral reference index. -/
theorem sourceEllLog_ratio_of_relation [DecidableEq K] [CharZero K]
    (hp : p ≠ 2) (hrc : ResidueChar K p 1) {A : K} (hA : 0 ≤ vK K A)
    {H U : (shortCurve A).toAffine.Point} (hH : H ∈ W1 (vK K) A)
    (hU : U ∈ W1 (vK K) A) (hH₀ : H ≠ 0) {a b : ℤ} (ha : a ≠ 0)
    (he : a • U = b • H) :
    ellLog H ≠ 0 ∧ ellLog U = ((b : K) / (a : K)) * ellLog H := by
  have hinj := (ellLog_unramified hrc hp hA).1
  refine ⟨fun h => hH₀ (hinj hH (zero_mem_W1 _) (h.trans ellLog_zero.symm)), ?_⟩
  have hu := ellLog_zsmul hrc hA hU a
  have hh := ellLog_zsmul hrc hA hH b
  rw [he, hh] at hu
  have ha' : (a : K) ≠ 0 := Int.cast_ne_zero.mpr ha
  field_simp
  linear_combination -hu

/-- Relative error at any formal point, with zero error allowed at infinity. -/
theorem sourceEllLog_eq_mul_unit (hp : 5 < p) (hrc : ResidueChar K p 1)
    {A : K} (hA : 0 ≤ vK K A) {P : (shortCurve A).toAffine.Point}
    (hP : P ∈ W1 (vK K) A) :
    ∃ ε : K, Vge (vK K) 4 ε ∧ ellLog P = zCoord P * (1 + ε) := by
  by_cases hz : zCoord P = 0
  · refine ⟨0, Vge.zero _, ?_⟩
    rw [ellLog, hz, evalLog_zero, zero_mul]
  obtain ⟨m, hm⟩ := val_eq_coe (v := vK K) hz
  have hm₁ : (1 : ℤ) ≤ m := by
    have h₁ := one_le_val_zCoord hA hP
    rw [hm] at h₁
    exact WithTop.coe_le_coe.mp h₁
  obtain ⟨ε, hε, he⟩ := sourceEvalLog_eq_mul_unit hp hrc hA hm₁ hm
  exact ⟨ε, hε.mono (by omega), he⟩

/-- Retain the order of the formal parameter in the relative full-log error.
Unlike `sourceEllLog_eq_mul_unit`, this does not discard the factor `m` in
`4*m`. -/
theorem sourceEllLog_eq_mul_unit_of_order (hp : 5 < p) (hrc : ResidueChar K p 1)
    {A : K} (hA : 0 ≤ vK K A) {P : (shortCurve A).toAffine.Point}
    {m : ℤ} (hm : 1 ≤ m) (hz : vK K (zCoord P) = m) :
    ∃ ε : K, Vge (vK K) (4 * m) ε ∧ ellLog P = zCoord P * (1 + ε) := by
  obtain ⟨ε, hε, he⟩ := sourceEvalLog_eq_mul_unit hp hrc hA hm hz
  exact ⟨ε, hε, by rw [ellLog]; exact he⟩

/-- Plain-parameter ratios retain the smaller of the two formal orders.
This strengthens the uniform order-four estimate when both parameters vanish
more deeply. -/
theorem sourcePlainRatio_eq_mul_unit_of_orders (hp : 5 < p)
    (hrc : ResidueChar K p 1) {A : K} (hA : 0 ≤ vK K A)
    {U H : (shortCurve A).toAffine.Point}
    (hH : H ∈ W1 (vK K) A) (hH₀ : H ≠ 0)
    {mU mH : ℤ} (hmU : 1 ≤ mU) (hmH : 1 ≤ mH)
    (hzU : vK K (zCoord U) = mU) (hzH : vK K (zCoord H) = mH) :
    ∃ δ : K, Vge (vK K) (4 * min mU mH) δ ∧
      zCoord U / zCoord H = (ellLog U / ellLog H) * (1 + δ) := by
  classical
  obtain ⟨εU, hεU, heU⟩ := sourceEllLog_eq_mul_unit_of_order hp hrc hA hmU hzU
  obtain ⟨εH, hεH, heH⟩ := sourceEllLog_eq_mul_unit_of_order hp hrc hA hmH hzH
  have hεU' : Vge (vK K) 1 εU := hεU.mono (by omega)
  have hεH' : Vge (vK K) 1 εH := hεH.mono (by omega)
  refine ⟨(εH - εU) / (1 + εU),
    (hεH.mono (by omega) |>.sub (hεU.mono (by omega))).div_unit
      (val_one_add hεU'), ?_⟩
  have hz : zCoord H ≠ 0 := by
    intro he
    exact hH₀ (zCoord_injOn hA hH (zero_mem_W1 _) (he.trans zCoord_zero.symm))
  rw [heU, heH]
  field_simp [hz, one_add_ne_zero hεU', one_add_ne_zero hεH']
  ring

/-- Plain parameter divided by plain parameter, as a relative perturbation of
its *full*-logarithm ratio. This does not assume integral ratios. -/
theorem sourcePlainRatio_eq_mul_unit (hp : 5 < p) (hrc : ResidueChar K p 1)
    {A : K} (hA : 0 ≤ vK K A) {U H : (shortCurve A).toAffine.Point}
    (hU : U ∈ W1 (vK K) A) (hH : H ∈ W1 (vK K) A) (hH₀ : H ≠ 0) :
    ∃ δ : K, Vge (vK K) 4 δ ∧
      zCoord U / zCoord H = (ellLog U / ellLog H) * (1 + δ) := by
  classical
  obtain ⟨εU, hεU, heU⟩ := sourceEllLog_eq_mul_unit hp hrc hA hU
  obtain ⟨εH, hεH, heH⟩ := sourceEllLog_eq_mul_unit hp hrc hA hH
  have hu : Vge (vK K) 1 εU := hεU.mono (by decide)
  have hh : Vge (vK K) 1 εH := hεH.mono (by decide)
  have hz : zCoord H ≠ 0 := by
    intro he
    exact hH₀ (zCoord_injOn hA hH (zero_mem_W1 _) (he.trans zCoord_zero.symm))
  refine ⟨(εH - εU) / (1 + εU), (hεH.sub hεU).div_unit (val_one_add hu), ?_⟩
  rw [heU, heH]
  field_simp [hz, one_add_ne_zero hu, one_add_ne_zero hh]
  ring

section Gap
variable {F : Type*} [Field F] {v : AddValuation F (WithTop ℤ)}

/-- First transfer integrality through the two plain ratios, then promote the
relative error to an absolute one. The two places can be compared after
transport of the second ratio and its error by conjugation. -/
theorem sourceLogRatio_integral_and_close {L L' a a' δ δ' : F}
    (he : L = a * (1 + δ)) (he' : L' = a' * (1 + δ'))
    (hδ : Vge v 4 δ) (hδ' : Vge v 4 δ') (hC : Vge v 0 (L - L'))
    (ha : Vge v 0 a ∨ Vge v 0 a') :
    Vge v 0 L ∧ Vge v 0 L' ∧ Vge v 4 (L - a) ∧ Vge v 4 (L' - a') := by
  have valRel {X γ e : F} (h : X = γ * (1 + e)) (herr : Vge v 4 e) : v X = v γ := by
    rw [h, v.map_mul, val_one_add (herr.mono (by decide : (1 : ℤ) ≤ 4)), add_zero]
  have addErr {X γ e : F} (h : X = γ * (1 + e)) (herr : Vge v 4 e) (hγ : Vge v 0 γ) :
      Vge v 4 (X - γ) := by
    rw [show X - γ = γ * e by rw [h]; ring]
    simpa using hγ.mul herr
  have h1 := valRel he hδ
  have h2 := valRel he' hδ'
  have hBoth : Vge v 0 L ∧ Vge v 0 L' := by
    rcases ha with ha | ha
    · have hL : Vge v 0 L := by unfold Vge; rwa [h1]
      exact ⟨hL, by simpa using hL.sub hC⟩
    · have hL' : Vge v 0 L' := by unfold Vge; rwa [h2]
      exact ⟨by simpa using hC.add hL', hL'⟩
  refine ⟨hBoth.1, hBoth.2, addErr he hδ ?_, addErr he' hδ' ?_⟩
  · unfold Vge; rw [← h1]; exact hBoth.1
  · unfold Vge; rw [← h2]; exact hBoth.2

/-- Order-parametric form of `sourceLogRatio_integral_and_close`. -/
theorem sourceLogRatio_integral_and_close_of_order {L L' a a' δ δ' : F} {r : ℤ}
    (hr : 1 ≤ r) (he : L = a * (1 + δ)) (he' : L' = a' * (1 + δ'))
    (hδ : Vge v r δ) (hδ' : Vge v r δ') (hC : Vge v 0 (L - L'))
    (ha : Vge v 0 a ∨ Vge v 0 a') :
    Vge v 0 L ∧ Vge v 0 L' ∧ Vge v r (L - a) ∧ Vge v r (L' - a') := by
  have valRel {X γ e : F} (h : X = γ * (1 + e)) (herr : Vge v r e) : v X = v γ := by
    rw [h, v.map_mul, val_one_add (herr.mono hr), add_zero]
  have addErr {X γ e : F} (h : X = γ * (1 + e)) (herr : Vge v r e) (hγ : Vge v 0 γ) :
      Vge v r (X - γ) := by
    rw [show X - γ = γ * e by rw [h]; ring]
    simpa using hγ.mul herr
  have h1 := valRel he hδ
  have h2 := valRel he' hδ'
  have hBoth : Vge v 0 L ∧ Vge v 0 L' := by
    rcases ha with ha | ha
    · have hL : Vge v 0 L := by unfold Vge; rwa [h1]
      exact ⟨hL, by simpa using hL.sub hC⟩
    · have hL' : Vge v 0 L' := by unfold Vge; rwa [h2]
      exact ⟨by simpa using hC.add hL', hL'⟩
  refine ⟨hBoth.1, hBoth.2, addErr he hδ ?_, addErr he' hδ' ?_⟩
  · unfold Vge; rw [← h1]; exact hBoth.1
  · unfold Vge; rw [← h2]; exact hBoth.2

/-- The gap label is close to the first plain ratio. In the application
`n = h*a - (h-1)*a'`, with `a = u/h` and `a' = (u-n)/(h-1)`. -/
theorem sourceLogRatio_gap {L L' a a' δ δ' h n : F} {k : ℤ} (hk : 0 ≤ k) (hk4 : k ≤ 4)
    (he : L = a * (1 + δ)) (he' : L' = a' * (1 + δ'))
    (hδ : Vge v 4 δ) (hδ' : Vge v 4 δ') (hC : Vge v k (L - L'))
    (ha : Vge v 0 a ∨ Vge v 0 a') (hh : Vge v 0 h) (hn : n = h * a - (h - 1) * a') :
    Vge v k (L - n) := by
  obtain ⟨-, -, hL, hL'⟩ := sourceLogRatio_integral_and_close he he' hδ hδ' (hC.mono hk) ha
  have h_1 : Vge v 0 (1 : F) := by rw [Vge, v.map_one]; rfl
  have hL'' : Vge v k (L - a') := by simpa using hC.add (hL'.mono hk4)
  rw [show L - n = h * (L - a) - (h - 1) * (L - a') by rw [hn]; ring]
  simpa using (hh.mul (hL.mono hk4)).sub ((hh.sub h_1).mul hL'')

/-- Arbitrary-order version of `sourceLogRatio_gap`. The fixed-order
statement above is the specialization `r = 4`; this form lets deeper formal
parameters improve the order of the resulting gap congruence. -/
theorem sourceLogRatio_gap_of_order {L L' a a' δ δ' h n : F} {k r : ℤ}
    (hk : 0 ≤ k) (hr : 1 ≤ r) (hkr : k ≤ r)
    (he : L = a * (1 + δ)) (he' : L' = a' * (1 + δ'))
    (hδ : Vge v r δ) (hδ' : Vge v r δ') (hC : Vge v k (L - L'))
    (ha : Vge v 0 a ∨ Vge v 0 a') (hh : Vge v 0 h)
    (hn : n = h * a - (h - 1) * a') : Vge v k (L - n) := by
  obtain ⟨-, -, hLa, hL'a⟩ :=
    sourceLogRatio_integral_and_close_of_order hr he he' hδ hδ' (hC.mono hk) ha
  have h_1 : Vge v 0 (1 : F) := by rw [Vge, v.map_one]; rfl
  have hL'a' : Vge v k (L' - a') := by
    unfold Vge at *
    exact le_trans (by exact_mod_cast hkr) hL'a
  have hLa' : Vge v k (L - a) := by
    unfold Vge at *
    exact le_trans (by exact_mod_cast hkr) hLa
  have hL'' : Vge v k (L - a') := by simpa using hC.add hL'a'
  rw [show L - n = h * (L - a) - (h - 1) * (L - a') by rw [hn]; ring]
  simpa using (hh.mul hLa').sub ((hh.sub h_1).mul hL'')

/-- Combine two different formal-parameter orders; the weaker error order
controls the common gap congruence. -/
theorem sourceLogRatio_gap_of_two_orders {L L' a a' δ δ' h n : F}
    {k r s : ℤ} (hk : 0 ≤ k) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hkr : k ≤ min r s)
    (he : L = a * (1 + δ)) (he' : L' = a' * (1 + δ'))
    (hδ : Vge v r δ) (hδ' : Vge v s δ') (hC : Vge v k (L - L'))
    (ha : Vge v 0 a ∨ Vge v 0 a') (hh : Vge v 0 h)
    (hn : n = h * a - (h - 1) * a') : Vge v k (L - n) := by
  have hδmin : Vge v (min r s) δ := hδ.mono (min_le_left r s)
  have hδ'min : Vge v (min r s) δ' := hδ'.mono (min_le_right r s)
  exact sourceLogRatio_gap_of_order (r := min r s) hk (by omega) hkr he he'
    hδmin hδ'min hC ha hh hn

/-- An approximation error in a valued extension descends to the base field
at every order when the field embedding preserves valuations. -/
theorem sourceRelativeError_descends_of_order
    {F K : Type*} [Field F] [Field K]
    (f : F →+* K) (hf_inj : Function.Injective f)
    {v : AddValuation F (WithTop ℤ)} {w : AddValuation K (WithTop ℤ)}
    (hf : ∀ x, w (f x) = v x) {L a : F} {δ : K} {r : ℤ}
    (he : f L = f a * (1 + δ)) (hδ : Vge w r δ) :
    ∃ e : F, Vge v r e ∧ L = a * (1 + e) := by
  by_cases ha : a = 0
  · refine ⟨0, Vge.zero _, ?_⟩
    have he' : f L = f 0 := by simpa [ha] using he
    have hL : L = 0 := hf_inj he'
    simp [ha, hL]
  · refine ⟨L / a - 1, ?_, ?_⟩
    · have hδ' : f (L / a - 1) = δ := by
        rw [map_sub, map_div₀, map_one, he, mul_comm (f a), mul_div_cancel_right₀ _ ((map_ne_zero f).2 ha)]
        ring
      unfold Vge at hδ ⊢
      rw [← hf, hδ']
      exact hδ
    · field_simp
      ring

end Gap
end
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

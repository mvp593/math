/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import SharpRate
import AdaptiveArityCore

/-! Integer arity selection and the logarithmic decrease on a recursive edge. -/

namespace AdaptiveTape

theorem interchangeExponent_squared_bounds (b w : ℕ) :
    let e := interchangeExponent b w
    (2 ^ b * e) ^ 2 ≤ Nat.log 2 (2 + w) ∧
      Nat.log 2 (2 + w) + 1 ≤ (2 ^ b * (e + 1)) ^ 2 := by
  dsimp only
  let L := Nat.log 2 (2 + w)
  let d : ℕ := 2 ^ b
  have hd : 0 < d := by positivity
  change (d * (L.sqrt / d)) ^ 2 ≤ L ∧ L + 1 ≤ (d * (L.sqrt / d + 1)) ^ 2
  have lo : d * (L.sqrt / d) ≤ L.sqrt := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self L.sqrt d
  have hi : L.sqrt < d * (L.sqrt / d + 1) := by
    rw [Nat.mul_comm d]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  exact ⟨Nat.le_sqrt'.mp lo, Nat.succ_le_of_lt (Nat.sqrt_lt'.mp hi)⟩

theorem interchangeArity_odd {b w : ℕ} (he : 0 < interchangeExponent b w) :
    Odd (interchangeArity b w) := by
  obtain ⟨e, he'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
  refine ⟨2 ^ e, ?_⟩
  rw [interchangeArity, he', pow_succ]
  omega

/-- An explicit width threshold makes the integer-selected arity exceed any
positive target. This supplies the eventual-growth cutoff needed to apply a
configured fixed-arity selector at each adaptive width. -/
theorem interchangeArity_ge_of_width_ge {b w target : ℕ}
    (hwidth : 2 ^ ((2 ^ b * Nat.clog 2 target) ^ 2) ≤ w) :
    target ≤ interchangeArity b w := by
  let d := 2 ^ b
  let q := Nat.clog 2 target
  have hpw : 2 ^ ((d * q) ^ 2) ≤ 2 + w := by
    dsimp [d, q]
    omega
  have hlog : (d * q) ^ 2 ≤ Nat.log 2 (2 + w) :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) hpw
  have hroot : d * q ≤ (Nat.log 2 (2 + w)).sqrt :=
    Nat.le_sqrt'.mpr hlog
  have hq : q ≤ interchangeExponent b w := by
    unfold interchangeExponent
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < (2 : ℕ) ^ b)).mpr
    simpa [d, q, Nat.mul_comm] using hroot
  have htargetPow : target ≤ 2 ^ q := Nat.le_pow_clog (by decide : 1 < 2) target
  have hpow : 2 ^ q ≤ 2 ^ interchangeExponent b w :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hq
  unfold interchangeArity
  omega

/-- This integer cutoff gives enough arity to absorb the constant factor
introduced by the offsets in `log (2 + w)`. -/
theorem interchangeExponent_ge_five {b w : ℕ}
    (h : (5 * 2 ^ b) ^ 2 ≤ Nat.log 2 (2 + w)) :
    5 ≤ interchangeExponent b w := by
  unfold interchangeExponent
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < (2 : ℕ) ^ b)).mpr
  exact Nat.le_sqrt'.mpr h

/-- Every child of width at most `w / interchangeArity b w` satisfies the
width decrease required by `AdaptiveWidthPath` above the integer cutoff. -/
theorem interchangeArity_log_drop {b w child : ℕ}
    (hcut : (5 * 2 ^ b) ^ 2 ≤ Nat.log 2 (2 + w))
    (hchild : child * interchangeArity b w ≤ w) :
    (Real.sqrt (Real.log 2) / (2 * (2 : ℝ) ^ b)) * Real.sqrt (Real.log (2 + w)) ≤
      Real.log (2 + w) - Real.log (2 + child) := by
  let e := interchangeExponent b w
  let L := Nat.log 2 (2 + w)
  have he5 : 5 ≤ e := interchangeExponent_ge_five hcut
  have heLe : e ≤ L := (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
  have hp : 2 ^ e ≤ 2 + w :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) heLe).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hproduct : 2 ^ e * (2 + child) ≤ 4 * (2 + w) := by
    have hsmall : child * 2 ^ e ≤ w := by
      refine (Nat.mul_le_mul_left child ?_).trans hchild
      exact Nat.le_add_left _ _
    rw [Nat.mul_add, Nat.mul_comm (2 ^ e) child]
    omega
  have hproduct' : (2 : ℝ) ^ e * (2 + child) ≤ 4 * (2 + w) := by
    exact_mod_cast hproduct
  have hlogs := Real.log_le_log (by positivity) hproduct'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) (by positivity),
    show Real.log 4 = 2 * Real.log 2 by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num] at hlogs
  have hupper : Real.log (2 + w) ≤ ((L : ℝ) + 1) * Real.log 2 := by
    have hpow : (2 + w : ℕ) ≤ 2 ^ (L + 1) := by
      apply le_of_lt
      exact Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _)
    have hp' : (2 + (w : ℝ)) ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast hpow
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using
      (Real.log_le_log (by positivity) hp')
  have hsq : (L : ℝ) + 1 ≤ ((2 : ℝ) ^ b * ((e : ℝ) + 1)) ^ 2 := by
    exact_mod_cast (interchangeExponent_squared_bounds b w).2
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt : Real.sqrt (Real.log (2 + w)) ≤
      (2 : ℝ) ^ b * ((e : ℝ) + 1) * Real.sqrt (Real.log 2) := by
    have hle := hupper.trans (mul_le_mul_of_nonneg_right hsq hln.le)
    have hroot := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hroot
    exact hroot
  have hc : 0 ≤ Real.sqrt (Real.log 2) / (2 * (2 : ℝ) ^ b) := by positivity
  have hcancel :
      (Real.sqrt (Real.log 2) / (2 * (2 : ℝ) ^ b)) *
          ((2 : ℝ) ^ b * ((e : ℝ) + 1) * Real.sqrt (Real.log 2)) =
        (((e : ℝ) + 1) / 2) * Real.log 2 := by
    have hpow : (2 : ℝ) ^ b ≠ 0 := by positivity
    calc
      _ = (((e : ℝ) + 1) / 2) * Real.sqrt (Real.log 2) ^ 2 := by
        field_simp [hpow]
      _ = _ := by rw [Real.sq_sqrt hln.le]
  calc
    _ ≤ (Real.sqrt (Real.log 2) / (2 * (2 : ℝ) ^ b)) *
        ((2 : ℝ) ^ b * ((e : ℝ) + 1) * Real.sqrt (Real.log 2)) :=
      mul_le_mul_of_nonneg_left hsqrt hc
    _ = (((e : ℝ) + 1) / 2) * Real.log 2 := hcancel
    _ ≤ ((e : ℝ) - 2) * Real.log 2 := by
      have he5' : (5 : ℝ) ≤ e := by exact_mod_cast he5
      exact mul_le_mul_of_nonneg_right (by linarith) hln.le
    _ ≤ Real.log (2 + w) - Real.log (2 + child) := by linarith

/-- The actual equal-width slot calculation in an interchange frame gives
the child-width hypothesis needed by `interchangeArity_log_drop`. The
leading control fragment is removed first; each of the `m+2a` slots then
has width `floor((w-control)/(m+2a))`. -/
theorem interchangeFrame_slotWidth_mul_arity_le
    (parameter width control reserves : ℕ)
    (_controlFits : control ≤ width) :
    let m := interchangeArity parameter width
    let slotWidth := (width - control) / (m + 2 * reserves)
    slotWidth * m ≤ width := by
  dsimp only
  let m := interchangeArity parameter width
  let d := m + 2 * reserves
  let f := (width - control) / d
  have hm : m ≤ d := by dsimp [d]; omega
  have divBound : (width - control) / d * d ≤ width - control := Nat.div_mul_le_self _ _
  have slotBound : f * m ≤ f * d := Nat.mul_le_mul_left f hm
  change f * m ≤ width
  calc
    f * m ≤ f * d := slotBound
    _ ≤ width - control := by simpa [f] using divBound
    _ ≤ width := Nat.sub_le _ _

/-- The quotient and remainder split leaves a legal trailing remainder after
the leading control fragment and all reserve/main slots. This is the concrete
shape equation that an emitted recursive frame must expose. -/
theorem interchangeFrame_slot_partition_le
    (parameter width control reserves : ℕ)
    (controlFits : control ≤ width) :
    let m := interchangeArity parameter width
    let slotWidth := (width - control) / (m + 2 * reserves)
    control + (m + 2 * reserves) * slotWidth ≤ width := by
  dsimp only
  let m := interchangeArity parameter width
  let d := m + 2 * reserves
  let f := (width - control) / d
  have hd : 0 < d := by
    dsimp [d, m, interchangeArity]
    positivity
  have divBound : (width - control) / d * d ≤ width - control := Nat.div_mul_le_self _ _
  have ordered : d * f ≤ width - control := by
    simpa only [f, Nat.mul_comm] using divBound
  change control + d * f ≤ width
  calc
    control + d * f ≤ control + (width - control) := Nat.add_le_add_left ordered _
    _ ≤ width := by omega

/-- A recursively emitted slot is strictly smaller in the logarithmic rank
whenever the selected adaptive arity is above the integer cutoff. -/
theorem interchangeFrame_slot_log_drop {parameter width control reserves child : ℕ}
    (hcut : (5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + width))
    (_controlFits : control ≤ width)
    (childFits : child ≤
      (width - control) / (interchangeArity parameter width + 2 * reserves)) :
    (Real.sqrt (Real.log 2) / (2 * (2 : ℝ) ^ parameter)) *
        Real.sqrt (Real.log (2 + width)) ≤
      Real.log (2 + width) - Real.log (2 + child) := by
  have childMul : child * interchangeArity parameter width ≤ width := by
    have fBound := Nat.div_mul_le_self (width - control)
      (interchangeArity parameter width + 2 * reserves)
    have mBound : interchangeArity parameter width ≤
        interchangeArity parameter width + 2 * reserves := by omega
    have scaled := Nat.mul_le_mul_left child mBound
    calc
      child * interchangeArity parameter width ≤
          child * (interchangeArity parameter width + 2 * reserves) := scaled
      _ ≤ (width - control) / (interchangeArity parameter width + 2 * reserves) *
          (interchangeArity parameter width + 2 * reserves) :=
        Nat.mul_le_mul_right _ childFits
      _ ≤ width - control := fBound
      _ ≤ width := Nat.sub_le _ _
  exact interchangeArity_log_drop hcut childMul

/-- A square-logarithmic setup charge for the chosen arity can be bounded by
an arbitrarily small multiple of the logarithmic width. -/
theorem interchangeArity_sq_log_mul {b w : ℕ} (he : 0 < interchangeExponent b w) :
    ((2 : ℝ) ^ b) ^ 2 * Real.log (interchangeArity b w) ^ 2 ≤
      4 * Real.log 2 * Real.log (2 + w) := by
  let e := interchangeExponent b w
  let L := Nat.log 2 (2 + w)
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmUpper : interchangeArity b w ≤ 2 ^ (e + 1) := by
    change 1 + 2 ^ e ≤ 2 ^ (e + 1)
    have := Nat.two_pow_pos e
    rw [pow_succ]
    omega
  have hmLower : 1 ≤ (interchangeArity b w : ℝ) := by
    have h : 1 ≤ interchangeArity b w := Nat.le_add_right 1 (2 ^ e)
    exact_mod_cast h
  have hlog : Real.log (interchangeArity b w) ≤ 2 * (e : ℝ) * Real.log 2 := by
    have hcast : (interchangeArity b w : ℝ) ≤ (2 : ℝ) ^ (e + 1) := by
      exact_mod_cast hmUpper
    have h := Real.log_le_log (zero_lt_one.trans_le hmLower) hcast
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
    have he' : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hln.le)
  have hwidth : (L : ℝ) * Real.log 2 ≤ Real.log (2 + w) := by
    have hpow : 2 ^ L ≤ 2 + w := Nat.pow_log_le_self 2 (by omega)
    have hcast : (2 : ℝ) ^ L ≤ 2 + (w : ℝ) := by exact_mod_cast hpow
    simpa only [Real.log_pow] using (Real.log_le_log (by positivity) hcast)
  have hsq : ((2 : ℝ) ^ b * (e : ℝ)) ^ 2 ≤ (L : ℝ) := by
    exact_mod_cast (interchangeExponent_squared_bounds b w).1
  have hscaled := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (2 : ℝ) ^ b)
  calc
    _ = ((2 : ℝ) ^ b * Real.log (interchangeArity b w)) ^ 2 := by ring
    _ ≤ ((2 : ℝ) ^ b * (2 * (e : ℝ) * Real.log 2)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by positivity) (Real.log_nonneg hmLower)) hscaled _
    _ = (4 * Real.log 2) * (((2 : ℝ) ^ b * (e : ℝ)) ^ 2 * Real.log 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hsq hln.le).trans hwidth) (by positivity)

/-- Choose the fixed shift parameter once for the local setup and space
budgets. The conclusion holds uniformly over the recursive widths. -/
theorem exists_interchangeArity_setup_budget {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ b : ℕ, ∀ w : ℕ, 0 < interchangeExponent b w →
      C * Real.log (interchangeArity b w) ^ 2 ≤ η * Real.log (2 + w) := by
  obtain ⟨b, hb⟩ :=
    pow_unbounded_of_one_lt ((4 * C * Real.log 2) / η) (show (1 : ℝ) < 4 by norm_num)
  have hd : ((2 : ℝ) ^ b) ^ 2 = (4 : ℝ) ^ b := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm b 2]
  have hbudget : 4 * C * Real.log 2 ≤ η * ((2 : ℝ) ^ b) ^ 2 := by
    rw [hd, mul_comm η]
    exact (div_lt_iff₀ hη).mp hb |>.le
  refine ⟨b, fun w he => ?_⟩
  have hw : 0 ≤ Real.log (2 + w) := Real.log_nonneg (by
    have hw' : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    linarith)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((2 : ℝ) ^ b) ^ 2)).mp
  calc
    _ = C * (((2 : ℝ) ^ b) ^ 2 * Real.log (interchangeArity b w) ^ 2) := by ring
    _ ≤ C * (4 * Real.log 2 * Real.log (2 + w)) :=
      mul_le_mul_of_nonneg_left (interchangeArity_sq_log_mul he) hC
    _ = (4 * C * Real.log 2) * Real.log (2 + w) := by ring
    _ ≤ (η * ((2 : ℝ) ^ b) ^ 2) * Real.log (2 + w) :=
      mul_le_mul_of_nonneg_right hbudget hw
    _ = _ := by ring

end AdaptiveTape

#print axioms AdaptiveTape.interchangeArity_log_drop
#print axioms AdaptiveTape.exists_interchangeArity_setup_budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

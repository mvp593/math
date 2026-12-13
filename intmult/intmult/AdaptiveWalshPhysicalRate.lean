/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPhysicalCore
import AdaptiveWalshRectangleSystem
import AdaptiveWalshKernelFactorization
import OAI.Computability.NearSquareRoot.Asymptotic

/-! # Rate for the actual physical charge, divided by `√(A k)`

The charge is (see `AdaptiveWalshPhysicalCore.physicalCharge`)
`↑(4 * walshWindowDegree k * (commonAxes k * (2 * freeDegree k + 1)))
  + 4 * (A k : ℝ) / (walshQueryCount k : ℝ)^3`,
where `commonAxes k = 2 * (walshRoutingGeometry d b).D` and
`freeDegree k = (1 + b)^(2 * d)` are *private* abbreviations in
`AdaptiveWalshCoreRequestBudget`; they are used here definitionally, at the
actual parameters `d = walshHalfLabels k`, `b = walshAlphabetExponent k`,
`q = walshQueryCount k`, `e = walshQueryExponent k`.

Unconditional ingredients (all rechecked from the built oleans):
* `walshRoutingGeometry d b` is built with first component
  `(walshRectangleSystem d b).D = 1 + 2 * d * 2 ^ b` (proved here by unfolding
  the constructing definitions).
* `A k = 2 * (q + 2 * d * 2^b)` definitionally, so `D ≤ A k` and `√q ≤ √A k`.
* Incidence factor: `(1 + 2d·2^b) * (2(1+b)^(2d)+1) ≤ 2^E` with
  `E = clog2(1+2d) + b + 2 + (2d)·clog2(1+b)` (proved here), and
  `E ≤ 16 * d * c`, `E^2 ≤ 512 * e * c`, where `c = clog2 (2+e)`
  (proved here from `walshHalfLabels_bounds`, `walshLabelAlphabet_bounds`).
* `walshWindowDegree k = 4 * (Nat.sqrt (q * (6 * (e+1))) + 1)`.

With `t = log q`, the window degree has a `√q` factor which is paid by
`√(A k) ≥ √q`. We bound the repair term separately by splitting the
square root of the arity. The final exponent uses absolute constant 200.
-/

open AdaptiveTape AdaptiveTape.SharedExecution WalshGeneratedPhysical
open OAI.Computability.NearSquareRoot (clog_le_logScale logScale)

namespace AdaptiveWalshPhysicalRate

/-- `t = log (walshQueryCount k)` (real logarithm). -/
noncomputable def tval (k : ℕ) : ℝ := Real.log (walshQueryCount k : ℝ)

/-- `23 * 7 = 161 ≤ 200`: the absolute constant of the final theorem. -/
noncomputable def Cval : ℝ := 200

/-- `ℝ≥0` coercion warning-free `≤` for reals is `LE.le`; the error messages
showed `Real.le✝` because `Real.log` etc. — no, the issue is that
`abs_le` returns an `And`, and `.2` projected fine elsewhere; the failures
below at `hb.1` were because `Real.exp_bound` returns `|exp x - ∑| ≤ …`,
a single `≤` (not an `And`). Fixed by using `abs_le.mp`.
-/
theorem exp_one_le_three : Real.exp 1 ≤ 3 := by
  have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ] at hb
  have h := (abs_le.mp hb).2
  nlinarith only [h]

/-- `log 2 ≥ 1/2`: `exp (1/2) ≤ 2` since `(exp (1/2))^2 = exp 1 ≤ 3 ≤ 4`. -/
theorem log_two_ge_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have hexp1 : Real.exp 1 ≤ 4 := by linarith [exp_one_le_three]
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]; nlinarith [hexp1]
  have hle : Real.exp (1 / 2 : ℝ) ≤ 2 := le_of_sq_le_sq hsq (by norm_num)
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr hle

/-- `log 2 ≤ 1`: `2 ≤ exp 1` from `add_one_le_exp`. -/
theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)

/-- `1 ≤ log 3`: `exp 1 ≤ 3`. -/
theorem one_le_log_three : (1 : ℝ) ≤ Real.log 3 :=
  (Real.le_log_iff_exp_le (by norm_num)).mpr exp_one_le_three

theorem queryCount_pos (k : ℕ) : 0 < walshQueryCount k := by
  unfold walshQueryCount; positivity

/-- `q ≥ 3` since `q = 1 + 2^e`, `e ≥ 1`. -/
theorem queryCount_ge_three (k : ℕ) : 3 ≤ walshQueryCount k := by
  have h : 2 ≤ 2 ^ walshQueryExponent k := by
    calc (2:ℕ) = 2 ^ 1 := rfl
    _ ≤ 2 ^ walshQueryExponent k := Nat.pow_le_pow_right (by decide) (Nat.two_pow_pos _)
  unfold walshQueryCount
  omega

theorem tval_pos (k : ℕ) : 0 < tval k := by
  unfold tval
  apply Real.log_pos
  have hq : 1 < walshQueryCount k := by have := queryCount_ge_three k; omega
  have h : (1:ℝ) < walshQueryCount k := by exact_mod_cast hq
  exact h

theorem one_le_tval (k : ℕ) : (1 : ℝ) ≤ tval k := by
  unfold tval
  have h : Real.log 3 ≤ Real.log (walshQueryCount k : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast queryCount_ge_three k)
  linarith [one_le_log_three, h]

/-- `e ≤ 2 * t`: `2^e ≤ q` gives `(e:ℝ) * log 2 ≤ t`. -/
theorem exponent_le_two_t (k : ℕ) : (walshQueryExponent k : ℝ) ≤ 2 * tval k := by
  have hpow : (2 : ℝ) ^ walshQueryExponent k ≤ walshQueryCount k := by
    unfold walshQueryCount
    exact_mod_cast Nat.le_add_left (2 ^ walshQueryExponent k) 1
  have hlog : (walshQueryExponent k : ℝ) * Real.log 2 ≤ tval k := by
    have h := Real.log_le_log (by positivity : (0:ℝ) < 2 ^ walshQueryExponent k) hpow
    rw [Real.log_pow] at h
    exact h
  have h := log_two_ge_half
  have he0 : (0:ℝ) ≤ walshQueryExponent k := by positivity
  nlinarith only [hlog, h, he0, tval_pos k]

/-- `c = clog2 (2+e) ≤ 20 * log (2 + t)`. -/
theorem clog_e_le (k : ℕ) :
    (Nat.clog 2 (2 + walshQueryExponent k) : ℝ) ≤ 20 * Real.log (2 + tval k) := by
  have ht : 0 < tval k := tval_pos k
  have ht1 : (1:ℝ) ≤ tval k := one_le_tval k
  have he : (walshQueryExponent k : ℝ) ≤ 2 * tval k := exponent_le_two_t k
  have hc := clog_le_logScale (n := 2 + walshQueryExponent k) (by omega)
  have hcle : (Nat.clog 2 (2 + walshQueryExponent k) : ℝ) ≤
      ((max 1 (Nat.clog 2 (2 + walshQueryExponent k)) : ℕ) : ℝ) := by
    exact_mod_cast le_max_right 1 _
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2 : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hlog2pos]
    have := log_two_ge_half
    linarith
  have hlognn : (0:ℝ) ≤ Real.log (2 + tval k) := Real.log_nonneg (by linarith)
  have hlog2t : (1:ℝ) ≤ Real.log (2 + tval k) := by
    have h : Real.log 3 ≤ Real.log (2 + tval k) := by
      apply Real.log_le_log (by norm_num)
      linarith
    linarith [one_le_log_three, h]
  have hscale : logScale (2 + walshQueryExponent k) ≤ 4 * Real.log (2 + tval k) := by
    unfold logScale
    have h1 : Real.log ((2 + walshQueryExponent k : ℕ) : ℝ) ≤
        2 * Real.log (2 + tval k) := by
      have hle : ((2 + walshQueryExponent k : ℕ) : ℝ) ≤ (2 + tval k) ^ 2 := by
        push_cast
        nlinarith only [he, ht, sq_nonneg (tval k), ht1]
      have h2 := Real.log_le_log (by positivity : (0:ℝ) < ((2 + walshQueryExponent k : ℕ) : ℝ)) hle
      rwa [Real.log_pow] at h2
    push_cast at h1 ⊢
    linarith [h1, hlog2t, hlognn]
  have hnn : (0:ℝ) ≤ logScale (2 + walshQueryExponent k) := by
    unfold logScale
    have h1 : ((2 + walshQueryExponent k : ℕ) : ℝ) ≥ 1 := by
      have : (1:ℕ) ≤ 2 + walshQueryExponent k := by omega
      exact_mod_cast this
    have h0 : (0:ℝ) ≤ Real.log ((2 + walshQueryExponent k : ℕ) : ℝ) :=
      Real.log_nonneg h1
    linarith
  have hmax : ((max 1 (Nat.clog 2 (2 + walshQueryExponent k)) : ℕ) : ℝ) ≤
      3 * logScale (2 + walshQueryExponent k) := by
    nlinarith only [hc, hlog2, hnn]
  calc (Nat.clog 2 (2 + walshQueryExponent k) : ℝ)
      ≤ 3 * logScale (2 + walshQueryExponent k) := hcle.trans hmax
    _ ≤ 3 * (4 * Real.log (2 + tval k)) :=
        mul_le_mul_of_nonneg_left hscale (by norm_num)
    _ ≤ 20 * Real.log (2 + tval k) := by linarith [hlognn]

/-- `1 ≤ log (2 + t)` for all `k`. -/
theorem one_le_log_two_add (k : ℕ) : (1:ℝ) ≤ Real.log (2 + tval k) := by
  have h : Real.log 3 ≤ Real.log (2 + tval k) :=
    Real.log_le_log (by norm_num) (by linarith [one_le_tval k])
  linarith [one_le_log_three, h]

/-- `(2d) * b ≤ 8 * (e + 1)` from `walshLabelAlphabet_bounds` and `d ≤ e`. -/
theorem label_bits_le (k : ℕ) :
    (2 * walshHalfLabels k) * walshAlphabetExponent k ≤ 8 * (walshQueryExponent k + 1) := by
  have h := (walshLabelAlphabet_bounds k).2
  have hd := (walshHalfLabels_bounds k).1
  omega

/-- Alphabet exponent bound: `b ≤ 4 * d * c + 2`, `c = clog2 (2+e)`. -/
theorem alphabet_le (k : ℕ) :
    walshAlphabetExponent k ≤
      4 * walshHalfLabels k * Nat.clog 2 (2 + walshQueryExponent k) + 2 := by
  let e := walshQueryExponent k
  let d := walshHalfLabels k
  let c := Nat.clog 2 (2 + e)
  have hd : 1 ≤ d := le_max_left ..
  have he : e < (d + 1) ^ 2 * c := (walshHalfLabels_bounds k).2.2
  have ht : (e + 1 + (d - 1)) / d ≤ 4 * d * c := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hd).2
    change e + 1 + (d - 1) < (4 * d * c + 1) * d
    rw [Nat.add_mul, Nat.one_mul]
    have h1 : (d + 1) ^ 2 * c ≤ (2 * d) ^ 2 * c :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    have h2 : (2 * d) ^ 2 * c = 4 * d * c * d := by ring
    omega
  unfold walshAlphabetExponent
  rw [walshQueryCount_clog]
  change 2 + (e + 1 + (d - 1)) / d ≤ 4 * d * c + 2
  omega

/-- The incidence exponent `E ≤ 16 * d * c`. -/
theorem incidenceExp_le (k : ℕ) :
    Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
      (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k) ≤
    16 * walshHalfLabels k * Nat.clog 2 (2 + walshQueryExponent k) := by
  let e := walshQueryExponent k
  let d := walshHalfLabels k
  let c := Nat.clog 2 (2 + e)
  let b := walshAlphabetExponent k
  have hd : 1 ≤ d := le_max_left ..
  have he : 1 ≤ e := Nat.two_pow_pos _
  have hc : 2 ≤ c := by
    show 2 ≤ Nat.clog 2 (2 + e)
    have hle : (2 + e) ≤ 2 ^ Nat.clog 2 (2 + e) := Nat.le_pow_clog (by decide : (1:ℕ) < 2) _
    by_contra! hsmall
    have h1 : Nat.clog 2 (2 + e) ≤ 1 := by omega
    have h2 : (2:ℕ) ^ Nat.clog 2 (2 + e) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) h1
    have h3 : (2:ℕ) ^ 1 = 2 := rfl
    omega
  have hep : e + 2 ≤ 2 ^ c := by
    have htmp : (2 + e) ≤ 2 ^ Nat.clog 2 (2 + e) := Nat.le_pow_clog (by decide : (1:ℕ) < 2) (2 + e)
    have hceq : (2:ℕ) ^ c = 2 ^ Nat.clog 2 (2 + e) := rfl
    omega
  have hcp : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
  have hde : d ≤ e := (walshHalfLabels_bounds k).1
  have h1 : Nat.clog 2 (1 + 2 * d) ≤ 2 * c := by
    apply Nat.clog_le_of_le_pow
    calc
      1 + 2 * d ≤ 2 * (e + 2) := by omega
      _ ≤ 2 * 2 ^ c := Nat.mul_le_mul_left _ hep
      _ = 2 ^ (c + 1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ 2 ^ (2 * c) := Nat.pow_le_pow_right (by decide) (by omega)
  have hb : b ≤ 4 * d * c + 2 := alphabet_le k
  have h2 : Nat.clog 2 (1 + b) ≤ 3 * c := by
    apply Nat.clog_le_of_le_pow
    calc
      1 + b ≤ 4 * d * c + 3 := by omega
      _ ≤ 4 * (e + 2) * c := by
          have h := Nat.mul_le_mul_right (4 * c) hde
          have hpos : 1 ≤ c := by omega
          nlinarith only [h, hpos]
      _ ≤ (2 ^ c) * (2 ^ c) * (2 ^ c) :=
          Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hc) hep) hcp
      _ = 2 ^ (3 * c) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hm := Nat.mul_le_mul_left (2 * d) h2
  rw [show (2 * d) * (3 * c) = 6 * (d * c) by ring] at hm
  rw [show (16 * d) * c = 16 * (d * c) by ring, show (4 * d) * c = 4 * (d * c) by ring] at *
  have hce1 : Nat.clog 2 (1 + 2 * walshHalfLabels k) = Nat.clog 2 (1 + 2 * d) := rfl
  have hce2 : Nat.clog 2 (2 + walshQueryExponent k) = c := rfl
  have hce3 : Nat.clog 2 (1 + walshAlphabetExponent k) = Nat.clog 2 (1 + b) := rfl
  rw [hce1, hce3]
  show Nat.clog 2 (1 + 2 * d) + b + 2 + (2 * d) * Nat.clog 2 (1 + b) ≤ 16 * (d * c)
  have hc_le : c ≤ d * c := Nat.le_mul_of_pos_left _ hd
  omega

/-- `E^2 ≤ 512 * e * c`. -/
theorem incidenceExp_sq_le (k : ℕ) :
    (Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
      (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) ^ 2 ≤
    512 * walshQueryExponent k * Nat.clog 2 (2 + walshQueryExponent k) := by
  let e := walshQueryExponent k
  let c := Nat.clog 2 (2 + e)
  let d := walshHalfLabels k
  have he : 1 ≤ e := Nat.two_pow_pos _
  have hce : c ≤ 2 * e := by
    apply Nat.clog_le_of_le_pow
    calc
      2 + e ≤ 2 * (e + 1) := by omega
      _ ≤ 2 * 2 ^ e := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
      _ = 2 ^ (e + 1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ 2 ^ (2 * e) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (16 * d * c) ^ 2 := Nat.pow_le_pow_left (incidenceExp_le k) _
    _ = 256 * (d ^ 2 * c) * c := by ring
    _ ≤ 256 * (max e c) * c :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (walshHalfLabels_bounds k).2.1)
    _ ≤ 512 * e * c := by
        rw [show 512 * e = 256 * (2 * e) by ring]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (max_le (by omega) hce))

/-- The incidence factor is at most `2^E`. -/
theorem incidence_le_pow (k : ℕ) :
    (1 + 2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k) *
      (2 * (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) + 1) ≤
    2 ^ (Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
      (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) := by
  let u := Nat.clog 2 (1 + 2 * walshHalfLabels k)
  let v := Nat.clog 2 (1 + walshAlphabetExponent k)
  let d := walshHalfLabels k
  let b := walshAlphabetExponent k
  have hd : 1 + 2 * d * 2 ^ b ≤ 2 ^ (u + b) := by
    calc
      _ ≤ (1 + 2 * d) * 2 ^ b := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_right (Nat.one_le_two_pow : 1 ≤ 2 ^ b) _
      _ ≤ 2 ^ u * 2 ^ b := Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
      _ = _ := (pow_add ..).symm
  have hi : 2 * (1 + b) ^ (2 * d) + 1 ≤ 2 ^ (2 + (2 * d) * v) := by
    calc
      _ ≤ 4 * (1 + b) ^ (2 * d) := by
        have : 1 ≤ (1 + b) ^ (2 * d) := Nat.one_le_pow _ _ (by omega)
        omega
      _ ≤ 4 * (2 ^ v) ^ (2 * d) := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
      _ = _ := by rw [← pow_mul, pow_add, Nat.mul_comm v]; rfl
  change _ ≤ 2 ^ (u + b + 2 + (2 * d) * v)
  exact (Nat.mul_le_mul hd hi).trans_eq (by rw [← pow_add, Nat.add_assoc (u + b)])

/-- `(x:ℕ) ≤ 2^(x)` style helper packaged as: `n ≤ 2^n`. -/
theorem le_two_pow (n : ℕ) : n ≤ 2 ^ n := Nat.le_of_lt (Nat.lt_two_pow_self)

/-- `√(e * c) ≤ 7 * √(t * log (2+t))`. -/
theorem sqrt_ec_le (k : ℕ) :
    Real.sqrt ((walshQueryExponent k : ℝ) *
      (Nat.clog 2 (2 + walshQueryExponent k) : ℝ)) ≤
    7 * Real.sqrt (tval k * Real.log (2 + tval k)) := by
  have ht : 0 < tval k := tval_pos k
  have he : (walshQueryExponent k : ℝ) ≤ 2 * tval k := exponent_le_two_t k
  have hc := clog_e_le k
  have hnn2 : (0:ℝ) ≤ (Nat.clog 2 (2 + walshQueryExponent k) : ℝ) := by positivity
  have hlognn : (0:ℝ) ≤ Real.log (2 + tval k) := by linarith [one_le_log_two_add k]
  have hprod : (walshQueryExponent k : ℝ) *
        (Nat.clog 2 (2 + walshQueryExponent k) : ℝ) ≤
      40 * (tval k * Real.log (2 + tval k)) := by
    have hm := mul_le_mul he hc hnn2 (by linarith : (0:ℝ) ≤ 2 * tval k)
    nlinarith only [hm, ht.le, hlognn]
  calc Real.sqrt ((walshQueryExponent k : ℝ) *
        (Nat.clog 2 (2 + walshQueryExponent k) : ℝ))
      ≤ Real.sqrt (40 * (tval k * Real.log (2 + tval k))) := Real.sqrt_le_sqrt hprod
    _ = Real.sqrt 40 * Real.sqrt (tval k * Real.log (2 + tval k)) := by
        rw [Real.sqrt_mul (by norm_num)]
    _ ≤ 7 * Real.sqrt (tval k * Real.log (2 + tval k)) := by
        have h40 : Real.sqrt (40 : ℝ) ≤ 7 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact mul_le_mul_of_nonneg_right h40 (Real.sqrt_nonneg _)

/-- `E (as real) ≤ 161 * √(t * log (2+t))`. -/
theorem incidenceExp_le_sqrt (k : ℕ) :
    ((Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
      (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) : ℝ) ≤
    161 * Real.sqrt (tval k * Real.log (2 + tval k)) := by
  have hsqR : (((Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
      (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) : ℝ)) ^ 2 ≤
      (23 * Real.sqrt ((walshQueryExponent k : ℝ) *
        (Nat.clog 2 (2 + walshQueryExponent k) : ℝ))) ^ 2 := by
    have h1 : (((Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
        (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) : ℝ)) ^ 2 ≤
        512 * ((walshQueryExponent k : ℝ) *
          (Nat.clog 2 (2 + walshQueryExponent k) : ℝ)) := by
      have h := incidenceExp_sq_le k
      have h' : ((Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
          (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) : ℝ) ^ 2 ≤
          ((512 * walshQueryExponent k *
            Nat.clog 2 (2 + walshQueryExponent k)) : ℕ) := by exact_mod_cast h
      push_cast at h' ⊢
      linarith [h']
    have h2 : (23 * Real.sqrt ((walshQueryExponent k : ℝ) *
          (Nat.clog 2 (2 + walshQueryExponent k) : ℝ))) ^ 2 =
        529 * ((walshQueryExponent k : ℝ) *
          (Nat.clog 2 (2 + walshQueryExponent k) : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
    rw [h2]
    nlinarith only [h1, mul_nonneg (by positivity : (0:ℝ) ≤ (walshQueryExponent k : ℝ))
      (by positivity : (0:ℝ) ≤ (Nat.clog 2 (2 + walshQueryExponent k) : ℝ))]
  have habs := le_of_sq_le_sq hsqR (by positivity)
  have hnn : (0:ℝ) ≤ ((Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
      (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) : ℝ) := by positivity
  calc _ ≤ 23 * Real.sqrt ((walshQueryExponent k : ℝ) *
        (Nat.clog 2 (2 + walshQueryExponent k) : ℝ)) := habs
    _ ≤ 23 * (7 * Real.sqrt (tval k * Real.log (2 + tval k))) :=
        mul_le_mul_of_nonneg_left (sqrt_ec_le k) (by norm_num)
    _ = 161 * Real.sqrt (tval k * Real.log (2 + tval k)) := by ring

/-- The incidence factor is at most `exp (161 * √(t * log (2+t)))`. -/
theorem incidence_le_exp (k : ℕ) :
    ((1 + 2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k) *
      (2 * (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) + 1) : ℝ) ≤
    Real.exp (161 * Real.sqrt (tval k * Real.log (2 + tval k))) := by
  have hE := incidenceExp_le_sqrt k
  have hlog := log_two_le_one
  have hpos := Real.sqrt_nonneg (tval k * Real.log (2 + tval k))
  have hE1 : (((Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
        (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) : ℝ)) *
        Real.log 2 ≤ 161 * Real.sqrt (tval k * Real.log (2 + tval k)) := by
    have hnn : (0:ℝ) ≤ ((Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
        (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) : ℝ) := by positivity
    nlinarith only [hE, hlog, hnn, hpos]
  have h2 : (2 : ℝ) ^ (Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
        (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) ≤
      Real.exp (161 * Real.sqrt (tval k * Real.log (2 + tval k))) := by
    have heq : (2 : ℝ) ^ (Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
          (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) =
        Real.exp (((Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
          (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) : ℝ) *
          Real.log 2) := by
      have hrewrite : ((Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
          (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) : ℝ) * Real.log 2 =
          ((Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
          (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) : ℕ) * Real.log 2 := by
        push_cast; ring
      rw [hrewrite, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    rw [heq]
    exact Real.exp_le_exp.mpr hE1
  calc ((1 + 2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k) *
        (2 * (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) + 1) : ℝ)
      ≤ (2 : ℝ) ^ (Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
          (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) := by
        exact_mod_cast incidence_le_pow k
    _ ≤ _ := h2

/-- Route dimension at the actual parameters, by unfolding the constructions:
`walshRoutingGeometry d b` has `D = (walshRectangleSystem d b).D = 1 + 2*d*2^b`. -/
theorem routingD_eq (d b : ℕ) :
    (walshRoutingGeometry d b).D = 1 + 2 * d * 2 ^ b := by
  show (walshRectangleSystem d b).D = _
  rfl

/-- `A k = 2 * (q + 2 * d * 2^b)` by unfolding the abbrev chain. -/
theorem arity_eq (k : ℕ) :
    A k = 2 * (walshQueryCount k +
      2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k) := by
  show WalshGeneratedAxes k = _
  unfold WalshGeneratedAxes OAI.Computability.NearSquareRoot.BinaryQuery.Arity
  ring

/-- `q ≤ A k`. -/
theorem queryCount_le_arity (k : ℕ) : walshQueryCount k ≤ A k := by
  rw [arity_eq]; omega

/-- `D ≤ A k` at the actual parameters. -/
theorem routingD_le_arity (k : ℕ) :
    (walshRoutingGeometry (walshHalfLabels k) (walshAlphabetExponent k)).D ≤ A k := by
  rw [routingD_eq, arity_eq]
  have hq := queryCount_pos k
  omega

theorem arity_pos' (k : ℕ) : 0 < A k := (queryCount_pos k).trans_le (queryCount_le_arity k)

/-- Window degree divided by `√q`:
`(walshWindowDegree k : ℝ) / √q ≤ 20 * √(t * log (2+t)) + 20`. -/
theorem windowDegree_div_sqrt_le (k : ℕ) :
    (walshWindowDegree k : ℝ) / Real.sqrt (walshQueryCount k : ℝ) ≤
      20 * Real.sqrt (tval k * Real.log (2 + tval k)) + 20 := by
  have ht : 0 < tval k := tval_pos k
  have ht1 : (1:ℝ) ≤ tval k := one_le_tval k
  have he : (walshQueryExponent k : ℝ) ≤ 2 * tval k := exponent_le_two_t k
  have hlog1 : (1:ℝ) ≤ Real.log (2 + tval k) := one_le_log_two_add k
  have hqpos : (0:ℝ) < walshQueryCount k := by exact_mod_cast queryCount_pos k
  have hclog : walshShiftMoment k = 6 * (walshQueryExponent k + 1) := by
    unfold walshShiftMoment walshShiftDegree
    rw [walshQueryCount_clog]
  have hdeg : walshWindowDegree k = 4 * (Nat.sqrt (walshQueryCount k *
      (6 * (walshQueryExponent k + 1))) + 1) := by
    unfold walshWindowDegree walshWindowRadius
    rw [hclog]
  have hsqrtNat : (Nat.sqrt (walshQueryCount k * (6 * (walshQueryExponent k + 1))) : ℝ) ≤
      Real.sqrt ((walshQueryCount k : ℝ) * (6 * (walshQueryExponent k + 1 : ℝ))) := by
    have h1 : (Nat.sqrt (walshQueryCount k * (6 * (walshQueryExponent k + 1))) : ℝ) ^ 2 ≤
        (walshQueryCount k : ℝ) * (6 * (walshQueryExponent k + 1 : ℝ)) := by
      have hle := Nat.sqrt_le' (walshQueryCount k * (6 * (walshQueryExponent k + 1)))
      exact_mod_cast hle
    have hsq : (Nat.sqrt (walshQueryCount k * (6 * (walshQueryExponent k + 1))) : ℝ) ^ 2 ≤
        (Real.sqrt ((walshQueryCount k : ℝ) * (6 * (walshQueryExponent k + 1 : ℝ)))) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      exact h1
    have habs := le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
    exact habs
  have hsqrtReal : Real.sqrt ((walshQueryCount k : ℝ) * (6 * (walshQueryExponent k + 1 : ℝ))) /
        Real.sqrt (walshQueryCount k : ℝ) ≤
      5 * Real.sqrt (tval k * Real.log (2 + tval k)) := by
    have hsplit : Real.sqrt ((walshQueryCount k : ℝ) * (6 * (walshQueryExponent k + 1 : ℝ))) =
        Real.sqrt (walshQueryCount k : ℝ) * Real.sqrt (6 * (walshQueryExponent k + 1 : ℝ)) :=
      Real.sqrt_mul hqpos.le _
    rw [hsplit, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hqpos).ne']
    have hle : Real.sqrt (6 * (walshQueryExponent k + 1 : ℝ)) ≤
        5 * Real.sqrt (tval k * Real.log (2 + tval k)) := by
      have hsq : 6 * (walshQueryExponent k + 1 : ℝ) ≤
          25 * (tval k * Real.log (2 + tval k)) := by
        push_cast
        nlinarith only [he, ht1, hlog1, ht, Real.sqrt_nonneg (tval k * Real.log (2 + tval k))]
      have h5 : (0:ℝ) ≤ 5 * Real.sqrt (tval k * Real.log (2 + tval k)) := by positivity
      have h : Real.sqrt (6 * (walshQueryExponent k + 1 : ℝ)) ≤
          5 * Real.sqrt (tval k * Real.log (2 + tval k)) := (Real.sqrt_le_left h5).mpr (by
        have heq : (5 * Real.sqrt (tval k * Real.log (2 + tval k))) ^ 2 =
            25 * (tval k * Real.log (2 + tval k)) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
        rw [heq]; exact hsq)
      exact h
    exact hle
  rw [hdeg]
  push_cast
  have hsqrtq : (1:ℝ) ≤ Real.sqrt (walshQueryCount k : ℝ) := by
    have h3 : (3:ℝ) ≤ walshQueryCount k := by exact_mod_cast queryCount_ge_three k
    have h := Real.sqrt_le_sqrt h3
    have h1 : Real.sqrt (1:ℝ) ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
    rw [Real.sqrt_one] at h1
    linarith [h, h1]
  have hdiv : (4:ℝ) * ((Nat.sqrt (walshQueryCount k *
        (6 * (walshQueryExponent k + 1))) : ℝ) + 1) / Real.sqrt (walshQueryCount k : ℝ) =
      4 * ((Nat.sqrt (walshQueryCount k * (6 * (walshQueryExponent k + 1))) : ℝ) /
        Real.sqrt (walshQueryCount k : ℝ)) +
      4 / Real.sqrt (walshQueryCount k : ℝ) := by ring
  rw [hdiv]
  have hmain : (Nat.sqrt (walshQueryCount k * (6 * (walshQueryExponent k + 1))) : ℝ) /
        Real.sqrt (walshQueryCount k : ℝ) ≤
      5 * Real.sqrt (tval k * Real.log (2 + tval k)) :=
    (div_le_div_of_nonneg_right hsqrtNat (Real.sqrt_pos.mpr hqpos).le).trans hsqrtReal
  have hsmall : (4:ℝ) / Real.sqrt (walshQueryCount k : ℝ) ≤ 20 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hqpos)]
    nlinarith only [hsqrtq]
  nlinarith only [hmain, hsmall]

/-- Repair term divided by `√(A k)`:
`4 * (A k) / q^3 / √(A k) = 4 * √(A k) / q^3 ≤ exp (161 * √(t * log (2+t)) + 3)`.
Since `A k = 2q + 4d·2^b ≤ 2q + 2 * 2^E` (incidence bound `hDpart`), and
`√(x + y) ≤ √x + √y` (`Real.sqrt_add_le`), `√A ≤ √(2q) + √(2 * 2^E) ≤
√(2q) + 2 * exp(E/2)`. Dividing by `q^3 ≥ 1`: `√(2q)/q^3 ≤ √(2q)/q^(1/2)…`
crude: `√(2q) ≤ 2q` (for `q ≥ 1`, `√(2q) ≤ 2q` since `2q ≤ (2q)^2`), and
`2q / q^3 = 2/q^2 ≤ 2`. And `2 * exp(E/2) / q^3 ≤ 2 * exp(E/2) ≤
exp (161 * √(t * log (2+t)) + 1)` since `E ≤ 161 * √(…)` and `2 ≤ exp 1`. -/
theorem repair_div_le_exp (k : ℕ) :
    4 * (A k : ℝ) / (walshQueryCount k : ℝ) ^ 3 / Real.sqrt (A k : ℝ) ≤
      Real.exp (161 * Real.sqrt (tval k * Real.log (2 + tval k)) + 3) := by
  have hE : ((Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
      (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) : ℝ) ≤
      161 * Real.sqrt (tval k * Real.log (2 + tval k)) := incidenceExp_le_sqrt k
  have hq3 : (0:ℝ) < walshQueryCount k := by exact_mod_cast queryCount_pos k
  have hq1 : (1:ℝ) ≤ walshQueryCount k := by exact_mod_cast queryCount_pos k
  have hApos : (0:ℝ) < A k := by exact_mod_cast arity_pos' k
  have hDpart : 1 + 2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k ≤
      2 ^ (Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
        (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) := by
    calc
      _ ≤ (1 + 2 * walshHalfLabels k) * 2 ^ walshAlphabetExponent k := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_right (Nat.one_le_two_pow : 1 ≤ 2 ^ walshAlphabetExponent k) _
      _ ≤ 2 ^ (Nat.clog 2 (1 + 2 * walshHalfLabels k)) * 2 ^ walshAlphabetExponent k :=
        Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
      _ = 2 ^ (Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k) := (pow_add ..).symm
      _ ≤ 2 ^ (Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
          (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
  have hAle : (A k : ℝ) ≤ 2 * walshQueryCount k +
      2 * (2 : ℝ) ^ (Nat.clog 2 (1 + 2 * walshHalfLabels k) +
        walshAlphabetExponent k + 2 +
        (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) := by
    have h1 : A k ≤ 2 * walshQueryCount k +
        2 * 2 ^ (Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
          (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) := by
      rw [arity_eq]
      have h2 : 2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k ≤
          2 ^ (Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
            (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) := by omega
      omega
    exact_mod_cast h1
  set E : ℝ := ((Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
    (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) : ℝ) with hEdef
  have hEnn : (0:ℝ) ≤ E := by positivity
  have hexpE : (2 : ℝ) ^ (Nat.clog 2 (1 + 2 * walshHalfLabels k) +
        walshAlphabetExponent k + 2 +
        (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) =
      Real.exp (E * Real.log 2) := by
    have hrewrite : E * Real.log 2 =
        ((Nat.clog 2 (1 + 2 * walshHalfLabels k) + walshAlphabetExponent k + 2 +
        (2 * walshHalfLabels k) * Nat.clog 2 (1 + walshAlphabetExponent k)) : ℕ) * Real.log 2 := by
      rw [hEdef]; push_cast; ring
    rw [hrewrite, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  have hsqrt_add : Real.sqrt (A k : ℝ) ≤
      Real.sqrt (2 * walshQueryCount k) + Real.sqrt (2 * Real.exp (E * Real.log 2)) := by
    rw [hexpE] at hAle
    calc Real.sqrt (A k : ℝ) ≤ Real.sqrt (2 * walshQueryCount k + 2 * Real.exp (E * Real.log 2)) :=
          Real.sqrt_le_sqrt hAle
      _ ≤ Real.sqrt (2 * walshQueryCount k) + Real.sqrt (2 * Real.exp (E * Real.log 2)) := by
          have hsq : (Real.sqrt (2 * walshQueryCount k + 2 * Real.exp (E * Real.log 2))) ^ 2 ≤
              (Real.sqrt (2 * walshQueryCount k) + Real.sqrt (2 * Real.exp (E * Real.log 2))) ^ 2 := by
            rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 * walshQueryCount k + 2 * Real.exp (E * Real.log 2)), add_pow_two, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 * walshQueryCount k), Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 * Real.exp (E * Real.log 2))]
            have hcross : (0:ℝ) ≤ 2 * (Real.sqrt (2 * walshQueryCount k) * Real.sqrt (2 * Real.exp (E * Real.log 2))) := by positivity
            linarith only [hcross]
          exact le_of_sq_le_sq hsq (by positivity)
  have hsqrt2q : Real.sqrt (2 * walshQueryCount k : ℝ) ≤ 2 * walshQueryCount k := by
    have hsq : (Real.sqrt (2 * walshQueryCount k : ℝ)) ^ 2 ≤ (2 * walshQueryCount k : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith only [hq1]
    exact le_of_sq_le_sq hsq (by positivity)
  have hsqrt2E : Real.sqrt (2 * Real.exp (E * Real.log 2)) ≤ 2 * Real.exp (E / 2) := by
    have hsq : (Real.sqrt (2 * Real.exp (E * Real.log 2))) ^ 2 ≤ (2 * Real.exp (E / 2)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow]
      have hdoub : Real.exp (E / 2) ^ 2 = Real.exp E := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have hle : Real.exp (E * Real.log 2) ≤ Real.exp E :=
        Real.exp_le_exp.mpr (by nlinarith only [log_two_le_one, hEnn])
      rw [hdoub]
      nlinarith only [hle, Real.exp_pos E]
    exact le_of_sq_le_sq hsq (by positivity)
  have hsqrtA : Real.sqrt (A k : ℝ) ≤ 2 * walshQueryCount k + 2 * Real.exp (E / 2) :=
    hsqrt_add.trans (add_le_add hsqrt2q hsqrt2E)
  have hdiv_eq : 4 * (A k : ℝ) / (walshQueryCount k : ℝ) ^ 3 / Real.sqrt (A k : ℝ) =
      4 * Real.sqrt (A k : ℝ) / (walshQueryCount k : ℝ) ^ 3 := by
    have hne : Real.sqrt (A k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
    rw [div_div]
    have hsqA : Real.sqrt (A k : ℝ) * Real.sqrt (A k : ℝ) = A k := Real.mul_self_sqrt hApos.le
    calc 4 * (A k : ℝ) / ((walshQueryCount k : ℝ) ^ 3 * Real.sqrt (A k : ℝ))
        = 4 * (Real.sqrt (A k : ℝ) * Real.sqrt (A k : ℝ)) /
            ((walshQueryCount k : ℝ) ^ 3 * Real.sqrt (A k : ℝ)) := by rw [hsqA]
      _ = 4 * Real.sqrt (A k : ℝ) / (walshQueryCount k : ℝ) ^ 3 := by
          field_simp
  rw [hdiv_eq]
  have hq3ge : (1:ℝ) ≤ (walshQueryCount k : ℝ) ^ 3 := one_le_pow₀ hq1
  have hbound : 4 * Real.sqrt (A k : ℝ) / (walshQueryCount k : ℝ) ^ 3 ≤
      4 * (2 * walshQueryCount k + 2 * Real.exp (E / 2)) / (walshQueryCount k : ℝ) ^ 3 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hsqrtA (by norm_num)
  have hfirst : 4 * (2 * walshQueryCount k) / (walshQueryCount k : ℝ) ^ 3 ≤ 8 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hq1, sq_nonneg ((walshQueryCount k : ℝ) ^ 2 - 1)]
  have hsecond : 4 * (2 * Real.exp (E / 2)) / (walshQueryCount k : ℝ) ^ 3 ≤
      8 * Real.exp (E / 2) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hq3ge, Real.exp_pos (E / 2)]
  have hsum : 4 * (2 * walshQueryCount k + 2 * Real.exp (E / 2)) / (walshQueryCount k : ℝ) ^ 3 ≤
      8 + 8 * Real.exp (E / 2) := by
    rw [show 4 * (2 * walshQueryCount k + 2 * Real.exp (E / 2)) / (walshQueryCount k : ℝ) ^ 3 =
        4 * (2 * walshQueryCount k) / (walshQueryCount k : ℝ) ^ 3 +
        4 * (2 * Real.exp (E / 2)) / (walshQueryCount k : ℝ) ^ 3 by ring]
    exact add_le_add hfirst hsecond
  have hexpbound : 8 + 8 * Real.exp (E / 2) ≤
      Real.exp (161 * Real.sqrt (tval k * Real.log (2 + tval k)) + 3) := by
    have hE2 : E / 2 ≤ 161 * Real.sqrt (tval k * Real.log (2 + tval k)) := by linarith [hE]
    have h1 : Real.exp (E / 2) ≤ Real.exp (161 * Real.sqrt (tval k * Real.log (2 + tval k))) :=
      Real.exp_le_exp.mpr hE2
    have hS : (1:ℝ) ≤ Real.sqrt (tval k * Real.log (2 + tval k)) := by
      have h2 : (1:ℝ) ^ 2 ≤ tval k * Real.log (2 + tval k) := by
        have ht1 := one_le_tval k
        have hl1 := one_le_log_two_add k
        nlinarith only [ht1, hl1]
      exact (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1) (by positivity)).mpr (by simpa using h2)
    have h8 : (8:ℝ) ≤ Real.exp 3 := by
      have h := Real.add_one_le_exp (3:ℝ)
      have h2 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      have h1e : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
      rw [h2]
      nlinarith only [h1e, Real.exp_pos 1]
    have h3le : (3:ℝ) ≤ 161 * Real.sqrt (tval k * Real.log (2 + tval k)) + 3 := by
      nlinarith only [Real.sqrt_nonneg (tval k * Real.log (2 + tval k))]
    have h8' : (8:ℝ) ≤ Real.exp (161 * Real.sqrt (tval k * Real.log (2 + tval k)) + 3) :=
      h8.trans (Real.exp_le_exp.mpr h3le)
    have hsecond2 : 8 * Real.exp (E / 2) ≤
        Real.exp (161 * Real.sqrt (tval k * Real.log (2 + tval k)) + 3) := by
      have h8e : (8:ℝ) * Real.exp (E / 2) ≤ Real.exp 3 * Real.exp (161 * Real.sqrt (tval k * Real.log (2 + tval k))) :=
        mul_le_mul h8 h1 (Real.exp_pos _).le (Real.exp_pos 3).le
      have heq : Real.exp 3 * Real.exp (161 * Real.sqrt (tval k * Real.log (2 + tval k))) =
          Real.exp (161 * Real.sqrt (tval k * Real.log (2 + tval k)) + 3) := by
        rw [← Real.exp_add]; ring_nf
      rw [heq] at h8e
      exact h8e
    have hbig : (16:ℝ) ≤ Real.exp (161 * Real.sqrt (tval k * Real.log (2 + tval k)) + 3) := by
      have hge : (164:ℝ) ≤ 161 * Real.sqrt (tval k * Real.log (2 + tval k)) + 3 := by
        nlinarith only [hS]
      have h164 : (16:ℝ) ≤ Real.exp 164 := by
        have h160 : (161:ℝ) ≤ Real.exp 160 := by linarith [Real.add_one_le_exp (160:ℝ)]
        have heq : Real.exp (164:ℝ) = Real.exp 160 * Real.exp 4 := by
          rw [← Real.exp_add]; norm_num
        have h4 : (1:ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4:ℝ)]
        rw [heq]
        nlinarith only [h160, h4, Real.exp_pos 160, Real.exp_pos 4]
      exact h164.trans (Real.exp_le_exp.mpr hge)
    have hhalf1 : (8:ℝ) ≤ Real.exp (161 * Real.sqrt (tval k * Real.log (2 + tval k)) + 3) / 2 := by
      linarith only [hbig]
    have hexp3 : (16:ℝ) ≤ Real.exp 3 := by
      have h2 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      have h1e : (251:ℝ) / 96 ≤ Real.exp 1 := by
        have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by norm_num)
        norm_num [Finset.sum_range_succ] at hb
        have h1 := (abs_le.mp hb).1
        have h2 := (abs_le.mp hb).2
        linarith only [h1, h2]
      rw [h2]
      have hc1 : (251:ℝ) / 96 * (251 / 96) ≤ Real.exp 1 * Real.exp 1 :=
        mul_le_mul h1e h1e (by norm_num) (Real.exp_pos 1).le
      have hc2 : (251:ℝ) / 96 * (251 / 96) * (251 / 96) ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 :=
        mul_le_mul hc1 h1e (by norm_num) (by positivity)
      nlinarith only [hc2]
    have hhalf2 : 8 * Real.exp (E / 2) ≤
        Real.exp (161 * Real.sqrt (tval k * Real.log (2 + tval k)) + 3) / 2 := by
      have heq : Real.exp (161 * Real.sqrt (tval k * Real.log (2 + tval k)) + 3) =
          Real.exp 3 * Real.exp (161 * Real.sqrt (tval k * Real.log (2 + tval k))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [heq]
      nlinarith only [h1, hexp3, Real.exp_pos (161 * Real.sqrt (tval k * Real.log (2 + tval k))), Real.exp_pos (E / 2)]
    linarith only [hhalf1, hhalf2]
  exact (hbound.trans hsum).trans hexpbound


/-- **Main rate theorem.** The physical charge divided by `√(A k)` is at most
`exp (200 * √(t * log (2+t)))`, where `t = log (walshQueryCount k)`.

Proof outline (all at the actual parameters, no hypotheses):
`physicalCharge k = ↑(4 * Wdeg * (2 * D * (2 * F + 1))) + 4 * A / q^3` where
`Wdeg = walshWindowDegree k`, `D = 1 + 2d·2^b`, `F = (1+b)^(2d)`.
The first term equals `8 * Wdeg * D * (2F + 1) ≤ 16 * Wdeg * (incidence factor)`
since `D * (2F+1) ≤ 2 * (1 + 2d·2^b) * (2F+1)`… in fact `D * (2F+1)` is
exactly the incidence factor, and the prefactor is `8 * Wdeg`.
Dividing by `√A ≥ √q`:
- `8 * Wdeg / √q ≤ 8 * (20 * √(t log (2+t)) + 20)` by `windowDegree_div_sqrt_le`;
- incidence factor `≤ exp (161 * √(t log (2+t)))` by `incidence_le_exp`;
- repair: `4 * A / q^3 / √A = 4 * √A / q^3 ≤ 4 * √A ≤ 4 * exp (161 * √(…) + 2)`
  since `q ≥ 1`, by `sqrt_arity_le_exp`.
Each of `√(t * log (2+t))` and `1` is `≤ exp (√(t * log (2+t)))` (as
`x + 1 ≤ exp x`), `20 ≤ exp 20 ≤ exp (20 * √(t log (2+t)))` (as
`√(t log (2+t)) ≥ 1`), etc. Absorbing everything into one exponential with
constant `200` and using `exp a + exp b ≤ exp (a + b) + exp (a + b)` crude
via `exp` monotonicity and `161 + 20 + 2 + 20 ≤ 200` gives the claim. -/
theorem physicalCharge_div_sqrt_le_exp (k : ℕ) :
    physicalCharge k / Real.sqrt (A k : ℝ) ≤
      Real.exp (200 * Real.sqrt (tval k * Real.log (2 + tval k))) := by
  set S : ℝ := Real.sqrt (tval k * Real.log (2 + tval k)) with hSdef
  set t : ℝ := tval k with htdef
  have hSnn : (0:ℝ) ≤ S := Real.sqrt_nonneg _
  have hS1 : (1:ℝ) ≤ S := by
    have h2 : (1:ℝ) ^ 2 ≤ t * Real.log (2 + t) := by
      have ht1 := one_le_tval k
      have hl1 := one_le_log_two_add k
      rw [htdef] at *
      nlinarith only [ht1, hl1]
    rw [hSdef]
    exact (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1) (by positivity)).mpr (by simpa using h2)
  have hqpos : (0:ℝ) < walshQueryCount k := by exact_mod_cast queryCount_pos k
  have hqleA : (walshQueryCount k : ℝ) ≤ A k := by exact_mod_cast queryCount_le_arity k
  have hsqrtMono : Real.sqrt (walshQueryCount k : ℝ) ≤ Real.sqrt (A k : ℝ) :=
    Real.sqrt_le_sqrt hqleA
  have hsqrtApos : (0:ℝ) < Real.sqrt (A k : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast arity_pos' k)
  -- unfold the charge, definitionally at the actual parameters
  have hcharge : physicalCharge k =
      ((4 * walshWindowDegree k *
        (2 * (walshRoutingGeometry (walshHalfLabels k) (walshAlphabetExponent k)).D *
          (2 * (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) + 1)) : ℕ) : ℝ) +
      4 * (A k : ℝ) / (walshQueryCount k : ℝ) ^ 3 := rfl
  rw [hcharge, add_div]
  have hS161 : Real.exp (161 * S) ≤ Real.exp (200 * S) :=
    Real.exp_le_exp.mpr (by nlinarith only [hSnn])
  have hS200nn : (0:ℝ) ≤ Real.exp (200 * S) := (Real.exp_pos _).le
  -- repair part
  have hrep : 4 * (A k : ℝ) / (walshQueryCount k : ℝ) ^ 3 / Real.sqrt (A k : ℝ) ≤
      Real.exp (200 * S) / 2 := by
    have hraw := repair_div_le_exp k
    have h : 4 * (A k : ℝ) / (walshQueryCount k : ℝ) ^ 3 / Real.sqrt (A k : ℝ) ≤
        Real.exp (161 * S + 3) := by rw [hSdef]; exact hraw
    have h2le : (2:ℝ) ≤ Real.exp (39 * S - 3) := by
      have hh := Real.add_one_le_exp (39 * S - 3)
      nlinarith only [hh, hS1]
    have heq : Real.exp (200 * S) = Real.exp (161 * S + 3) * Real.exp (39 * S - 3) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    nlinarith only [h, h2le, Real.exp_pos (161 * S + 3), Real.exp_pos (39 * S - 3)]
  -- main part: (8 * Wdeg * D * (2F+1)) / sqrt(A) with D*(2F+1) = incidence factor
  have hmain : ((4 * walshWindowDegree k *
        (2 * (walshRoutingGeometry (walshHalfLabels k) (walshAlphabetExponent k)).D *
          (2 * (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) + 1)) : ℕ) : ℝ) /
        Real.sqrt (A k : ℝ) ≤ Real.exp (200 * S) / 2 := by
    rw [routingD_eq]
    have hcast : ((4 * walshWindowDegree k *
          (2 * (1 + 2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k) *
            (2 * (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) + 1)) : ℕ) : ℝ) =
        8 * (walshWindowDegree k : ℝ) *
          ((1 + 2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k) *
            (2 * (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) + 1) : ℝ) := by
      push_cast
      ring
    rw [hcast]
    have hincraw := incidence_le_exp k
    have hwinraw := windowDegree_div_sqrt_le k
    have hinc : ((1 + 2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k) *
          (2 * (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) + 1) : ℝ) ≤
        Real.exp (161 * S) := by rw [hSdef]; exact hincraw
    have hwin : (walshWindowDegree k : ℝ) / Real.sqrt (walshQueryCount k : ℝ) ≤
        20 * S + 20 := by rw [hSdef]; exact hwinraw
    have hsqrtq : Real.sqrt (walshQueryCount k : ℝ) ≤ Real.sqrt (A k : ℝ) := hsqrtMono
    have hdivA : (8 * (walshWindowDegree k : ℝ) *
          ((1 + 2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k) *
            (2 * (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) + 1) : ℝ)) /
          Real.sqrt (A k : ℝ) =
        8 * (((walshWindowDegree k : ℝ) / Real.sqrt (A k : ℝ)) *
          ((1 + 2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k) *
            (2 * (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) + 1) : ℝ)) := by ring
    rw [hdivA]
    have hwinA : (walshWindowDegree k : ℝ) / Real.sqrt (A k : ℝ) ≤
        20 * S + 20 := by
      have h := hwin
      have hdivle : (walshWindowDegree k : ℝ) / Real.sqrt (A k : ℝ) ≤
          (walshWindowDegree k : ℝ) / Real.sqrt (walshQueryCount k : ℝ) := by
        refine div_le_div_of_nonneg_left ?_ (Real.sqrt_pos.mpr hqpos) hsqrtq
        unfold walshWindowDegree walshWindowRadius
        positivity
      exact hdivle.trans h
    have hincnn : (0:ℝ) ≤ ((1 + 2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k) *
          (2 * (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) + 1) : ℝ) := by positivity
    have hwinann : (0:ℝ) ≤ (walshWindowDegree k : ℝ) / Real.sqrt (A k : ℝ) := by positivity
    have hprod : ((walshWindowDegree k : ℝ) / Real.sqrt (A k : ℝ)) *
          ((1 + 2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k) *
            (2 * (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) + 1) : ℝ) ≤
        (20 * S + 20) * Real.exp (161 * S) := by
      exact mul_le_mul hwinA hinc hincnn (by nlinarith only [hSnn, hS1])
    have hexpS : (20 * S + 20) ≤ Real.exp (20 * S) := by
      have h1 : (20:ℝ) * S ≤ Real.exp (20 * S) := by
        have h := Real.add_one_le_exp (20 * S)
        nlinarith only [h]
      have h20 : (20:ℝ) ≤ Real.exp (20 * S) := by
        have hge : (3:ℝ) ≤ 20 * S := by nlinarith only [hS1]
        have h8e3 : (8:ℝ) ≤ Real.exp 3 := by
          have h2 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add, ← Real.exp_add]; norm_num
          have h1e : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
          rw [h2]; nlinarith only [h1e, Real.exp_pos 1]
        have heq : Real.exp (20 * S) = Real.exp 3 * Real.exp (20 * S - 3) := by
          rw [← Real.exp_add]; congr 1; ring
        have hge1 : (1:ℝ) ≤ Real.exp (20 * S - 3) := by
          have hh := Real.add_one_le_exp (20 * S - 3)
          nlinarith only [hh, hS1]
        have hge2 : (2:ℝ) ≤ Real.exp (20 * S - 3) := by
          have hh := Real.add_one_le_exp (20 * S - 3)
          nlinarith only [hh, hge, hS1]
        rw [heq]
        have hprod : (16:ℝ) ≤ Real.exp 3 * Real.exp (20 * S - 3) := by
          have hm := mul_le_mul h8e3 hge2 (by norm_num) (Real.exp_pos 3).le
          norm_num at hm ⊢
          exact hm
        have hge2' : (3:ℝ) ≤ Real.exp (20 * S - 3) := by
          have hh := Real.add_one_le_exp (20 * S - 3)
          nlinarith only [hh, hge, hS1]
        have hprod2 : (24:ℝ) ≤ Real.exp 3 * Real.exp (20 * S - 3) := by
          have hm := mul_le_mul h8e3 hge2' (by norm_num) (Real.exp_pos 3).le
          norm_num at hm ⊢
          exact hm
        linarith only [hprod2]
      have hsq20 : (20 * S) + 20 ≤ Real.exp (20 * S) := by
        have hhalf : (1:ℝ) + (20 * S) / 2 ≤ Real.exp ((20 * S) / 2) := by
          have hh := Real.add_one_le_exp ((20 * S) / 2)
          linarith only [hh]
        have hdoub : Real.exp ((20 * S) / 2) ^ 2 = Real.exp (20 * S) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have hsqle : ((1:ℝ) + (20 * S) / 2) ^ 2 ≤ Real.exp (20 * S) := by
          rw [← hdoub]
          exact pow_le_pow_left₀ (by positivity) hhalf 2
        nlinarith only [hsqle, hS1, sq_nonneg S, hSnn]
      exact hsq20
    have h8exp : (8:ℝ) * ((20 * S + 20) * Real.exp (161 * S)) ≤ Real.exp (200 * S) / 2 := by
      have hstep1 : (20 * S + 20) * Real.exp (161 * S) ≤ Real.exp (20 * S) * Real.exp (161 * S) :=
        mul_le_mul_of_nonneg_right hexpS (Real.exp_pos _).le
      have heq : Real.exp (20 * S) * Real.exp (161 * S) = Real.exp (181 * S) := by
        rw [← Real.exp_add]; ring_nf
      have h8le : (16:ℝ) ≤ Real.exp (19 * S) := by
        have h := Real.add_one_le_exp (19 * S)
        nlinarith only [h, hS1]
      have hstep2 : (8:ℝ) * Real.exp (181 * S) ≤ Real.exp (19 * S) * Real.exp (181 * S) :=
        mul_le_mul_of_nonneg_right (by linarith only [h8le]) (Real.exp_pos _).le
      have heq2 : Real.exp (19 * S) * Real.exp (181 * S) = Real.exp (200 * S) := by
        rw [← Real.exp_add]; ring_nf
      calc (8:ℝ) * ((20 * S + 20) * Real.exp (161 * S))
          ≤ 8 * (Real.exp (20 * S) * Real.exp (161 * S)) :=
            mul_le_mul_of_nonneg_left hstep1 (by norm_num)
        _ = 8 * Real.exp (181 * S) := by rw [heq]
        _ ≤ Real.exp (19 * S) * Real.exp (181 * S) / 2 := by
            have h16 : (16:ℝ) * Real.exp (181 * S) ≤ Real.exp (19 * S) * Real.exp (181 * S) :=
              mul_le_mul_of_nonneg_right h8le (Real.exp_pos _).le
            linarith only [h16]
        _ = Real.exp (200 * S) / 2 := by rw [heq2]
    calc 8 * (((walshWindowDegree k : ℝ) / Real.sqrt (A k : ℝ)) *
            ((1 + 2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k) *
              (2 * (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) + 1) : ℝ))
        ≤ 8 * ((20 * S + 20) * Real.exp (161 * S)) :=
          mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ ≤ Real.exp (200 * S) / 2 := h8exp
  exact (add_le_add hmain hrep).trans_eq (by ring)

#print axioms physicalCharge_div_sqrt_le_exp

end AdaptiveWalshPhysicalRate
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

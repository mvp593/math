/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColGain

set_option autoImplicit false
set_option Elab.async false
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 CapFields CapSourceData
open MarkedPilot (lnormOK)

/-! Change of variables in the inner-node estimate of `FreeColCert.inn_up`.
Retain the sign and the subinterval in the bound for the nonlinear part. -/
theorem scaled_log {n d : ℤ} {b : ℝ} (hd : (0:ℝ) < d) (hb : 0 < b) (v : ℝ) :
    |(n:ℝ)/d| * b * ((side n * (v/b)) * Real.log (side n * (v/b))) =
      (n:ℝ)/d * (v * (Real.log v - Real.log b)) := by
  by_cases hv : v = 0
  · simp [hv]
  rw [abs_div,abs_of_pos hd]
  unfold side
  split_ifs with h
  · rw [abs_of_nonneg (by exact_mod_cast h : (0:ℝ) ≤ n)]
    push_cast; rw [one_mul,Real.log_div hv hb.ne']; field_simp
  · rw [abs_of_neg (by exact_mod_cast not_le.mp h : (n:ℝ) < 0)]
    push_cast; rw [neg_one_mul,Real.log_neg_eq_log,Real.log_div hv hb.ne']; field_simp

set_option maxHeartbeats 1000000 in
theorem inner_up {L i : ℤ} {n d Tz : ℤ} {δ : ℕ} (h : innOK d Tz δ = true) {z : ℝ} (hz : |z| ≤ 1) (hzL : Box L i z) :
    (n : ℝ) / d * Fv (((Tz : ℝ) - δ * z) / Lam) ≤
      (evalZ (innQ n d Tz δ) z + inner n d Tz δ L i) / 2 ^ 64 := by
  simp only [innOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd, hB⟩, h45⟩, hln⟩ := h
  have hLam : (0:ℝ) < Lam := by norm_num
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  set B := innB Tz δ with hBd
  have hBr : (0:ℝ) < B := by exact_mod_cast hB
  have hBc : (B : ℝ) = |(Tz : ℝ)| + δ := by rw [hBd]; simp [innB]
  set v : ℝ := ((Tz : ℝ) - δ * z) / Lam with hv
  set b : ℝ := (B : ℝ) / Lam with hbd
  have hb : 0 < b := by positivity
  have hvb : |v| ≤ b := by
    rw [hv, hbd, abs_div, abs_of_pos hLam]
    gcongr
    rw [hBc]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, Nat.abs_cast]
    gcongr
    calc (δ : ℝ) * |z| ≤ δ * 1 := by gcongr
      _ = δ := mul_one _
  have hok : B.natAbs = 0 ∨ lnormOK B.natAbs (10 ^ 12) = true := by simpa [lnOK] using hln
  have hL := lg_enc B.natAbs h45 hok
  have hcast : ((B.natAbs : ℕ) : ℝ) = (B : ℝ) := by
    rw [Nat.cast_natAbs]; push_cast; exact abs_of_pos hBr
  have hbn : (B : ℝ) / 1000000000000 = b := by rw [hbd]; norm_num [Lam]
  rw [hcast, hbn] at hL
  set Lg := Real.log b with hLg
  set lg : ℝ := (lgv B.natAbs : ℝ) with hlg
  set W : ℝ := (n : ℝ) / d with hW
  set G := v * (Real.log v - Lg) with hG
  have hFv : Fv v = v * (lg / 2 ^ 64 - 1) + v * (Lg - lg / 2 ^ 64) + G := by
    unfold Fv; rw [hG]; ring
  have hLam2 : ((lamZ : ℤ) : ℝ) = Lam := by norm_num [lamZ, Lam]
  have hlam0 : 0 < lamZ := by norm_num [lamZ]
  have hdL : d * lamZ ≠ 0 := mul_ne_zero hd.ne' hlam0.ne'
  have c0 : ((n * Tz * (lgv B.natAbs - 2 ^ 64) : ℤ) : ℝ) / ((d * lamZ : ℤ) : ℝ) =
      W * (Tz : ℝ) / Lam * (lg - 2 ^ 64) := by
    push_cast; rw [hLam2, hW, hlg]; field_simp; norm_num
  have c1 : ((-n * δ * (lgv B.natAbs - 2 ^ 64) : ℤ) : ℝ) / ((d * lamZ : ℤ) : ℝ) =
      -(W * (δ : ℝ) / Lam * (lg - 2 ^ 64)) := by
    push_cast; rw [hLam2, hW, hlg]; field_simp; norm_num
  have r0 := rnd_abs (n * Tz * (lgv B.natAbs - 2 ^ 64)) (d * lamZ) hdL
  have r1 := rnd_abs (-n * δ * (lgv B.natAbs - 2 ^ 64)) (d * lamZ) hdL
  rw [c0] at r0
  rw [c1] at r1
  set q0 : ℝ := (((n * Tz * (lgv B.natAbs - 2 ^ 64)) / (d * lamZ) : ℤ) : ℝ) with hq0
  set q1 : ℝ := (((-n * δ * (lgv B.natAbs - 2 ^ 64)) / (d * lamZ) : ℤ) : ℝ) with hq1
  have hev : evalZ (innQ n d Tz δ) z = q0 + z * (q1 + z * 0) := rfl
  have b0 := (abs_le.1 r0).2
  have b1 : z * q1 ≥ z * (-(W * (δ : ℝ) / Lam * (lg - 2 ^ 64))) - 1 := by
    have h1 : |z * (q1 - -(W * (δ : ℝ) / Lam * (lg - 2 ^ 64)))| ≤ 1 := by
      rw [abs_mul]
      calc |z| * |q1 - -(W * (δ : ℝ) / Lam * (lg - 2 ^ 64))| ≤ 1 * 1 := by
            apply mul_le_mul hz (by rw [abs_sub_comm]; exact r1) (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have := (abs_le.1 h1).1
    have e : z * (q1 - -(W * (δ : ℝ) / Lam * (lg - 2 ^ 64))) =
        z * q1 - z * (-(W * (δ : ℝ) / Lam * (lg - 2 ^ 64))) := by ring
    rw [e] at this
    linarith
  set Wa : ℝ := |W| with hWa
  have hWa0 : 0 ≤ Wa := abs_nonneg _
  have hWaE : Wa = |(n : ℝ)| / d := by rw [hWa, hW, abs_div, abs_of_pos hdr]
  have hP1 : W * (v * (Lg - lg / 2 ^ 64)) * 2 ^ 64 ≤ Wa * b * lgErr := by
    have h1 : |W * (v * (Lg - lg / 2 ^ 64))| ≤ Wa * (b * ((lgErr : ℝ) / 2 ^ 64)) := by
      rw [abs_mul, abs_mul]
      apply mul_le_mul_of_nonneg_left _ hWa0
      exact mul_le_mul hvb hL (abs_nonneg _) hb.le
    have h2 := (abs_le.1 h1).2
    have h3 := mul_le_mul_of_nonneg_right h2 (by norm_num : (0:ℝ) ≤ 2 ^ 64)
    have h4 : Wa * (b * ((lgErr : ℝ) / 2 ^ 64)) * 2 ^ 64 = Wa * b * lgErr := by field_simp
    linarith
  let u := gain n Tz δ L i
  have hgain : W * G ≤ Wa * b * (u / (1000000:ℝ)) := by
    have hgb := gain_up n Tz δ hzL hB
    have he : ((Tz:ℝ)-δ*z)/(innB Tz δ) = v/b := by
      rw [hv,hbd,← hBd]; field_simp
    dsimp only at hgb
    rw [he] at hgb
    rw [hG,hLg,← scaled_log (n := n) hdr hb v]
    exact mul_le_mul_of_nonneg_left hgb (mul_nonneg hWa0 hb.le)
  have hb1p : 0 < d * lamZ * 1000000 := by positivity
  have f1 := floor_up (|n| * B * (u*2^64+1000000*lgErr)) (d * lamZ * 1000000) hb1p
  have gg : ((|n| * B * (u*2^64+1000000*lgErr) : ℤ) : ℝ) / ((d * lamZ * 1000000 : ℤ) : ℝ) =
      Wa * b * (u / (1000000:ℝ)) * 2^64 + Wa*b*lgErr := by
    rw [hWaE, hbd]; push_cast; rw [hLam2]; field_simp; ring
  rw [gg] at f1
  have hEv : (inner n d Tz δ L i : ℝ) =
      (((|n| * B * (u*2^64+1000000*lgErr)) / (d * lamZ * 1000000) : ℤ) : ℝ) + 3 := by
    unfold inner; push_cast; rfl
  have hmain : W * Fv v * 2 ^ 64 = W * (Tz : ℝ) / Lam * (lg - 2 ^ 64) +
      z * (-(W * (δ : ℝ) / Lam * (lg - 2 ^ 64))) + W * (v * (Lg - lg / 2 ^ 64)) * 2 ^ 64 + W * G * 2 ^ 64 := by
    rw [hFv]
    have e : v * (lg / 2 ^ 64 - 1) = ((Tz : ℝ) - δ * z) / Lam * (lg / 2 ^ 64 - 1) := by rw [hv]
    rw [mul_add, mul_add, e]
    field_simp
    ring
  rw [hev, hEv, le_div_iff₀ (by norm_num), hmain]
  have e5 : q0 + z * (q1 + z * 0) = q0 + z * q1 := by ring
  rw [e5]
  linarith only [b0, b1, f1, hP1, hgain]


#print axioms inner_up
end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

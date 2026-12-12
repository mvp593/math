/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColTaylor

set_option autoImplicit false
set_option Elab.async false
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 CapFields CapSourceData
open MarkedPilot (lnormOK)

/-! The node expansion from `FreeColCert.node_up`, using `tail16` for the remainder. -/
set_option maxHeartbeats 1600000 in
theorem tail_up {n d Tz : ℤ} {δ : ℕ} (h : nodeOK d Tz δ = true) {z : ℝ} (hz : |z| ≤ 1) :
    (n : ℝ) / d * Fv (((Tz : ℝ) - δ * z) / Lam) ≤
      (evalZ (nodeQ n d Tz δ) z + tailE n d Tz δ) / 2 ^ 64 := by
  simp only [nodeOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd, hδ⟩, hT0⟩, h45⟩, hln⟩ := h
  have hLam : (0:ℝ) < Lam := by norm_num
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have hTr : (Tz : ℝ) ≠ 0 := by exact_mod_cast hT0
  have hTabs : (0:ℝ) < |(Tz : ℝ)| := abs_pos.2 hTr
  have hδr : 2 * (δ : ℝ) ≤ |(Tz : ℝ)| := by exact_mod_cast hδ
  set T : ℝ := (Tz : ℝ) / Lam with hTd
  set a : ℝ := (δ : ℝ) / Tz with had
  set x : ℝ := a * z with hx
  have habsa : |a| ≤ 1 / 2 := by
    rw [had, abs_div, Nat.abs_cast, div_le_iff₀ hTabs]; linarith
  have hxa : |x| ≤ |a| := by
    rw [hx, abs_mul]
    calc |a| * |z| ≤ |a| * 1 := by gcongr
      _ = |a| := mul_one _
  have hT0' : T ≠ 0 := div_ne_zero hTr hLam.ne'
  have ev : T * (1 - x) = ((Tz : ℝ) - δ * z) / Lam := by
    rw [hTd, hx, had]; field_simp
  set v : ℝ := ((Tz : ℝ) - δ * z) / Lam with hv
  have hTn : |T| = (((Tz.natAbs : ℕ) : ℝ)) / 1000000000000 := by
    rw [hTd, abs_div, abs_of_pos hLam, Nat.cast_natAbs]; push_cast; norm_num [Lam]
  have hok : Tz.natAbs = 0 ∨ lnormOK Tz.natAbs (10 ^ 12) = true := by simpa [lnOK] using hln
  have hL := lg_enc Tz.natAbs h45 hok
  rw [← hTn] at hL
  set L := Real.log |T| with hLd
  set lg : ℝ := (lgv Tz.natAbs : ℝ) with hlgd
  set E0 := Real.log |v| - (L - Pl Jn x) with hE0
  have hph := ph_id x 5
  have hFv : Fv v = T * ((L - 1) - x * L + ph 5 x + x ^ 7 / 6 + (1 - x) * E0) := by
    unfold Fv
    have e1 : Real.log v = L - Pl Jn x + E0 := by
      rw [hE0, ← Real.log_abs v]; ring
    have e2 : v = T * (1 - x) := ev.symm
    rw [e1, e2]
    norm_num at hph
    have hJ6 : Pl Jn x = Pl 6 x := rfl
    rw [hJ6]
    linear_combination T * hph
  set Wn : ℝ := (n : ℝ) / d with hWn
  set Wt : ℝ := Wn * T with hWt
  have hLam2 : ((lamZ : ℤ) : ℝ) = Lam := by norm_num [lamZ, Lam]
  have hdL : d * lamZ ≠ 0 := mul_ne_zero hd.ne' (by norm_num [lamZ])
  have hdLr : (0:ℝ) < (d : ℝ) * Lam := by positivity
  have c0 : ((n * Tz * (lgv Tz.natAbs - 2 ^ 64) : ℤ) : ℝ) / ((d * lamZ : ℤ) : ℝ) = Wt * (lg - 2 ^ 64) := by
    push_cast; rw [hLam2, hWt, hWn, hTd, hlgd]; field_simp; norm_num
  have c1 : ((-n * δ * lgv Tz.natAbs : ℤ) : ℝ) / ((d * lamZ : ℤ) : ℝ) = -(Wt * a * lg) := by
    push_cast; rw [hLam2, hWt, hWn, hTd, hlgd, had]; field_simp
  have r0 := rnd_abs (n * Tz * (lgv Tz.natAbs - 2 ^ 64)) (d * lamZ) hdL
  have r1 := rnd_abs (-n * δ * lgv Tz.natAbs) (d * lamZ) hdL
  rw [c0] at r0
  rw [c1] at r1
  set q0 : ℝ := (((n * Tz * (lgv Tz.natAbs - 2 ^ 64)) / (d * lamZ) : ℤ) : ℝ) with hq0
  set q1 : ℝ := (((-n * δ * lgv Tz.natAbs) / (d * lamZ) : ℤ) : ℝ) with hq1
  have hfne : ∀ m, (nodeF n d Tz δ m).2 ≠ 0 := by
    intro m
    simp only [nodeF]
    have h3 : ((m : ℤ) + 2) ≠ 0 := by omega
    have h4 : ((m : ℤ) + 1) ≠ 0 := by omega
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hdL (pow_ne_zero _ hT0)) h3) h4
  have hrl := rl_abs (nodeF n d Tz δ) hz 5 0 hfne
  set Rr := evalZ (rl (nodeF n d Tz δ) 5 0) z with hRr
  set Sg := ∑ m ∈ Finset.range 5, (((nodeF n d Tz δ (0 + m)).1 : ℝ) / (nodeF n d Tz δ (0 + m)).2) * z ^ m with hSg
  have hzS : z * z * Sg = 2 ^ 64 * Wt * ph 5 x := by
    rw [hSg]
    unfold ph
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [nodeF, zero_add, hx, had, hWt, hWn, hTd]
    push_cast
    rw [hLam2, mul_pow, div_pow]
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    have : (m : ℝ) + 2 ≠ 0 := by positivity
    have : (Tz : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ hTr
    have : (Tz : ℝ) ^ (m + 2) ≠ 0 := pow_ne_zero _ hTr
    rw [pow_succ (Tz : ℝ) (m + 1)]
    field_simp
    ring
  have hzz : z * z ≤ 1 := by nlinarith [abs_le.1 hz, sq_abs z]
  have hzz0 : 0 ≤ z * z := mul_self_nonneg z
  have b2 : z * z * Sg - 5 ≤ z * z * Rr := by
    have h1 : |z * z * (Rr - Sg)| ≤ 5 := by
      rw [abs_mul, abs_of_nonneg hzz0]
      calc z * z * |Rr - Sg| ≤ 1 * 5 := by
            apply mul_le_mul hzz (by simpa using hrl) (abs_nonneg _) (by norm_num)
        _ = 5 := by norm_num
    have := (abs_le.1 h1).1
    have e : z * z * (Rr - Sg) = z * z * Rr - z * z * Sg := by ring
    rw [e] at this
    linarith
  have b1 : z * q1 ≥ -(Wt * x * lg) - 1 := by
    have h1 : |z * (q1 - -(Wt * a * lg))| ≤ 1 := by
      rw [abs_mul]
      calc |z| * |q1 - -(Wt * a * lg)| ≤ 1 * 1 := by
            apply mul_le_mul hz (by rw [abs_sub_comm]; exact r1) (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have := (abs_le.1 h1).1
    have e : z * (q1 - -(Wt * a * lg)) = z * q1 + Wt * x * lg := by rw [hx]; ring
    rw [e] at this
    linarith
  have b0 : q0 ≥ Wt * (lg - 2 ^ 64) - 1 := by
    have := (abs_le.1 r0).2
    linarith
  have hx1 : |1 - x| ≤ 3 / 2 := by
    have := abs_le.1 (hxa.trans habsa)
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  set A7 : ℝ := |a| ^ 7 with hA7
  have hA70 : 0 ≤ A7 := by positivity
  have hR1 : |(L - lg / 2 ^ 64) * (1 - x)| ≤ (lgErr : ℝ) / 2 ^ 64 * (3 / 2) := by
    rw [abs_mul]
    apply mul_le_mul hL hx1 (abs_nonneg _) (by positivity)
  have hR2 : |x ^ 7 / 6 + (1 - x) * E0| ≤ 1/16 * A7 := by
    rw [hE0, hLd, ← ev]
    exact tail16 hT0' hxa habsa
  have hsum : Wn * Fv v * 2 ^ 64 = Wt * (lg - 2 ^ 64) - Wt * x * lg + 2 ^ 64 * Wt * ph 5 x +
      Wt * 2 ^ 64 * ((L - lg / 2 ^ 64) * (1 - x) + (x ^ 7 / 6 + (1 - x) * E0)) := by
    rw [hFv, hWt]
    field_simp
    ring
  set Wa : ℝ := |Wt| with hWa
  have hWa0 : 0 ≤ Wa := abs_nonneg _
  have hup : Wt * 2 ^ 64 * ((L - lg / 2 ^ 64) * (1 - x) + (x ^ 7 / 6 + (1 - x) * E0)) ≤
      Wa * (3 / 2) * lgErr + Wa * (1/16) * 2 ^ 64 * A7 := by
    have h1 : |Wt * 2 ^ 64 * ((L - lg / 2 ^ 64) * (1 - x) + (x ^ 7 / 6 + (1 - x) * E0))| ≤
        Wa * 2 ^ 64 * ((lgErr : ℝ) / 2 ^ 64 * (3 / 2) + 1/16 * A7) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2 ^ 64)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (abs_add_le _ _).trans (add_le_add hR1 hR2)
    have h2 := (abs_le.1 h1).2
    have h3 : Wa * 2 ^ 64 * ((lgErr : ℝ) / 2 ^ 64 * (3 / 2) + 1/16 * A7) =
        Wa * (3 / 2) * lgErr + Wa * (1/16) * 2 ^ 64 * A7 := by field_simp
    linarith
  have hlam0 : 0 < lamZ := by norm_num [lamZ]
  have hb1p : 0 < 2 * d * lamZ := by positivity
  have hb2p : 0 < 16 * d * lamZ * |Tz| ^ Jn := by
    have : 0 < |Tz| := abs_pos.2 hT0
    positivity
  have f1 := floor_up (|n| * |Tz| * 3 * lgErr) (2 * d * lamZ) hb1p
  have f2 := floor_up (|n| * 2 ^ 64 * (δ : ℤ) ^ (Jn + 1)) (16 * d * lamZ * |Tz| ^ Jn) hb2p
  have hWaE : Wa = |(n : ℝ)| / d * (|(Tz : ℝ)| / Lam) := by
    rw [hWa, hWt, hWn, hTd, abs_mul, abs_div, abs_div, abs_of_pos hdr, abs_of_pos hLam]
  have g1 : ((|n| * |Tz| * 3 * lgErr : ℤ) : ℝ) / ((2 * d * lamZ : ℤ) : ℝ) = Wa * (3 / 2) * lgErr := by
    rw [hWaE]; push_cast; rw [hLam2]; field_simp
  have g2 : ((|n| * 2 ^ 64 * (δ : ℤ) ^ (Jn + 1) : ℤ) : ℝ) / ((16 * d * lamZ * |Tz| ^ Jn : ℤ) : ℝ) =
      Wa * (1/16) * 2 ^ 64 * A7 := by
    rw [hWaE, hA7, had, abs_div, Nat.abs_cast, div_pow]
    have hJ : Jn + 1 = 7 := rfl
    have hJ2 : Jn = 6 := rfl
    rw [hJ, hJ2]
    push_cast
    rw [hLam2]
    rw [pow_succ |(Tz : ℝ)| 6]
    field_simp
    norm_num
    ring
  rw [g1] at f1
  rw [g2] at f2
  have hev : evalZ (nodeQ n d Tz δ) z = q0 + z * (q1 + z * Rr) := rfl
  have hEv : (tailE n d Tz δ : ℝ) = (((|n| * |Tz| * 3 * lgErr) / (2 * d * lamZ) : ℤ) : ℝ) + 1 +
      (((|n| * 2 ^ 64 * (δ : ℤ) ^ (Jn + 1)) / (16 * d * lamZ * |Tz| ^ Jn) : ℤ) : ℝ) + 1 + 1 + 1 + 5 := by
    unfold tailE; push_cast; norm_num
  rw [hev, hEv, le_div_iff₀ (by norm_num), hsum]
  have e5 : q0 + z * (q1 + z * Rr) = q0 + z * q1 + z * z * Rr := by ring
  rw [e5]
  rw [hzS] at b2
  linarith


#print axioms tail_up
end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

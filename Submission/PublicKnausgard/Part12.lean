/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part11
import Lean
section Src_BHB_MainT1_PerKAux1

open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MT.PK

theorem abs_mul_le_mul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) (le_trans (abs_nonneg _) ha)

def T0 (θ : ℝ) : ℝ := max (Real.exp (1 / θ)) (2 * π)

structure Setup (θ T : ℝ) (k : ℕ) : Prop where
  hT0 : 0 < T
  hT1 : 1 ≤ T
  hk1 : 1 ≤ k
  hL1 : 1 ≤ Real.log T
  hly : Real.log (ymol θ T) = θ * Real.log T
  hly1 : 1 ≤ Real.log (ymol θ T)
  hlyL : Real.log (ymol θ T) ≤ Real.log T
  hy2 : 2 ≤ ymol θ T
  hky : (k : ℝ) ≤ ymol θ T
  hkT : (k : ℝ) ≤ T
  hv0 : 0 ≤ Real.log k
  hv1 : Real.log k ≤ Real.log (ymol θ T)
  hx0 : 0 ≤ xk θ T k
  hx1 : xk θ T k ≤ 1
  hL0 : 0 ≤ L0 T
  hL0L : L0 T ≤ Real.log T
  hX : 0 < Xk T k
  hkX : (k : ℝ) ≤ Xk T k
  hkLX : (k : ℝ) * Real.log T ≤ 7 * Xk T k
  hr0 : 0 ≤ ((k : ℝ) / ymol θ T) ^ (1 / 32 : ℝ)
  hr1 : ((k : ℝ) / ymol θ T) ^ (1 / 32 : ℝ) ≤ 1
  hN : 1 ≤ (k : ℝ) / φ k
  hn0 : 0 < (φ k : ℝ) / k
  hn1 : (φ k : ℝ) / k ≤ 1
  hnN : (φ k : ℝ) / k * ((k : ℝ) / φ k) = 1
  hF : 1 ≤ mobiusF (1 / 32) k
  hs : 1 ≤ s1 k

theorem setup {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {T : ℝ} (hT : T0 θ ≤ T) {k : ℕ}
    (hk : k ∈ Krange θ T) : Setup θ T k := by
  have hTe : Real.exp (1 / θ) ≤ T := le_trans (le_max_left _ _) hT
  have hTpi : 2 * π ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hθinv : 1 ≤ 1 / θ := by
    rw [le_div_iff₀ hθ]
    linarith
  have hL1' : 1 / θ ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hTe
  have hL1 : 1 ≤ Real.log T := le_trans hθinv hL1'
  have hLT : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos hT0
    linarith
  have hT1 : 1 ≤ T := le_trans hL1 hLT
  have hly : Real.log (ymol θ T) = θ * Real.log T := log_ymol hT0 θ
  have hly1 : 1 ≤ Real.log (ymol θ T) := by
    rw [hly]
    calc (1 : ℝ) = θ * (1 / θ) := by field_simp
      _ ≤ θ * Real.log T := mul_le_mul_of_nonneg_left hL1' hθ.le
  have hlyL : Real.log (ymol θ T) ≤ Real.log T := by
    rw [hly]
    nlinarith
  have hy0 : 0 < ymol θ T := ymol_pos hT0 θ
  have hy2 : 2 ≤ ymol θ T := by
    have := Real.log_le_sub_one_of_pos hy0
    linarith
  obtain ⟨hk1, hkf⟩ := mem_Krange.mp hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hky : (k : ℝ) ≤ ymol θ T := le_trans (Nat.cast_le.mpr hkf) (Nat.floor_le hy0.le)
  have hyT : ymol θ T ≤ T := (Real.log_le_log_iff hy0 hT0).mp hlyL
  have hkT : (k : ℝ) ≤ T := le_trans hky hyT
  have hv0 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have hv1 : Real.log k ≤ Real.log (ymol θ T) := Real.log_le_log hk0 hky
  have hx0 : 0 ≤ xk θ T k := by
    unfold xk
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hv1
  have hx1 : xk θ T k ≤ 1 := by
    unfold xk
    have : 0 ≤ Real.log k / Real.log (ymol θ T) := div_nonneg hv0 (by linarith)
    linarith
  have hpi : 0 < 2 * π := by positivity
  have hL0 : 0 ≤ L0 T := by
    unfold L0
    apply Real.log_nonneg
    rw [le_div_iff₀ hpi]
    linarith
  have hL0L : L0 T ≤ Real.log T := by
    rw [L0_eq hT0]
    have : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    linarith
  have hX : 0 < Xk T k := Xk_pos hT0 hk1
  have hkX : (k : ℝ) ≤ Xk T k := by
    unfold Xk
    rw [le_div_iff₀ hpi]
    exact mul_le_mul_of_nonneg_left hTpi hk0.le
  have hkLX : (k : ℝ) * Real.log T ≤ 7 * Xk T k := by
    unfold Xk
    have h2 : 2 * π ≤ 7 := by linarith [Real.pi_lt_d2]
    have h3 : (k : ℝ) * T ≤ 7 * ((k : ℝ) * T / (2 * π)) := by
      rw [← mul_div_assoc, le_div_iff₀ hpi]
      have := mul_pos hk0 hT0
      nlinarith
    have h4 : (k : ℝ) * Real.log T ≤ (k : ℝ) * T := mul_le_mul_of_nonneg_left hLT hk0.le
    linarith
  have hφ : (0 : ℝ) < φ k := by exact_mod_cast Nat.totient_pos.mpr hk1
  have hφk : (φ k : ℝ) ≤ k := by exact_mod_cast Nat.totient_le k
  exact
    { hT0 := hT0
      hT1 := hT1
      hk1 := hk1
      hL1 := hL1
      hly := hly
      hly1 := hly1
      hlyL := hlyL
      hy2 := hy2
      hky := hky
      hkT := hkT
      hv0 := hv0
      hv1 := hv1
      hx0 := hx0
      hx1 := hx1
      hL0 := hL0
      hL0L := hL0L
      hX := hX
      hkX := hkX
      hkLX := hkLX
      hr0 := Real.rpow_nonneg (div_nonneg hk0.le hy0.le) _
      hr1 := Real.rpow_le_one (div_nonneg hk0.le hy0.le) ((div_le_one hy0).mpr hky) (by norm_num)
      hN := one_le_div_totient hk1
      hn0 := div_pos hφ hk0
      hn1 := (div_le_one hk0).mpr hφk
      hnN := by field_simp
      hF := one_le_mobiusF (by norm_num) k
      hs := one_le_s1 hk1 }

structure Wt (θ L ly X kR n N F s1 r ρ : ℝ) : Prop where
  hθ : 0 < θ
  hθ1 : θ ≤ 1
  hL : 1 ≤ L
  hly : ly = θ * L
  hly1 : 1 ≤ ly
  hX : 0 ≤ X
  hk0 : 0 ≤ kR
  hkX : kR ≤ X
  hkLX : kR * L ≤ 7 * X
  hn0 : 0 ≤ n
  hn1 : n ≤ 1
  hnN : n * N = 1
  hN : 1 ≤ N
  hF : 1 ≤ F
  hs : 1 ≤ s1
  hr0 : 0 ≤ r
  hr1 : r ≤ 1
  hρ : ρ = N * F * (s1 + L * r)

theorem Setup.wt {θ T : ℝ} {k : ℕ} (st : Setup θ T k) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    Wt θ (Real.log T) (Real.log (ymol θ T)) (Xk T k) k ((φ k : ℝ) / k) ((k : ℝ) / φ k)
      (mobiusF (1 / 32) k) (s1 k) (((k : ℝ) / ymol θ T) ^ (1 / 32 : ℝ)) (rho θ T k) :=
  { hθ := hθ
    hθ1 := hθ1
    hL := st.hL1
    hly := st.hly
    hly1 := st.hly1
    hX := st.hX.le
    hk0 := Nat.cast_nonneg k
    hkX := st.hkX
    hkLX := st.hkLX
    hn0 := st.hn0.le
    hn1 := st.hn1
    hnN := st.hnN
    hN := st.hN
    hF := st.hF
    hs := st.hs
    hr0 := st.hr0
    hr1 := st.hr1
    hρ := rfl }

namespace Wt

variable {θ L ly X kR n N F s1 r ρ : ℝ}

theorem rho_ge_NFs (W : Wt θ L ly X kR n N F s1 r ρ) : N * F * s1 ≤ ρ := by
  rw [W.hρ]
  have h1 : 0 ≤ N * F := mul_nonneg (by linarith [W.hN]) (by linarith [W.hF])
  have h2 : 0 ≤ L * r := mul_nonneg (by linarith [W.hL]) W.hr0
  exact mul_le_mul_of_nonneg_left (by linarith) h1

theorem rho_ge_F (W : Wt θ L ly X kR n N F s1 r ρ) : F * (1 + L * r) ≤ ρ := by
  rw [W.hρ]
  have hF0 : 0 ≤ F := by linarith [W.hF]
  have h2 : 0 ≤ L * r := mul_nonneg (by linarith [W.hL]) W.hr0
  have h3 : F * (1 + L * r) ≤ F * (s1 + L * r) :=
    mul_le_mul_of_nonneg_left (by linarith [W.hs]) hF0
  have h4 : 0 ≤ F * (s1 + L * r) := mul_nonneg hF0 (by linarith [W.hs])
  have h5 : 1 * (F * (s1 + L * r)) ≤ N * (F * (s1 + L * r)) :=
    mul_le_mul_of_nonneg_right W.hN h4
  calc F * (1 + L * r) ≤ F * (s1 + L * r) := h3
    _ = 1 * (F * (s1 + L * r)) := by ring
    _ ≤ N * (F * (s1 + L * r)) := h5
    _ = N * F * (s1 + L * r) := by ring

theorem rho_ge_NF (W : Wt θ L ly X kR n N F s1 r ρ) : N * F ≤ ρ := by
  have h1 : 0 ≤ N * F := mul_nonneg (by linarith [W.hN]) (by linarith [W.hF])
  have := mul_le_mul_of_nonneg_left W.hs h1
  rw [mul_one] at this
  exact le_trans this W.rho_ge_NFs

theorem one_le_rho (W : Wt θ L ly X kR n N F s1 r ρ) : 1 ≤ ρ :=
  le_trans (one_le_mul_of_one_le_of_one_le W.hN W.hF) W.rho_ge_NF

end Wt

theorem term1_alg {θ L ly X kR n N F s1 r ρ : ℝ} (W : Wt θ L ly X kR n N F s1 r ρ)
    {κ Lam dP S2 LL0 C2 A A' : ℝ} (hC2 : 0 ≤ C2) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hLam : |Lam| ≤ 2 * L)
    (h2 : |S2 - n * κ * X * Lam ^ 2 / 2| ≤ C2 * X * L * s1)
    (h0 : |LL0 - N * dP / ly| ≤ A * F * (r / ly + 1 / ly ^ 2))
    (hb : |LL0| ≤ A' * N * F / ly) :
    |S2 * LL0 - κ * X * (Lam ^ 2 / 2 * dP / ly)|
      ≤ (C2 * A' / θ + 2 * |κ| * A / θ ^ 2) * X * ρ := by
  have hρ1 := W.rho_ge_NFs
  have hρ2 := W.rho_ge_F
  obtain ⟨hθ, hθ1, hL, hly, hly1, hX, hk0, hkX, hkLX, hn0, hn1, hnN, hN, hF, hs, hr0, hr1, hρ⟩ := W
  have hL0 : 0 < L := by linarith
  have hN0 : 0 < N := by linarith
  have hF0 : 0 < F := by linarith
  have hκ : 0 ≤ |κ| := abs_nonneg κ
  have e : S2 * LL0 - κ * X * (Lam ^ 2 / 2 * dP / ly)
      = (S2 - n * κ * X * Lam ^ 2 / 2) * LL0
        + n * κ * X * Lam ^ 2 / 2 * (LL0 - N * dP / ly) := by
    linear_combination (κ * X * Lam ^ 2 / 2 * dP / ly) * hnN
  rw [e]
  have p1 : |(S2 - n * κ * X * Lam ^ 2 / 2) * LL0| ≤ C2 * A' / θ * X * ρ := by
    calc |(S2 - n * κ * X * Lam ^ 2 / 2) * LL0|
        ≤ (C2 * X * L * s1) * (A' * N * F / ly) := abs_mul_le_mul h2 hb
      _ = C2 * A' / θ * X * (N * F * s1) := by
          rw [hly]
          field_simp
      _ ≤ C2 * A' / θ * X * ρ :=
          mul_le_mul_of_nonneg_left hρ1 (by positivity)
  have q1 : |n * κ * X * Lam ^ 2 / 2| ≤ |κ| * X * (2 * L ^ 2) := by
    have e1 : |n * κ * X * Lam ^ 2 / 2| = n * |κ| * X * |Lam| ^ 2 / 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hn0, abs_of_nonneg hX]
      norm_num
    rw [e1]
    have h4 : |Lam| ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hLam 2
    have h5 : n * (|κ| * X * |Lam| ^ 2) ≤ 1 * (|κ| * X * (2 * L) ^ 2) :=
      mul_le_mul hn1 (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity) zero_le_one
    nlinarith
  have hθ2 : 1 / θ ≤ 1 / θ ^ 2 := by
    rw [div_le_div_iff₀ hθ (by positivity)]
    nlinarith
  have p2 : |n * κ * X * Lam ^ 2 / 2 * (LL0 - N * dP / ly)| ≤ 2 * |κ| * A / θ ^ 2 * X * ρ := by
    calc |n * κ * X * Lam ^ 2 / 2 * (LL0 - N * dP / ly)|
        ≤ (|κ| * X * (2 * L ^ 2)) * (A * F * (r / ly + 1 / ly ^ 2)) := abs_mul_le_mul q1 h0
      _ = 2 * |κ| * A * X * F * ((L * r) * (1 / θ) + 1 / θ ^ 2) := by
          rw [hly]
          field_simp
      _ ≤ 2 * |κ| * A * X * F * ((L * r) * (1 / θ ^ 2) + 1 / θ ^ 2) := by
          have h6 : (L * r) * (1 / θ) ≤ (L * r) * (1 / θ ^ 2) :=
            mul_le_mul_of_nonneg_left hθ2 (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * |κ| * A / θ ^ 2 * X * (F * (1 + L * r)) := by ring
      _ ≤ 2 * |κ| * A / θ ^ 2 * X * ρ :=
          mul_le_mul_of_nonneg_left hρ2 (by positivity)
  calc |(S2 - n * κ * X * Lam ^ 2 / 2) * LL0 + n * κ * X * Lam ^ 2 / 2 * (LL0 - N * dP / ly)|
      ≤ |(S2 - n * κ * X * Lam ^ 2 / 2) * LL0|
        + |n * κ * X * Lam ^ 2 / 2 * (LL0 - N * dP / ly)| := abs_add_le _ _
    _ ≤ C2 * A' / θ * X * ρ + 2 * |κ| * A / θ ^ 2 * X * ρ := add_le_add p1 p2
    _ = (C2 * A' / θ + 2 * |κ| * A / θ ^ 2) * X * ρ := by ring

theorem term2_alg {θ L ly X kR n N F s1 r ρ : ℝ} (W : Wt θ L ly X kR n N F s1 r ρ)
    {κ Hm Lam v dP P S1 LL0 LL1 C1 A A' : ℝ} (hC1 : 0 ≤ C1) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hLam : |Lam| ≤ 2 * L) (hv0 : 0 ≤ v) (hv1 : v ≤ ly)
    (hdP : |dP| ≤ 3 / 2) (hP : |P| ≤ 1)
    (h1 : |S1 - n * X * (κ * Lam + Hm)| ≤ C1 * kR)
    (h0 : |LL0 - N * dP / ly| ≤ A * F * (r / ly + 1 / ly ^ 2))
    (h0' : |LL1 + N * P| ≤ A * F * (r + 1 / ly))
    (hb0 : |LL0| ≤ A' * N * F / ly) (hb1 : |LL1| ≤ A' * N * F) :
    |S1 * (v * LL0 + LL1) - κ * X * (Lam * (v * dP / ly - P))|
      ≤ (2 * C1 * A' + 5 / 2 * |Hm| + 4 * A * (|κ| / θ + |Hm|)) * X * ρ := by
  have hρ1 := W.rho_ge_NF
  have hρ2 := W.rho_ge_F
  have hρ3 := W.one_le_rho
  obtain ⟨hθ, hθ1, hL, hly, hly1, hX, hk0, hkX, hkLX, hn0, hn1, hnN, hN, hF, hs, hr0, hr1, hρ⟩ := W
  have hL0 : 0 < L := by linarith
  have hN0 : 0 < N := by linarith
  have hF0 : 0 < F := by linarith
  have hly0 : 0 < ly := by linarith
  have hκ : 0 ≤ |κ| := abs_nonneg κ
  have hHm : 0 ≤ |Hm| := abs_nonneg Hm
  have hvly : v / ly ≤ 1 := (div_le_one hly0).mpr hv1
  have hvly0 : 0 ≤ v / ly := div_nonneg hv0 hly0.le
  have hinv : 1 / ly ≤ 1 := by
    rw [div_le_one hly0]
    exact hly1
  have hinv0 : 0 ≤ 1 / ly := by positivity
  have e : S1 * (v * LL0 + LL1) - κ * X * (Lam * (v * dP / ly - P))
      = (S1 - n * X * (κ * Lam + Hm)) * (v * LL0 + LL1)
        + X * Hm * (v * dP / ly - P)
        + n * X * (κ * Lam + Hm) * (v * (LL0 - N * dP / ly) + (LL1 + N * P)) := by
    linear_combination (X * (κ * Lam + Hm) * (v * dP / ly - P)) * hnN
  rw [e]

  have hB : |v * LL0 + LL1| ≤ 2 * A' * N * F := by
    have h3 : |v * LL0| ≤ A' * N * F := by
      rw [abs_mul, abs_of_nonneg hv0]
      calc v * |LL0| ≤ v * (A' * N * F / ly) := mul_le_mul_of_nonneg_left hb0 hv0
        _ = (v / ly) * (A' * N * F) := by ring
        _ ≤ 1 * (A' * N * F) := mul_le_mul_of_nonneg_right hvly (by positivity)
        _ = A' * N * F := one_mul _
    have := abs_add_le (v * LL0) LL1
    linarith
  have p1 : |(S1 - n * X * (κ * Lam + Hm)) * (v * LL0 + LL1)| ≤ 2 * C1 * A' * X * ρ := by
    calc |(S1 - n * X * (κ * Lam + Hm)) * (v * LL0 + LL1)|
        ≤ (C1 * kR) * (2 * A' * N * F) := abs_mul_le_mul h1 hB
      _ ≤ (C1 * X) * (2 * A' * N * F) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkX hC1) (by positivity)
      _ = 2 * C1 * A' * X * (N * F) := by ring
      _ ≤ 2 * C1 * A' * X * ρ := mul_le_mul_of_nonneg_left hρ1 (by positivity)

  have hm : |v * dP / ly - P| ≤ 5 / 2 := by
    have h3 : |v * dP / ly| ≤ 3 / 2 := by
      have e3 : v * dP / ly = (v / ly) * dP := by ring
      rw [e3, abs_mul, abs_of_nonneg hvly0]
      calc v / ly * |dP| ≤ 1 * (3 / 2) := mul_le_mul hvly hdP (abs_nonneg _) zero_le_one
        _ = 3 / 2 := one_mul _
    have := abs_sub (v * dP / ly) P
    linarith
  have p2 : |X * Hm * (v * dP / ly - P)| ≤ 5 / 2 * |Hm| * X * ρ := by
    have h3 : |X * Hm| ≤ X * |Hm| := by
      rw [abs_mul, abs_of_nonneg hX]
    calc |X * Hm * (v * dP / ly - P)| ≤ (X * |Hm|) * (5 / 2) := abs_mul_le_mul h3 hm
      _ = 5 / 2 * |Hm| * X * 1 := by ring
      _ ≤ 5 / 2 * |Hm| * X * ρ := mul_le_mul_of_nonneg_left hρ3 (by positivity)

  have hεB : |v * (LL0 - N * dP / ly) + (LL1 + N * P)| ≤ 2 * A * F * (r + 1 / ly) := by
    have h3 : |v * (LL0 - N * dP / ly)| ≤ A * F * (r + 1 / ly) := by
      rw [abs_mul, abs_of_nonneg hv0]
      calc v * |LL0 - N * dP / ly| ≤ v * (A * F * (r / ly + 1 / ly ^ 2)) :=
            mul_le_mul_of_nonneg_left h0 hv0
        _ = (v / ly) * (A * F * (r + 1 / ly)) := by
            field_simp
        _ ≤ 1 * (A * F * (r + 1 / ly)) := mul_le_mul_of_nonneg_right hvly (by positivity)
        _ = A * F * (r + 1 / ly) := one_mul _
    have := abs_add_le (v * (LL0 - N * dP / ly)) (LL1 + N * P)
    linarith
  have hS : |n * X * (κ * Lam + Hm)| ≤ X * (2 * |κ| * L + |Hm|) := by
    have h3 : |κ * Lam + Hm| ≤ 2 * |κ| * L + |Hm| := by
      have h4 := abs_add_le (κ * Lam) Hm
      have h5 : |κ * Lam| ≤ |κ| * (2 * L) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hLam hκ
      linarith
    rw [abs_mul, abs_mul, abs_of_nonneg hn0, abs_of_nonneg hX]
    calc n * X * |κ * Lam + Hm| ≤ 1 * X * (2 * |κ| * L + |Hm|) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hn1 hX) h3 (abs_nonneg _) (by positivity)
      _ = X * (2 * |κ| * L + |Hm|) := by ring
  have hθinv : 1 ≤ 1 / θ := by
    rw [le_div_iff₀ hθ]
    linarith
  have hLly : L / ly = 1 / θ := by
    rw [hly]
    field_simp
  have hkey : (2 * |κ| * L + |Hm|) * (r + 1 / ly) ≤ 2 * (|κ| / θ + |Hm|) * (1 + L * r) := by
    have hLr : 0 ≤ L * r := mul_nonneg hL0.le hr0
    have t3 : |κ| * (L * r) ≤ |κ| / θ * (L * r) := by
      have : |κ| * 1 ≤ |κ| * (1 / θ) := mul_le_mul_of_nonneg_left hθinv hκ
      have h9 : |κ| / θ = |κ| * (1 / θ) := by ring
      rw [h9]
      exact mul_le_mul_of_nonneg_right (by linarith) hLr
    have t4 : |Hm| * r ≤ |Hm| * 1 := mul_le_mul_of_nonneg_left hr1 hHm
    have t5 : |Hm| * (1 / ly) ≤ |Hm| * 1 := mul_le_mul_of_nonneg_left hinv hHm
    have t6 : 0 ≤ |Hm| * (L * r) := mul_nonneg hHm hLr
    have e1 : (2 * |κ| * L + |Hm|) * (r + 1 / ly)
        = 2 * (|κ| * (L * r)) + 2 * |κ| * (L / ly) + |Hm| * r + |Hm| * (1 / ly) := by ring
    have e2 : 2 * (|κ| / θ + |Hm|) * (1 + L * r)
        = 2 * (|κ| / θ * (L * r)) + 2 * |κ| * (1 / θ) + 2 * |Hm| + 2 * (|Hm| * (L * r)) := by ring
    rw [e1, e2, hLly]
    linarith
  have p3 : |n * X * (κ * Lam + Hm) * (v * (LL0 - N * dP / ly) + (LL1 + N * P))|
      ≤ 4 * A * (|κ| / θ + |Hm|) * X * ρ := by
    calc |n * X * (κ * Lam + Hm) * (v * (LL0 - N * dP / ly) + (LL1 + N * P))|
        ≤ (X * (2 * |κ| * L + |Hm|)) * (2 * A * F * (r + 1 / ly)) := abs_mul_le_mul hS hεB
      _ = 2 * A * X * F * ((2 * |κ| * L + |Hm|) * (r + 1 / ly)) := by ring
      _ ≤ 2 * A * X * F * (2 * (|κ| / θ + |Hm|) * (1 + L * r)) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = 4 * A * (|κ| / θ + |Hm|) * X * (F * (1 + L * r)) := by ring
      _ ≤ 4 * A * (|κ| / θ + |Hm|) * X * ρ := mul_le_mul_of_nonneg_left hρ2 (by positivity)
  calc |(S1 - n * X * (κ * Lam + Hm)) * (v * LL0 + LL1) + X * Hm * (v * dP / ly - P)
        + n * X * (κ * Lam + Hm) * (v * (LL0 - N * dP / ly) + (LL1 + N * P))|
      ≤ |(S1 - n * X * (κ * Lam + Hm)) * (v * LL0 + LL1)| + |X * Hm * (v * dP / ly - P)|
        + |n * X * (κ * Lam + Hm) * (v * (LL0 - N * dP / ly) + (LL1 + N * P))| :=
        abs_add_three _ _ _
    _ ≤ 2 * C1 * A' * X * ρ + 5 / 2 * |Hm| * X * ρ + 4 * A * (|κ| / θ + |Hm|) * X * ρ :=
        add_le_add (add_le_add p1 p2) p3
    _ = (2 * C1 * A' + 5 / 2 * |Hm| + 4 * A * (|κ| / θ + |Hm|)) * X * ρ := by ring

theorem term3_alg {θ L ly X kR n N F s1 r ρ : ℝ} (W : Wt θ L ly X kR n N F s1 r ρ)
    {κ v P S0 LL1 LL2 C0 A A' : ℝ} (hC0 : 0 ≤ C0) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hv0 : 0 ≤ v) (hv1 : v ≤ ly)
    (h0 : |S0 - n * κ * X| ≤ C0 * kR)
    (h1 : |LL1 + N * P| ≤ A * F * (r + 1 / ly))
    (h2 : |LL2| ≤ A * F)
    (hb1 : |LL1| ≤ A' * N * F) :
    |S0 * (v * LL1 + LL2) + κ * X * (v * P)|
      ≤ (7 * C0 * (A' + A) + 2 * |κ| * A) * X * ρ := by
  have hρ1 := W.rho_ge_NF
  have hρ2 := W.rho_ge_F
  obtain ⟨hθ, hθ1, hL, hly, hly1, hX, hk0, hkX, hkLX, hn0, hn1, hnN, hN, hF, hs, hr0, hr1, hρ⟩ := W
  have hL0 : 0 < L := by linarith
  have hN0 : 0 < N := by linarith
  have hF0 : 0 < F := by linarith
  have hly0 : 0 < ly := by linarith
  have hκ : 0 ≤ |κ| := abs_nonneg κ
  have hlyL : ly ≤ L := by
    rw [hly]
    nlinarith
  have hvly : v / ly ≤ 1 := (div_le_one hly0).mpr hv1
  have e : S0 * (v * LL1 + LL2) + κ * X * (v * P)
      = (S0 - n * κ * X) * (v * LL1 + LL2)
        + n * κ * X * (v * (LL1 + N * P) + LL2) := by
    linear_combination (-(κ * X * (v * P))) * hnN
  rw [e]

  have hD : |v * LL1 + LL2| ≤ (A' + A) * (N * F) * ly := by
    have h3 : |v * LL1| ≤ ly * (A' * N * F) := by
      rw [abs_mul, abs_of_nonneg hv0]
      exact mul_le_mul hv1 hb1 (abs_nonneg _) hly0.le
    have h4 : A * F ≤ ly * (A * (N * F)) := by
      have h5 : A * F * 1 ≤ A * F * N := mul_le_mul_of_nonneg_left hN (by positivity)
      have h6 : 1 * (A * (N * F)) ≤ ly * (A * (N * F)) :=
        mul_le_mul_of_nonneg_right hly1 (by positivity)
      linarith
    have := abs_add_le (v * LL1) LL2
    calc |v * LL1 + LL2| ≤ ly * (A' * N * F) + ly * (A * (N * F)) := by linarith
      _ = (A' + A) * (N * F) * ly := by ring
  have p1 : |(S0 - n * κ * X) * (v * LL1 + LL2)| ≤ 7 * C0 * (A' + A) * X * ρ := by
    have h3 : kR * ly ≤ 7 * X := le_trans (mul_le_mul_of_nonneg_left hlyL hk0) hkLX
    calc |(S0 - n * κ * X) * (v * LL1 + LL2)|
        ≤ (C0 * kR) * ((A' + A) * (N * F) * ly) := abs_mul_le_mul h0 hD
      _ = C0 * (A' + A) * (N * F) * (kR * ly) := by ring
      _ ≤ C0 * (A' + A) * (N * F) * (7 * X) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 7 * C0 * (A' + A) * X * (N * F) := by ring
      _ ≤ 7 * C0 * (A' + A) * X * ρ := mul_le_mul_of_nonneg_left hρ1 (by positivity)
  have hεD : |v * (LL1 + N * P) + LL2| ≤ 2 * A * (F * (1 + L * r)) := by
    have h3 : |v * (LL1 + N * P)| ≤ A * F * (L * r + 1) := by
      rw [abs_mul, abs_of_nonneg hv0]
      have h4 : v * (r + 1 / ly) ≤ L * r + 1 := by
        have h5 : v * r ≤ L * r := mul_le_mul_of_nonneg_right (le_trans hv1 hlyL) hr0
        have h6 : v * (1 / ly) = v / ly := by ring
        have h7 : v * (r + 1 / ly) = v * r + v * (1 / ly) := by ring
        rw [h7, h6]
        linarith
      calc v * |LL1 + N * P| ≤ v * (A * F * (r + 1 / ly)) :=
            mul_le_mul_of_nonneg_left h1 hv0
        _ = A * F * (v * (r + 1 / ly)) := by ring
        _ ≤ A * F * (L * r + 1) := mul_le_mul_of_nonneg_left h4 (by positivity)
    have h8 : A * F ≤ A * F * (L * r + 1) := by
      have h9 : 0 ≤ L * r := mul_nonneg hL0.le hr0
      have h10 : A * F * 1 ≤ A * F * (L * r + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have := abs_add_le (v * (LL1 + N * P)) LL2
    calc |v * (LL1 + N * P) + LL2| ≤ A * F * (L * r + 1) + A * F * (L * r + 1) := by linarith
      _ = 2 * A * (F * (1 + L * r)) := by ring
  have p2 : |n * κ * X * (v * (LL1 + N * P) + LL2)| ≤ 2 * |κ| * A * X * ρ := by
    have h3 : |n * κ * X| ≤ |κ| * X := by
      rw [abs_mul, abs_mul, abs_of_nonneg hn0, abs_of_nonneg hX]
      have h4 : n * (|κ| * X) ≤ 1 * (|κ| * X) := mul_le_mul_of_nonneg_right hn1 (by positivity)
      linarith
    calc |n * κ * X * (v * (LL1 + N * P) + LL2)|
        ≤ (|κ| * X) * (2 * A * (F * (1 + L * r))) := abs_mul_le_mul h3 hεD
      _ = 2 * |κ| * A * X * (F * (1 + L * r)) := by ring
      _ ≤ 2 * |κ| * A * X * ρ := mul_le_mul_of_nonneg_left hρ2 (by positivity)
  calc |(S0 - n * κ * X) * (v * LL1 + LL2) + n * κ * X * (v * (LL1 + N * P) + LL2)|
      ≤ |(S0 - n * κ * X) * (v * LL1 + LL2)| + |n * κ * X * (v * (LL1 + N * P) + LL2)| :=
        abs_add_le _ _
    _ ≤ 7 * C0 * (A' + A) * X * ρ + 2 * |κ| * A * X * ρ := add_le_add p1 p2
    _ = (7 * C0 * (A' + A) + 2 * |κ| * A) * X * ρ := by ring

theorem term4a_alg {θ L ly X kR n N F s1 r ρ : ℝ} (W : Wt θ L ly X kR n N F s1 r ρ)
    {κ pR q lg2 vpv dPp S LL0p rp Cs A A' : ℝ} (hCs : 0 ≤ Cs) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hp : 0 < pR) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hlg : 0 ≤ lg2) (hrp : 0 ≤ rp)
    (hvp : vpv = lg2 * q ^ 2 / pR)
    (hS : |S - n * κ * X * q| ≤ Cs * kR)
    (h0 : |LL0p - N * q * dPp / ly| ≤ A * (3 * F) * (rp / ly + 1 / ly ^ 2))
    (hb : |LL0p| ≤ A' * (N * q) * (3 * F) / ly) :
    |lg2 * S * (-(1 / pR) * LL0p) + κ * X / ly * (vpv * dPp)|
      ≤ lg2 / pR * (6 * Cs * A' * N * F * kR / ly)
        + (lg2 / pR * rp) * (6 * |κ| * A * X * F / ly)
        + lg2 / pR * (6 * |κ| * A * X * F / ly ^ 2) := by
  obtain ⟨hθ, hθ1, hL, hly, hly1, hX, hk0, hkX, hkLX, hn0, hn1, hnN, hN, hF, hs, hr0, hr1, hρ⟩ := W
  have hN0 : 0 < N := by linarith
  have hF0 : 0 < F := by linarith
  have hly0 : 0 < ly := by linarith
  have hq0 : 0 < q := by linarith
  have hκ : 0 ≤ |κ| := abs_nonneg κ
  have hlp : 0 ≤ lg2 / pR := div_nonneg hlg hp.le
  have e : lg2 * S * (-(1 / pR) * LL0p) + κ * X / ly * (vpv * dPp)
      = -(lg2 / pR) * ((S - n * κ * X * q) * LL0p
          + n * κ * X * q * (LL0p - N * q * dPp / ly)) := by
    rw [hvp]
    linear_combination (-(lg2 / pR * κ * X * q ^ 2 * dPp / ly)) * hnN
  rw [e, abs_mul, abs_neg, abs_of_nonneg hlp]
  have hb' : |LL0p| ≤ 6 * A' * N * F / ly := by
    refine le_trans hb ?_
    have h3 : A' * (N * q) * (3 * F) / ly = q * (3 * A' * N * F / ly) := by ring
    have h4 : 6 * A' * N * F / ly = 2 * (3 * A' * N * F / ly) := by ring
    rw [h3, h4]
    exact mul_le_mul_of_nonneg_right hq2 (by positivity)
  have p1 : |(S - n * κ * X * q) * LL0p| ≤ 6 * Cs * A' * N * F * kR / ly := by
    calc |(S - n * κ * X * q) * LL0p| ≤ (Cs * kR) * (6 * A' * N * F / ly) :=
          abs_mul_le_mul hS hb'
      _ = 6 * Cs * A' * N * F * kR / ly := by ring
  have h5 : |n * κ * X * q| ≤ 2 * |κ| * X := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hn0, abs_of_nonneg hX, abs_of_nonneg hq0.le]
    calc n * |κ| * X * q = n * (|κ| * X * q) := by ring
      _ ≤ 1 * (|κ| * X * 2) :=
          mul_le_mul hn1 (mul_le_mul_of_nonneg_left hq2 (by positivity)) (by positivity)
            zero_le_one
      _ = 2 * |κ| * X := by ring
  have p2 : |n * κ * X * q * (LL0p - N * q * dPp / ly)|
      ≤ rp * (6 * |κ| * A * X * F / ly) + 6 * |κ| * A * X * F / ly ^ 2 := by
    calc |n * κ * X * q * (LL0p - N * q * dPp / ly)|
        ≤ (2 * |κ| * X) * (A * (3 * F) * (rp / ly + 1 / ly ^ 2)) := abs_mul_le_mul h5 h0
      _ = rp * (6 * |κ| * A * X * F / ly) + 6 * |κ| * A * X * F / ly ^ 2 := by ring
  have h6 := abs_add_le ((S - n * κ * X * q) * LL0p)
    (n * κ * X * q * (LL0p - N * q * dPp / ly))
  calc lg2 / pR * |(S - n * κ * X * q) * LL0p + n * κ * X * q * (LL0p - N * q * dPp / ly)|
      ≤ lg2 / pR * (6 * Cs * A' * N * F * kR / ly
          + (rp * (6 * |κ| * A * X * F / ly) + 6 * |κ| * A * X * F / ly ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hlp
    _ = lg2 / pR * (6 * Cs * A' * N * F * kR / ly)
        + (lg2 / pR * rp) * (6 * |κ| * A * X * F / ly)
        + lg2 / pR * (6 * |κ| * A * X * F / ly ^ 2) := by ring

theorem term4a_sum_alg {θ L ly X kR n N F s1 r ρ : ℝ} (W : Wt θ L ly X kR n N F s1 r ρ)
    {κ Cs A A' As Sa Sb lz : ℝ} (hCs : 0 ≤ Cs) (hA : 0 ≤ A) (hA' : 0 ≤ A') (hAs : 0 ≤ As)
    (hlz0 : 0 ≤ lz) (hlz : lz ≤ ly)
    (hSa : Sa ≤ As * (1 + lz) ^ 2) (hSb : Sb ≤ As * (1 + lz)) :
    Sa * (6 * Cs * A' * N * F * kR / ly) + Sb * (6 * |κ| * A * X * F / ly)
        + Sa * (6 * |κ| * A * X * F / ly ^ 2)
      ≤ (168 * Cs * A' * As + 36 * |κ| * A * As) * X * ρ := by
  have hρ1 := W.rho_ge_NF
  have hρ3 := W.one_le_rho
  obtain ⟨hθ, hθ1, hL, hly, hly1, hX, hk0, hkX, hkLX, hn0, hn1, hnN, hN, hF, hs, hr0, hr1, hρ⟩ := W
  have hL0 : 0 < L := by linarith
  have hN0 : 0 < N := by linarith
  have hF0 : 0 < F := by linarith
  have hly0 : 0 < ly := by linarith
  have hκ : 0 ≤ |κ| := abs_nonneg κ
  have hlyL : ly ≤ L := by
    rw [hly]
    nlinarith
  have hFρ : F ≤ ρ := by
    have : 1 * F ≤ N * F := mul_le_mul_of_nonneg_right hN hF0.le
    linarith
  have h1 : 1 + lz ≤ 2 * ly := by linarith
  have hSa' : Sa ≤ As * (4 * ly ^ 2) := by
    refine le_trans hSa (mul_le_mul_of_nonneg_left ?_ hAs)
    have : (1 + lz) ^ 2 ≤ (2 * ly) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    linarith [this, (by ring : (2 * ly) ^ 2 = 4 * ly ^ 2)]
  have hSb' : Sb ≤ As * (2 * ly) := le_trans hSb (mul_le_mul_of_nonneg_left h1 hAs)
  have hkly : kR * ly ≤ 7 * X := le_trans (mul_le_mul_of_nonneg_left hlyL hk0) hkLX
  have t1 : Sa * (6 * Cs * A' * N * F * kR / ly) ≤ 168 * Cs * A' * As * X * ρ := by
    calc Sa * (6 * Cs * A' * N * F * kR / ly)
        ≤ As * (4 * ly ^ 2) * (6 * Cs * A' * N * F * kR / ly) :=
          mul_le_mul_of_nonneg_right hSa' (by positivity)
      _ = 24 * Cs * A' * As * (N * F) * (kR * ly) := by
          field_simp
          ring
      _ ≤ 24 * Cs * A' * As * (N * F) * (7 * X) :=
          mul_le_mul_of_nonneg_left hkly (by positivity)
      _ = 168 * Cs * A' * As * X * (N * F) := by ring
      _ ≤ 168 * Cs * A' * As * X * ρ := mul_le_mul_of_nonneg_left hρ1 (by positivity)
  have t2 : Sb * (6 * |κ| * A * X * F / ly) ≤ 12 * |κ| * A * As * X * ρ := by
    calc Sb * (6 * |κ| * A * X * F / ly)
        ≤ As * (2 * ly) * (6 * |κ| * A * X * F / ly) :=
          mul_le_mul_of_nonneg_right hSb' (by positivity)
      _ = 12 * |κ| * A * As * X * F := by
          field_simp
          ring
      _ ≤ 12 * |κ| * A * As * X * ρ := mul_le_mul_of_nonneg_left hFρ (by positivity)
  have t3 : Sa * (6 * |κ| * A * X * F / ly ^ 2) ≤ 24 * |κ| * A * As * X * ρ := by
    calc Sa * (6 * |κ| * A * X * F / ly ^ 2)
        ≤ As * (4 * ly ^ 2) * (6 * |κ| * A * X * F / ly ^ 2) :=
          mul_le_mul_of_nonneg_right hSa' (by positivity)
      _ = 24 * |κ| * A * As * X * F := by
          field_simp
          ring
      _ ≤ 24 * |κ| * A * As * X * ρ := mul_le_mul_of_nonneg_left hFρ (by positivity)
  calc Sa * (6 * Cs * A' * N * F * kR / ly) + Sb * (6 * |κ| * A * X * F / ly)
        + Sa * (6 * |κ| * A * X * F / ly ^ 2)
      ≤ 168 * Cs * A' * As * X * ρ + 12 * |κ| * A * As * X * ρ + 24 * |κ| * A * As * X * ρ :=
        add_le_add (add_le_add t1 t2) t3
    _ = (168 * Cs * A' * As + 36 * |κ| * A * As) * X * ρ := by ring

end BHB.MT.PK
end
end Src_BHB_MainT1_PerKAux1

section Src_BHB_MainT1_PerK

open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MT

theorem LL_Ppoly {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ y : ℝ, 2 ≤ y → ∀ kk : ℝ,
    1 ≤ kk → kk ≤ y → ∀ d : ℕ, 1 ≤ d →
      |LLsum Ppoly y kk d 0
          - (d : ℝ) / φ d * dPpoly (1 - Real.log kk / Real.log y) / Real.log y|
        ≤ A * mobiusF (1 / 32) d * ((kk / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2) ∧
      |LLsum Ppoly y kk d 1 + (d : ℝ) / φ d * Ppoly (1 - Real.log kk / Real.log y)|
        ≤ A * mobiusF (1 / 32) d * ((kk / y) ^ (1 / 32 : ℝ) + 1 / Real.log y) ∧
      |LLsum Ppoly y kk d 2| ≤ A * mobiusF (1 / 32) d := by
  obtain ⟨A, hA⟩ := LLsum_asymp hM
  have hB : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |Ppoly x| + |deriv Ppoly x| + |deriv (deriv Ppoly) x| ≤ 7 / 2 := by
    intro x hx
    rw [deriv_Ppoly, deriv_dPpoly]
    obtain ⟨h1, h2⟩ := Ppoly_mem hx.1 hx.2
    obtain ⟨h3, h4⟩ := dPpoly_mem hx.1 hx.2
    rw [abs_of_nonneg h1, abs_of_nonneg h3]
    norm_num
    linarith
  refine ⟨|A| * (7 / 2), by positivity, fun y hy kk hk1 hky d hd => ?_⟩
  obtain ⟨a0, a1, a2⟩ := hA Ppoly (7 / 2) contDiff_Ppoly Ppoly_zero hB y hy kk hk1 hky d hd
  have hy0 : 0 < y := by linarith
  have hk0 : 0 < kk := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hx : Real.log (y / kk) / Real.log y = 1 - Real.log kk / Real.log y := by
    rw [Real.log_div hy0.ne' hk0.ne']
    field_simp
  rw [hx, deriv_Ppoly] at a0
  rw [hx] at a1
  have hF : 0 ≤ mobiusF (1 / 32) d := (mobiusF_pos (by norm_num) d).le
  have hr : 0 ≤ (kk / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hmono : ∀ t : ℝ, 0 ≤ t → A * (7 / 2) * mobiusF (1 / 32) d * t
      ≤ |A| * (7 / 2) * mobiusF (1 / 32) d * t := by
    intro t ht
    have : A ≤ |A| := le_abs_self A
    have h2 : 0 ≤ 7 / 2 * mobiusF (1 / 32) d * t := by positivity
    nlinarith
  refine ⟨le_trans a0 (hmono _ (by positivity)), le_trans a1 (hmono _ (by positivity)), ?_⟩
  have := hmono 1 zero_le_one
  simp only [mul_one] at this
  exact le_trans a2 this

theorem LL_Ppoly_bound {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ y : ℝ, 2 ≤ y → ∀ kk : ℝ,
    1 ≤ kk → kk ≤ y → ∀ d : ℕ, 1 ≤ d →
      |LLsum Ppoly y kk d 0| ≤ A * ((d : ℝ) / φ d) * mobiusF (1 / 32) d / Real.log y ∧
      |LLsum Ppoly y kk d 1| ≤ A * ((d : ℝ) / φ d) * mobiusF (1 / 32) d ∧
      |LLsum Ppoly y kk d 2| ≤ A * mobiusF (1 / 32) d := by
  obtain ⟨A, hA0, hA⟩ := LL_Ppoly hM
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / Real.log 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  refine ⟨3 / 2 + A * (1 + c), by positivity, fun y hy kk hk1 hky d hd => ?_⟩
  obtain ⟨a0, a1, a2⟩ := hA y hy kk hk1 hky d hd
  have hy0 : 0 < y := by linarith
  have hk0 : 0 < kk := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hlyc : 1 / Real.log y ≤ c := by
    rw [hc]
    exact one_div_le_one_div_of_le hlog2 (Real.log_le_log (by norm_num) hy)
  have hN1 : 1 ≤ (d : ℝ) / φ d := one_le_div_totient hd
  have hF1 : 1 ≤ mobiusF (1 / 32) d := one_le_mobiusF (by norm_num) d
  have hlk0 : 0 ≤ Real.log kk := Real.log_nonneg hk1
  have hlk1 : Real.log kk ≤ Real.log y := Real.log_le_log hk0 hky
  have hx0 : 0 ≤ 1 - Real.log kk / Real.log y := by
    rw [sub_nonneg, div_le_one hly]
    exact hlk1
  have hx1 : 1 - Real.log kk / Real.log y ≤ 1 := by
    have : 0 ≤ Real.log kk / Real.log y := div_nonneg hlk0 hly.le
    linarith
  obtain ⟨hd0, hd1⟩ := dPpoly_mem hx0 hx1
  obtain ⟨hP0, hP1⟩ := Ppoly_mem hx0 hx1
  have hr0 : 0 ≤ (kk / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hr1 : (kk / y) ^ (1 / 32 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one hy0).mpr hky) (by norm_num)
  generalize (d : ℝ) / φ d = N at *
  generalize mobiusF (1 / 32) d = F at *
  generalize 1 - Real.log kk / Real.log y = x at *
  generalize (kk / y) ^ (1 / 32 : ℝ) = r at *
  generalize Real.log y = ly at *
  have hN0 : 0 < N := by linarith
  have hF0 : 0 < F := by linarith
  have hNF : F ≤ N * F := by
    have := mul_le_mul_of_nonneg_right hN1 hF0.le
    linarith
  have hAF : A * F ≤ A * (N * F) := mul_le_mul_of_nonneg_left hNF hA0
  have hc1 : 0 ≤ A * (1 + c) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h1 : |LLsum Ppoly y kk d 0| ≤ |LLsum Ppoly y kk d 0 - N * dPpoly x / ly|
        + |N * dPpoly x / ly| := by
      have := abs_add_le (LLsum Ppoly y kk d 0 - N * dPpoly x / ly) (N * dPpoly x / ly)
      rwa [sub_add_cancel] at this
    have h2 : |N * dPpoly x / ly| ≤ 3 / 2 * (N * F / ly) := by
      rw [abs_of_nonneg (by positivity)]
      have h4 : dPpoly x ≤ 3 / 2 * F := by nlinarith
      calc N * dPpoly x / ly = N / ly * dPpoly x := by ring
        _ ≤ N / ly * (3 / 2 * F) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 3 / 2 * (N * F / ly) := by ring
    have h3 : A * F * (r / ly + 1 / ly ^ 2) ≤ A * (1 + c) * (N * F / ly) := by
      have e1 : r / ly + 1 / ly ^ 2 = (r + 1 / ly) * (1 / ly) := by
        field_simp
      have e2 : (r + 1 / ly) * (1 / ly) ≤ (1 + c) * (1 / ly) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc A * F * (r / ly + 1 / ly ^ 2) = A * F * ((r + 1 / ly) * (1 / ly)) := by rw [e1]
        _ ≤ A * F * ((1 + c) * (1 / ly)) := mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = A * (1 + c) * (1 / ly) * F := by ring
        _ ≤ A * (1 + c) * (1 / ly) * (N * F) := mul_le_mul_of_nonneg_left hNF (by positivity)
        _ = A * (1 + c) * (N * F / ly) := by ring
    calc |LLsum Ppoly y kk d 0| ≤ A * F * (r / ly + 1 / ly ^ 2) + 3 / 2 * (N * F / ly) := by
          linarith
      _ ≤ A * (1 + c) * (N * F / ly) + 3 / 2 * (N * F / ly) := by linarith
      _ = (3 / 2 + A * (1 + c)) * N * F / ly := by ring
  · have h1 : |LLsum Ppoly y kk d 1| ≤ |LLsum Ppoly y kk d 1 + N * Ppoly x|
        + |N * Ppoly x| := by
      have := abs_sub (LLsum Ppoly y kk d 1 + N * Ppoly x) (N * Ppoly x)
      rwa [add_sub_cancel_right] at this
    have h2 : |N * Ppoly x| ≤ 3 / 2 * (N * F) := by
      rw [abs_of_nonneg (by positivity)]
      have h4 : Ppoly x ≤ 3 / 2 * F := by nlinarith
      calc N * Ppoly x ≤ N * (3 / 2 * F) := mul_le_mul_of_nonneg_left h4 hN0.le
        _ = 3 / 2 * (N * F) := by ring
    have h3 : A * F * (r + 1 / ly) ≤ A * (1 + c) * (N * F) := by
      calc A * F * (r + 1 / ly) ≤ A * F * (1 + c) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = A * (1 + c) * F := by ring
        _ ≤ A * (1 + c) * (N * F) := mul_le_mul_of_nonneg_left hNF hc1
    calc |LLsum Ppoly y kk d 1| ≤ A * F * (r + 1 / ly) + 3 / 2 * (N * F) := by linarith
      _ ≤ A * (1 + c) * (N * F) + 3 / 2 * (N * F) := by linarith
      _ = (3 / 2 + A * (1 + c)) * N * F := by ring
  · refine le_trans a2 ?_
    have h5 : A * 1 ≤ A * (1 + c) := mul_le_mul_of_nonneg_left (by linarith) hA0
    have h6 : A * F ≤ (3 / 2 + A * (1 + c)) * F :=
      mul_le_mul_of_nonneg_right (by linarith) hF0.le
    exact h6

namespace PK

theorem le_abs_mul (C : ℝ) {t : ℝ} (ht : 0 ≤ t) : C * t ≤ |C| * t :=
  mul_le_mul_of_nonneg_right (le_abs_self C) ht

theorem abs_Lam_le {θ T : ℝ} {k : ℕ} (st : Setup θ T k) :
    |L0 T + Real.log k| ≤ 2 * Real.log T := by
  rw [abs_of_nonneg (add_nonneg st.hL0 st.hv0)]
  linarith [st.hL0L, st.hv1, st.hlyL]

theorem abs_dPpoly_le {θ T : ℝ} {k : ℕ} (st : Setup θ T k) : |dPpoly (xk θ T k)| ≤ 3 / 2 := by
  obtain ⟨h0, h1⟩ := dPpoly_mem st.hx0 st.hx1
  rw [abs_of_nonneg h0]
  exact h1

theorem abs_Ppoly_le {θ T : ℝ} {k : ℕ} (st : Setup θ T k) : |Ppoly (xk θ T k)| ≤ 1 := by
  obtain ⟨h0, h1⟩ := Ppoly_mem st.hx0 st.hx1
  rw [abs_of_nonneg h0]
  exact h1

end PK

theorem term1 (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k ∈ Krange θ T,
      |S2 w T k * LLsum Ppoly (ymol θ T) k k 0
          - w.kap1 * Xk T k
            * ((L0 T + Real.log k) ^ 2 / 2 * dPpoly (xk θ T k) / Real.log (ymol θ T))|
        ≤ C * Xk T k * rho θ T k := by
  obtain ⟨C₂, T₂, h2⟩ := S2_asymp w
  obtain ⟨A, hA0, hA⟩ := LL_Ppoly hM
  obtain ⟨A', hA'0, hA'⟩ := LL_Ppoly_bound hM
  refine ⟨|C₂| * A' / θ + 2 * |w.kap1| * A / θ ^ 2, max T₂ (PK.T0 θ), fun T hT k hk => ?_⟩
  have st := PK.setup hθ hθ1 (le_trans (le_max_right _ _) hT) hk
  have W := st.wt hθ hθ1
  have a2 := h2 T (le_trans (le_max_left _ _) hT) k st.hk1 st.hkT
  rw [log_Xk st.hT0 st.hk1] at a2
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast st.hk1
  obtain ⟨b0, -, -⟩ := hA (ymol θ T) st.hy2 k hk1R st.hky k st.hk1
  obtain ⟨c0, -, -⟩ := hA' (ymol θ T) st.hy2 k hk1R st.hky k st.hk1
  have a2' : |S2 w T k - (φ k : ℝ) / k * w.kap1 * Xk T k * (L0 T + Real.log k) ^ 2 / 2|
      ≤ |C₂| * Xk T k * Real.log T * s1 k := by
    refine le_trans a2 ?_
    have h0 : 0 ≤ Xk T k * Real.log T * s1 k :=
      mul_nonneg (mul_nonneg st.hX.le (by linarith [st.hL1])) (by linarith [st.hs])
    have := PK.le_abs_mul C₂ h0
    calc C₂ * Xk T k * Real.log T * s1 k = C₂ * (Xk T k * Real.log T * s1 k) := by ring
      _ ≤ |C₂| * (Xk T k * Real.log T * s1 k) := this
      _ = |C₂| * Xk T k * Real.log T * s1 k := by ring
  exact PK.term1_alg W (abs_nonneg _) hA0 hA'0 (PK.abs_Lam_le st) a2' b0 c0

theorem term2 (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k ∈ Krange θ T,
      |S1 w T k * (Real.log k * LLsum Ppoly (ymol θ T) k k 0 + LLsum Ppoly (ymol θ T) k k 1)
          - w.kap1 * Xk T k
            * ((L0 T + Real.log k)
                * (Real.log k * dPpoly (xk θ T k) / Real.log (ymol θ T) - Ppoly (xk θ T k)))|
        ≤ C * Xk T k * rho θ T k := by
  obtain ⟨C₁, T₁, h1⟩ := S1_asymp w
  obtain ⟨A, hA0, hA⟩ := LL_Ppoly hM
  obtain ⟨A', hA'0, hA'⟩ := LL_Ppoly_bound hM
  refine ⟨2 * |C₁| * A' + 5 / 2 * |mom1 (Hsym w.h)|
      + 4 * A * (|w.kap1| / θ + |mom1 (Hsym w.h)|), max T₁ (PK.T0 θ), fun T hT k hk => ?_⟩
  have st := PK.setup hθ hθ1 (le_trans (le_max_right _ _) hT) hk
  have W := st.wt hθ hθ1
  have a1 := h1 T (le_trans (le_max_left _ _) hT) k st.hk1 st.hkT
  rw [log_Xk st.hT0 st.hk1] at a1
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast st.hk1
  obtain ⟨b0, b1, -⟩ := hA (ymol θ T) st.hy2 k hk1R st.hky k st.hk1
  obtain ⟨c0, c1, -⟩ := hA' (ymol θ T) st.hy2 k hk1R st.hky k st.hk1
  have a1' : |S1 w T k - (φ k : ℝ) / k * Xk T k
        * (w.kap1 * (L0 T + Real.log k) + mom1 (Hsym w.h))| ≤ |C₁| * k :=
    le_trans a1 (PK.le_abs_mul C₁ (Nat.cast_nonneg k))
  exact PK.term2_alg W (abs_nonneg _) hA0 hA'0 (PK.abs_Lam_le st) st.hv0 st.hv1
    (PK.abs_dPpoly_le st) (PK.abs_Ppoly_le st) a1' b0 b1 c0 c1

theorem term3 (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k ∈ Krange θ T,
      |S0 w T k * (Real.log k * LLsum Ppoly (ymol θ T) k k 1 + LLsum Ppoly (ymol θ T) k k 2)
          + w.kap1 * Xk T k * (Real.log k * Ppoly (xk θ T k))|
        ≤ C * Xk T k * rho θ T k := by
  obtain ⟨C₀', h0⟩ := S0_asymp w
  obtain ⟨A, hA0, hA⟩ := LL_Ppoly hM
  obtain ⟨A', hA'0, hA'⟩ := LL_Ppoly_bound hM
  refine ⟨7 * |C₀'| * (A' + A) + 2 * |w.kap1| * A, PK.T0 θ, fun T hT k hk => ?_⟩
  have st := PK.setup hθ hθ1 hT hk
  have W := st.wt hθ hθ1
  have a0 := h0 T st.hT0 k st.hk1
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast st.hk1
  obtain ⟨-, b1, b2⟩ := hA (ymol θ T) st.hy2 k hk1R st.hky k st.hk1
  obtain ⟨-, c1, -⟩ := hA' (ymol θ T) st.hy2 k hk1R st.hky k st.hk1
  have a0' : |S0 w T k - (φ k : ℝ) / k * w.kap1 * Xk T k| ≤ |C₀'| * k :=
    le_trans a0 (PK.le_abs_mul C₀' (Nat.cast_nonneg k))
  exact PK.term3_alg W (abs_nonneg _) hA0 hA'0 st.hv0 st.hv1 a0' b1 b2 c1

theorem mobiusF_mul_prime_le {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hpk : ¬ p ∣ k) :
    mobiusF (1 / 32) (k * p) ≤ 3 * mobiusF (1 / 32) k := by
  have hk0 : k ≠ 0 := by omega
  have hnot : p ∉ k.primeFactors := fun h => hpk (Nat.dvd_of_mem_primeFactors h)
  have hpf : (k * p).primeFactors = insert p k.primeFactors := by
    rw [Nat.primeFactors_mul hk0 hp.ne_zero, hp.primeFactors, Finset.union_comm]
    rfl
  have hF : 0 < mobiusF (1 / 32) k := mobiusF_pos (by norm_num) k
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hq : (p : ℝ) ^ ((1 / 32 : ℝ) - 1) ≤ 2 / 3 := by
    apply rpow_le_of_inv_cube_le (by linarith) (by norm_num)
    have h8 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp2 3
    calc ((p : ℝ) ^ 3)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h8
      _ ≤ (2 / 3) ^ 4 := by norm_num
  have h3 : (1 - (p : ℝ) ^ ((1 / 32 : ℝ) - 1))⁻¹ ≤ 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have e : mobiusF (1 / 32) (k * p)
      = (1 - (p : ℝ) ^ ((1 / 32 : ℝ) - 1))⁻¹ * mobiusF (1 / 32) k := by
    unfold mobiusF
    rw [hpf, Finset.prod_insert hnot]
  rw [e]
  exact mul_le_mul_of_nonneg_right h3 hF.le

theorem div_totient_mul_prime {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hpk : ¬ p ∣ k) :
    ((k * p : ℕ) : ℝ) / φ (k * p) = (k : ℝ) / φ k * ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hcop : Nat.Coprime k p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpk).symm
  have hφ : (0 : ℝ) < φ k := by exact_mod_cast Nat.totient_pos.mpr hk
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp1' : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [Nat.totient_mul hcop, Nat.totient_prime hp]
  push_cast [Nat.cast_sub hp.one_lt.le]
  field_simp

theorem sum_primes_log_sq_div_le : ∃ A : ℝ, ∀ z : ℝ, 1 ≤ z →
    ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, Real.log p ^ 2 / p ≤ A * (1 + Real.log z) ^ 2 ∧
    ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime,
        Real.log p ^ 2 / p * ((p : ℝ) / z) ^ (1 / 32 : ℝ) ≤ A * (1 + Real.log z) := by
  obtain ⟨A₁, h1⟩ := sum_vonMangoldt_log_div
  obtain ⟨A₂, h2⟩ := sum_vonMangoldt_log_rpow_le
  refine ⟨1 / 2 + |A₁| + |A₂|, fun z hz => ?_⟩
  have hz0 : 0 < z := by linarith
  have hlz : 0 ≤ Real.log z := Real.log_nonneg hz
  have hA₁ : 0 ≤ |A₁| := abs_nonneg _
  have hA₂ : 0 ≤ |A₂| := abs_nonneg _
  constructor
  · have step1 : ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, Real.log p ^ 2 / p
        ≤ ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, Λ n * Real.log n / n := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro n _
      split_ifs with hp
      · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
        apply le_of_eq
        ring
      · have h3 : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
        have h4 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
        positivity
    have h3 := (abs_le.mp (h1 z hz)).2
    have h4 : A₁ * (1 + Real.log z) ≤ |A₁| * (1 + Real.log z) :=
      PK.le_abs_mul A₁ (by linarith)
    have h5 : Real.log z ^ 2 / 2 + |A₁| * (1 + Real.log z)
        ≤ (1 / 2 + |A₁| + |A₂|) * (1 + Real.log z) ^ 2 := by
      have h6 : 0 ≤ |A₁| * Real.log z := mul_nonneg hA₁ hlz
      have h7 : 0 ≤ |A₁| * Real.log z ^ 2 := mul_nonneg hA₁ (sq_nonneg _)
      have h8 : 0 ≤ |A₂| * (1 + Real.log z) ^ 2 := mul_nonneg hA₂ (sq_nonneg _)
      nlinarith
    linarith
  · have hzr : 0 < z ^ (1 / 32 : ℝ) := Real.rpow_pos_of_pos hz0 _
    have step1 : ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime,
          Real.log p ^ 2 / p * ((p : ℝ) / z) ^ (1 / 32 : ℝ)
        ≤ ∑ n ∈ Finset.Icc 1 ⌊z⌋₊,
          Λ n * Real.log n * (n : ℝ) ^ ((1 / 32 : ℝ) - 1) / z ^ (1 / 32 : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro n _
      split_ifs with hp
      · have hn0 : (0 : ℝ) < n := by exact_mod_cast hp.pos
        rw [ArithmeticFunction.vonMangoldt_apply_prime hp, Real.div_rpow hn0.le hz0.le,
          Real.rpow_sub_one hn0.ne']
        apply le_of_eq
        ring
      · have h3 : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
        have h4 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
        have h5 : 0 ≤ (n : ℝ) ^ ((1 / 32 : ℝ) - 1) := Real.rpow_nonneg (Nat.cast_nonneg n) _
        positivity
    rw [← Finset.sum_div] at step1
    have h3 := h2 z hz
    have h4 : (∑ n ∈ Finset.Icc 1 ⌊z⌋₊, Λ n * Real.log n * (n : ℝ) ^ ((1 / 32 : ℝ) - 1))
        / z ^ (1 / 32 : ℝ) ≤ A₂ * (1 + Real.log z) := by
      rw [div_le_iff₀ hzr]
      calc ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, Λ n * Real.log n * (n : ℝ) ^ ((1 / 32 : ℝ) - 1)
          ≤ A₂ * z ^ (1 / 32 : ℝ) * (1 + Real.log z) := h3
        _ = A₂ * (1 + Real.log z) * z ^ (1 / 32 : ℝ) := by ring
    have h5 : A₂ * (1 + Real.log z) ≤ |A₂| * (1 + Real.log z) :=
      PK.le_abs_mul A₂ (by linarith)
    have h6 : |A₂| * (1 + Real.log z) ≤ (1 / 2 + |A₁| + |A₂|) * (1 + Real.log z) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

theorem term4a (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k ∈ Krange θ T,
      |T4 w θ T k + w.kap1 * Xk T k / Real.log (ymol θ T)
          * ∑ p ∈ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ k),
              vp p * dPpoly (xk θ T k - Real.log p / Real.log (ymol θ T))|
        ≤ C * Xk T k * rho θ T k := by
  obtain ⟨C0, h0⟩ := S0_asymp w
  obtain ⟨Cp, hCp⟩ := Sp_asymp w
  obtain ⟨A, hA0, hA⟩ := LL_Ppoly hM
  obtain ⟨A', hA'0, hA'⟩ := LL_Ppoly_bound hM
  obtain ⟨As, hAs⟩ := sum_primes_log_sq_div_le
  refine ⟨168 * (|C0| + |Cp|) * A' * |As| + 36 * |w.kap1| * A * |As|, PK.T0 θ,
    fun T hT k hk => ?_⟩
  have st := PK.setup hθ hθ1 hT hk
  have W := st.wt hθ hθ1
  have hk1 := st.hk1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hy0 : 0 < ymol θ T := by linarith [st.hy2]
  have hly0 : 0 < Real.log (ymol θ T) := by linarith [st.hly1]
  have hCs : 0 ≤ |C0| + |Cp| := by positivity
  have hF0 : 0 < mobiusF (1 / 32) k := mobiusF_pos (by norm_num) k
  have hz1 : 1 ≤ ymol θ T / k := by
    rw [le_div_iff₀ hk0]
    linarith [st.hky]

  have hterm : ∀ p ∈ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ k),
      |Real.log p ^ 2 * (S0 w T k + Sp w T k p)
          * (-(1 / (p : ℝ)) * LLsum Ppoly (ymol θ T) ((k : ℝ) * p) (k * p) 0)
        + w.kap1 * Xk T k / Real.log (ymol θ T)
          * (vp p * dPpoly (xk θ T k - Real.log p / Real.log (ymol θ T)))|
      ≤ Real.log p ^ 2 / p
          * (6 * (|C0| + |Cp|) * A' * ((k : ℝ) / φ k) * mobiusF (1 / 32) k * k
            / Real.log (ymol θ T))
        + (Real.log p ^ 2 / p * ((p : ℝ) / (ymol θ T / k)) ^ (1 / 32 : ℝ))
          * (6 * |w.kap1| * A * Xk T k * mobiusF (1 / 32) k / Real.log (ymol θ T))
        + Real.log p ^ 2 / p
          * (6 * |w.kap1| * A * Xk T k * mobiusF (1 / 32) k / Real.log (ymol θ T) ^ 2) := by
    intro p hpP
    obtain ⟨hpI, hpp, hpk⟩ := Finset.mem_filter.mp hpP
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hpz : (p : ℝ) ≤ ymol θ T / k :=
      le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hpI).2) (Nat.floor_le (by positivity))
    have hkpy : (k : ℝ) * p ≤ ymol θ T := by
      rw [le_div_iff₀ hk0] at hpz
      linarith
    have hkp1 : (1 : ℝ) ≤ (k : ℝ) * p := by nlinarith
    have hkpn : 1 ≤ k * p :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hpp.ne_zero)
    obtain ⟨b0, -, -⟩ := hA (ymol θ T) st.hy2 ((k : ℝ) * p) hkp1 hkpy (k * p) hkpn
    obtain ⟨c0, -, -⟩ := hA' (ymol θ T) st.hy2 ((k : ℝ) * p) hkp1 hkpy (k * p) hkpn
    rw [div_totient_mul_prime hk1 hpp hpk] at b0 c0
    have hxp : 1 - Real.log ((k : ℝ) * p) / Real.log (ymol θ T)
        = xk θ T k - Real.log p / Real.log (ymol θ T) := by
      unfold xk
      rw [Real.log_mul hk0.ne' hp0.ne']
      ring
    have hrp : (k : ℝ) * p / ymol θ T = (p : ℝ) / (ymol θ T / k) := by
      field_simp
    rw [hxp, hrp] at b0
    have hFp := mobiusF_mul_prime_le hk1 hpp hpk
    have hrp0 : 0 ≤ ((p : ℝ) / (ymol θ T / k)) ^ (1 / 32 : ℝ) :=
      Real.rpow_nonneg (by positivity) _
    have hNq : 0 ≤ (k : ℝ) / φ k * ((p : ℝ) / ((p : ℝ) - 1)) := by positivity
    have b0' : |LLsum Ppoly (ymol θ T) ((k : ℝ) * p) (k * p) 0
          - (k : ℝ) / φ k * ((p : ℝ) / ((p : ℝ) - 1))
            * dPpoly (xk θ T k - Real.log p / Real.log (ymol θ T)) / Real.log (ymol θ T)|
        ≤ A * (3 * mobiusF (1 / 32) k)
          * (((p : ℝ) / (ymol θ T / k)) ^ (1 / 32 : ℝ) / Real.log (ymol θ T)
            + 1 / Real.log (ymol θ T) ^ 2) := by
      refine le_trans b0 ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFp hA0) (by positivity)
    have c0' : |LLsum Ppoly (ymol θ T) ((k : ℝ) * p) (k * p) 0|
        ≤ A' * ((k : ℝ) / φ k * ((p : ℝ) / ((p : ℝ) - 1))) * (3 * mobiusF (1 / 32) k)
          / Real.log (ymol θ T) := by
      refine le_trans c0 ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hFp (mul_nonneg hA'0 hNq)) hly0.le
    have hq1 : 1 ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      rw [le_div_iff₀ hp1]
      linarith
    have hq2 : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hp1]
      linarith
    have hS : |S0 w T k + Sp w T k p
          - (φ k : ℝ) / k * w.kap1 * Xk T k * ((p : ℝ) / ((p : ℝ) - 1))|
        ≤ (|C0| + |Cp|) * k := by
      have e : S0 w T k + Sp w T k p
            - (φ k : ℝ) / k * w.kap1 * Xk T k * ((p : ℝ) / ((p : ℝ) - 1))
          = (S0 w T k - (φ k : ℝ) / k * w.kap1 * Xk T k)
            + (Sp w T k p - (φ k : ℝ) / k * w.kap1 * Xk T k / ((p : ℝ) - 1)) := by
        field_simp
        ring
      rw [e]
      have a0 := le_trans (h0 T st.hT0 k hk1) (PK.le_abs_mul C0 hk0.le)
      have ap := le_trans (hCp T st.hT0 k hk1 p hpp hpk) (PK.le_abs_mul Cp hk0.le)
      have := abs_add_le (S0 w T k - (φ k : ℝ) / k * w.kap1 * Xk T k)
        (Sp w T k p - (φ k : ℝ) / k * w.kap1 * Xk T k / ((p : ℝ) - 1))
      linarith
    have hvp : vp p = Real.log p ^ 2 * ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 / p := by
      unfold vp
      field_simp
    exact PK.term4a_alg W hCs hA0 hA'0 hp0 hq1 hq2 (sq_nonneg _) hrp0 hvp hS b0' c0'

  unfold T4
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul]
  have hsub : (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ k)
      ⊆ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  obtain ⟨s1', s2'⟩ := hAs (ymol θ T / k) hz1
  have hlz0 : 0 ≤ Real.log (ymol θ T / k) := Real.log_nonneg hz1
  have hlz : Real.log (ymol θ T / k) ≤ Real.log (ymol θ T) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hk0]
    nlinarith
  have hSa : ∑ p ∈ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ k),
        Real.log p ^ 2 / p ≤ |As| * (1 + Real.log (ymol θ T / k)) ^ 2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
      (le_trans s1' (PK.le_abs_mul As (sq_nonneg _)))
    intro p _ _
    positivity
  have hSb : ∑ p ∈ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ k),
        Real.log p ^ 2 / p * ((p : ℝ) / (ymol θ T / k)) ^ (1 / 32 : ℝ)
      ≤ |As| * (1 + Real.log (ymol θ T / k)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
      (le_trans s2' (PK.le_abs_mul As (by linarith)))
    intro p _ _
    have : 0 ≤ ((p : ℝ) / (ymol θ T / k)) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (by positivity) _
    positivity
  exact PK.term4a_sum_alg W hCs hA0 hA'0 (abs_nonneg As) hlz0 hlz hSa hSb

theorem term4b {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k ∈ Krange θ T,
      |∑ p ∈ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ k),
            vp p * dPpoly (xk θ T k - Real.log p / Real.log (ymol θ T))
          - Real.log (ymol θ T) ^ 2 * PPpoly (xk θ T k)|
        ≤ C * Real.log (ymol θ T) := by
  obtain ⟨A, hA⟩ := sum_prime_weight
  refine ⟨4 * |A|, PK.T0 θ, fun T hT k hk => ?_⟩
  have st := PK.setup hθ hθ1 hT hk
  have hk1 := st.hk1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hy0 : 0 < ymol θ T := by linarith [st.hy2]
  have hly1 := st.hly1
  have hv0 := st.hv0
  have hv1 := st.hv1
  set ly := Real.log (ymol θ T) with hly
  set v := Real.log (k : ℝ) with hv
  set x := xk θ T k with hx
  have hxdef : x = 1 - v / ly := rfl
  set V := Real.log (ymol θ T / k) with hV
  have hVdef : V = ly - v := Real.log_div hy0.ne' hk0.ne'
  have hly0 : 0 < ly := by linarith
  have hVx : V = x * ly := by
    rw [hVdef, hxdef]
    field_simp
  have hV0 : 0 ≤ V := by
    rw [hVdef]
    linarith
  have hexp : Real.exp V = ymol θ T / k := Real.exp_log (by positivity)

  have hGc : ContDiff ℝ 1 (fun s : ℝ => dPpoly (x - s / ly)) := by
    unfold dPpoly
    fun_prop
  have hGd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => dPpoly (x - s / ly)) (1 / ly) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => x - s / ly) (-(1 / ly)) s :=
      ((hasDerivAt_id' s).div_const ly).const_sub x
    have h2 := (hasDerivAt_dPpoly (x - s / ly)).comp s h1
    have h3 : HasDerivAt (dPpoly ∘ fun s : ℝ => x - s / ly) (1 / ly) s :=
      h2.congr_deriv (by ring)
    exact h3
  have hM : ∀ s ∈ Set.Icc 0 V, |dPpoly (x - s / ly)| ≤ 3 / 2 := by
    intro s hs
    have h1 : 0 ≤ x - s / ly := by
      rw [sub_nonneg, div_le_iff₀ hly0, ← hVx]
      exact hs.2
    have h2 : x - s / ly ≤ 1 := by
      have h3 : 0 ≤ s / ly := div_nonneg hs.1 hly0.le
      have h4 : x ≤ 1 := st.hx1
      linarith
    obtain ⟨h3, h4⟩ := dPpoly_mem h1 h2
    rw [abs_of_nonneg h3]
    exact h4
  have hM1 : ∀ s ∈ Set.Icc 0 V, |deriv (fun s : ℝ => dPpoly (x - s / ly)) s| ≤ 1 / ly := by
    intro s _
    rw [(hGd s).deriv, abs_of_nonneg (by positivity)]
  have h := hA k hk1 (fun s : ℝ => dPpoly (x - s / ly)) hGc V (3 / 2) (1 / ly) hV0 hM hM1
  rw [hexp] at h

  have hint : ∫ s in (0 : ℝ)..V, s * dPpoly (x - s / ly) = ly ^ 2 * PPpoly x := by
    have hΦ : ∀ s ∈ Set.uIcc 0 V,
        HasDerivAt (fun s : ℝ => (3 - 2 * x) / 4 * s ^ 2 + s ^ 3 / (3 * ly))
          (s * dPpoly (x - s / ly)) s := by
      intro s _
      have h1 := ((hasDerivAt_pow 2 s).const_mul ((3 - 2 * x) / 4)).fun_add
        ((hasDerivAt_pow 3 s).div_const (3 * ly))
      refine h1.congr_deriv ?_
      unfold dPpoly
      norm_num
      field_simp
      ring
    have hcont : Continuous (fun s : ℝ => s * dPpoly (x - s / ly)) := by
      unfold dPpoly
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ (hcont.intervalIntegrable _ _)]
    rw [hVx]
    unfold PPpoly
    field_simp
    ring
  rw [hint] at h
  have hbound : A * (3 / 2 * (1 + V + v) + 1 / ly * V ^ 2) ≤ 4 * |A| * ly := by
    have h2 : V ≤ ly := by
      rw [hVdef]
      linarith
    have h3 : 1 / ly * V ^ 2 ≤ ly := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hly0]
      nlinarith
    have h4 : V + v = ly := by
      rw [hVdef]
      ring
    have h1 : 3 / 2 * (1 + V + v) + 1 / ly * V ^ 2 ≤ 4 * ly := by linarith
    have h0 : 0 ≤ 3 / 2 * (1 + V + v) + 1 / ly * V ^ 2 := by positivity
    calc A * (3 / 2 * (1 + V + v) + 1 / ly * V ^ 2)
        ≤ |A| * (3 / 2 * (1 + V + v) + 1 / ly * V ^ 2) := PK.le_abs_mul A h0
      _ ≤ |A| * (4 * ly) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = 4 * |A| * ly := by ring
  exact le_trans h hbound

theorem term4 (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k ∈ Krange θ T,
      |T4 w θ T k + w.kap1 * Xk T k * (Real.log (ymol θ T) * PPpoly (xk θ T k))|
        ≤ C * Xk T k * rho θ T k := by
  obtain ⟨C₁, T₁, h1⟩ := term4a w hθ hθ1 hM
  obtain ⟨C₂, T₂, h2⟩ := term4b hθ hθ1
  refine ⟨C₁ + |w.kap1| * |C₂|, max (max T₁ T₂) (Real.exp (1 / θ)), fun T hT k hk => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTe : Real.exp (1 / θ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hTone : 1 ≤ T := le_trans (Real.one_le_exp (by positivity)) hTe

  have hly : 1 ≤ Real.log (ymol θ T) := by
    rw [log_ymol hT0]
    have h : 1 / θ ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le hT0]
      exact hTe
    calc (1 : ℝ) = θ * (1 / θ) := by field_simp
      _ ≤ θ * Real.log T := mul_le_mul_of_nonneg_left h hθ.le
  have hly0 : Real.log (ymol θ T) ≠ 0 := by linarith
  have hk1 : 1 ≤ k := (mem_Krange.mp hk).1
  have hX : 0 ≤ Xk T k := (Xk_pos hT0 hk1).le
  have hρ : 1 ≤ rho θ T k := one_le_rho hTone hk1
  have a := h1 T hT1 k hk
  have b := h2 T hT2 k hk
  set Sg := ∑ p ∈ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ k),
    vp p * dPpoly (xk θ T k - Real.log p / Real.log (ymol θ T)) with hSg
  set ly := Real.log (ymol θ T) with hlydef
  have e : T4 w θ T k + w.kap1 * Xk T k * (ly * PPpoly (xk θ T k))
      = (T4 w θ T k + w.kap1 * Xk T k / ly * Sg)
        - w.kap1 * Xk T k / ly * (Sg - ly ^ 2 * PPpoly (xk θ T k)) := by
    field_simp
    ring
  rw [e]
  have hb' : |w.kap1 * Xk T k / ly * (Sg - ly ^ 2 * PPpoly (xk θ T k))|
      ≤ |w.kap1| * |C₂| * Xk T k := by
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hX, abs_of_pos (by linarith : (0 : ℝ) < ly)]
    have hb2 : |Sg - ly ^ 2 * PPpoly (xk θ T k)| ≤ |C₂| * ly :=
      le_trans b (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    calc |w.kap1| * Xk T k / ly * |Sg - ly ^ 2 * PPpoly (xk θ T k)|
        ≤ |w.kap1| * Xk T k / ly * (|C₂| * ly) :=
          mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = |w.kap1| * |C₂| * Xk T k := by
          field_simp
  have hC₂ : 0 ≤ |w.kap1| * |C₂| * Xk T k := by positivity
  calc |(T4 w θ T k + w.kap1 * Xk T k / ly * Sg)
        - w.kap1 * Xk T k / ly * (Sg - ly ^ 2 * PPpoly (xk θ T k))|
      ≤ |T4 w θ T k + w.kap1 * Xk T k / ly * Sg|
        + |w.kap1 * Xk T k / ly * (Sg - ly ^ 2 * PPpoly (xk θ T k))| := abs_sub _ _
    _ ≤ C₁ * Xk T k * rho θ T k + |w.kap1| * |C₂| * Xk T k := add_le_add a hb'
    _ ≤ C₁ * Xk T k * rho θ T k + |w.kap1| * |C₂| * Xk T k * rho θ T k := by
        have := mul_le_mul_of_nonneg_left hρ hC₂
        rw [mul_one] at this
        linarith
    _ = (C₁ + |w.kap1| * |C₂|) * Xk T k * rho θ T k := by ring

theorem Ik_asymp (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k ∈ Krange θ T,
      |Ik w θ T k
          - w.kap1 * Xk T k * Wmain (L0 T) (Real.log (ymol θ T)) (Real.log k)|
        ≤ C * Xk T k * rho θ T k := by
  obtain ⟨C₁, T₁, h1⟩ := term1 w hθ hθ1 hM
  obtain ⟨C₂, T₂, h2⟩ := term2 w hθ hθ1 hM
  obtain ⟨C₃, T₃, h3⟩ := term3 w hθ hθ1 hM
  obtain ⟨C₄, T₄, h4⟩ := term4 w hθ hθ1 hM
  refine ⟨C₁ + C₂ + C₃ + C₄, max (max (max T₁ T₂) (max T₃ T₄)) 1, fun T hT k hk => ?_⟩
  have hT1 : T₁ ≤ T :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hT
  have hT3 : T₃ ≤ T :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hT
  have hT4 : T₄ ≤ T :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hT
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  have hk1 : 1 ≤ k := (mem_Krange.mp hk).1
  have a1 := h1 T hT1 k hk
  have a2 := h2 T hT2 k hk
  have a3 := h3 T hT3 k hk
  have a4 := h4 T hT4 k hk
  rw [Ik_eq w θ hT0 hk1]
  set y := ymol θ T with hy
  set ly := Real.log y with hly
  set v := Real.log (k : ℝ) with hv
  set X := Xk T k with hXdef
  set κ := w.kap1 with hκ
  set t1 := S2 w T k * LLsum Ppoly y k k 0 with ht1
  set t2 := S1 w T k * (v * LLsum Ppoly y k k 0 + LLsum Ppoly y k k 1) with ht2
  set t3 := S0 w T k * (v * LLsum Ppoly y k k 1 + LLsum Ppoly y k k 2) with ht3
  set t4 := T4 w θ T k with ht4
  have hx : xk θ T k = 1 - v / ly := rfl
  rw [hx] at a1 a2 a3 a4
  have e : t1 - t2 - t3 + t4 - κ * X * Wmain (L0 T) ly v
      = (t1 - κ * X * ((L0 T + v) ^ 2 / 2 * dPpoly (1 - v / ly) / ly))
        - (t2 - κ * X * ((L0 T + v) * (v * dPpoly (1 - v / ly) / ly - Ppoly (1 - v / ly))))
        - (t3 + κ * X * (v * Ppoly (1 - v / ly)))
        + (t4 + κ * X * (ly * PPpoly (1 - v / ly))) := by
    unfold Wmain
    ring
  rw [e]
  have tri : ∀ a b c d : ℝ, |a - b - c + d| ≤ |a| + |b| + |c| + |d| := by
    intro a b c d
    calc |a - b - c + d| ≤ |a - b - c| + |d| := abs_add_le _ _
      _ ≤ |a - b| + |c| + |d| := by
          have := abs_sub (a - b) c
          linarith
      _ ≤ |a| + |b| + |c| + |d| := by
          have := abs_sub a b
          linarith
  refine le_trans (tri _ _ _ _) ?_
  have : (C₁ + C₂ + C₃ + C₄) * X * rho θ T k
      = C₁ * X * rho θ T k + C₂ * X * rho θ T k + C₃ * X * rho θ T k + C₄ * X * rho θ T k := by
    ring
  rw [this]
  exact add_le_add (add_le_add (add_le_add a1 a2) a3) a4

end BHB.MT
end
end Src_BHB_MainT1_PerK

section Src_BHB_MainT1_CommonTame

open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MT

theorem one_le_pprod {g : ℕ → ℝ} (hg : ∀ p : ℕ, p.Prime → 0 ≤ g p) (k : ℕ) : 1 ≤ pprod g k := by
  unfold pprod
  calc (1 : ℝ) = ∏ _p ∈ k.primeFactors, (1 : ℝ) := by simp
    _ ≤ ∏ p ∈ k.primeFactors, (1 + g p) := by
        apply Finset.prod_le_prod (fun _ _ => zero_le_one)
        intro p hp
        have := hg p (Nat.mem_primeFactors.mp hp).1
        linarith

theorem pprod_nonneg {g : ℕ → ℝ} (hg : ∀ p : ℕ, p.Prime → 0 ≤ g p) (k : ℕ) : 0 ≤ pprod g k :=
  le_trans zero_le_one (one_le_pprod hg k)

theorem pprod_mul_of_coprime (g : ℕ → ℝ) {m n : ℕ} (h : Nat.Coprime m n) :
    pprod g (m * n) = pprod g m * pprod g n := by
  unfold pprod
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

theorem pprod_mul_pprod (g₁ g₂ : ℕ → ℝ) (k : ℕ) :
    pprod g₁ k * pprod g₂ k = pprod (fun p => g₁ p + g₂ p + g₁ p * g₂ p) k := by
  unfold pprod
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => by ring

namespace TA

theorem moebius_sq_of_squarefree {d : ℕ} (hd : Squarefree d) : ((μ d : ℤ) : ℝ) ^ 2 = 1 := by
  have := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hd
  exact_mod_cast this

theorem moebius_sq_of_not_squarefree {d : ℕ} (hd : ¬ Squarefree d) : ((μ d : ℤ) : ℝ) ^ 2 = 0 := by
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]
  simp

theorem sqrt_le_self {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ x by linarith)
  have h1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  nlinarith

theorem nonneg_of_tameWt {a : ℝ} {g : ℕ → ℝ} (hg : TameWt a g) : 0 ≤ a := by
  obtain ⟨h1, h2⟩ := hg 2 Nat.prime_two
  have hsq : 0 < Real.sqrt ((2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have := mul_nonneg (h1.trans h2) hsq.le
  rwa [div_mul_cancel₀ _ hsq.ne'] at this

end TA

theorem pprod_eq_sum_divisors (g : ℕ → ℝ) {k : ℕ} (hk : Squarefree k) :
    pprod g k = ∑ d ∈ k.divisors, ∏ p ∈ d.primeFactors, g p := by
  unfold pprod
  rw [Finset.prod_one_add]
  have hk0 : k ≠ 0 := hk.ne_zero
  refine Finset.sum_nbij' (fun S => ∏ p ∈ S, p) (fun d => d.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Nat.mem_divisors]
    refine ⟨?_, hk0⟩
    calc ∏ p ∈ S, p ∣ ∏ p ∈ k.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hS
      _ = k := Nat.prod_primeFactors_of_squarefree hk
  · intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1 hd.2
  · intro S hS
    rw [Finset.mem_powerset] at hS
    exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
  · intro d hd
    rw [Nat.mem_divisors] at hd
    exact Nat.prod_primeFactors_of_squarefree (hk.squarefree_of_dvd hd.1)
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hS hp)]

theorem mobiusF_eq_pprod (δ : ℝ) (k : ℕ) :
    mobiusF δ k = pprod (fun p => (1 - (p : ℝ) ^ (δ - 1))⁻¹ - 1) k := by
  unfold mobiusF pprod
  exact Finset.prod_congr rfl fun p _ => by ring

theorem div_totient_eq_pprod {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) / φ k = pprod (fun p => 1 / ((p : ℝ) - 1)) k := by
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact this.ne'
  have h' : ((φ k : ℕ) : ℝ) = k * ∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := Nat.totient_eq_mul_prod_factors k
    have := congrArg (fun q : ℚ => (q : ℝ)) h
    simpa using this
  unfold pprod
  rw [h', ← div_div, div_self hk0, one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp2 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

theorem sum_divisors_inv_eq_pprod {k : ℕ} (hk : Squarefree k) :
    ∑ e ∈ k.divisors, 1 / (e : ℝ) = pprod (fun p => 1 / (p : ℝ)) k := by
  rw [pprod_eq_sum_divisors _ hk]
  refine Finset.sum_congr rfl fun e he => ?_
  have hsq : Squarefree e := hk.squarefree_of_dvd (Nat.dvd_of_mem_divisors he)
  have h : (e : ℝ) = ∏ p ∈ e.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  rw [h]
  simp only [one_div, Finset.prod_inv_distrib]

theorem tameWt_mobiusF : TameWt 4 (fun p => (1 - (p : ℝ) ^ ((1 / 32 : ℝ) - 1))⁻¹ - 1) := by
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hq0 : 0 < (p : ℝ) ^ ((1 / 32 : ℝ) - 1) := Real.rpow_pos_of_pos hp0 _
  have hq23 : (p : ℝ) ^ ((1 / 32 : ℝ) - 1) ≤ 2 / 3 := by
    apply rpow_le_of_inv_cube_le (by linarith) (by norm_num)
    have h8 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp2 3
    calc ((p : ℝ) ^ 3)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h8
      _ ≤ (2 / 3) ^ 4 := by norm_num
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hqs : (p : ℝ) ^ ((1 / 32 : ℝ) - 1) ≤ 1 / Real.sqrt p := by
    have h1 : (p : ℝ) ^ ((1 / 32 : ℝ) - 1) ≤ (p : ℝ) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_neg hp0.le, ← Real.sqrt_eq_rpow, ← one_div] at h1
    exact h1
  beta_reduce
  generalize (p : ℝ) ^ ((1 / 32 : ℝ) - 1) = q at hq0 hq23 hqs ⊢
  have h1q : 0 < 1 - q := by linarith
  have hinv : (1 - q)⁻¹ ≤ 1 + 3 * q := by
    rw [inv_le_iff_one_le_mul₀ h1q]
    nlinarith
  have hone : 1 ≤ (1 - q)⁻¹ := (one_le_inv₀ h1q).mpr (by linarith)
  refine ⟨by linarith, ?_⟩
  calc (1 - q)⁻¹ - 1 ≤ 3 * q := by linarith
    _ ≤ 3 * (1 / Real.sqrt p) := by linarith
    _ ≤ 4 / Real.sqrt p := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (by norm_num) hsq.le

theorem tameWt_div_totient : TameWt 2 (fun p => 1 / ((p : ℝ) - 1)) := by
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hsq1 : Real.sqrt p ≤ p := TA.sqrt_le_self (by linarith)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ hp1 hsq]
  linarith

theorem tameWt_inv : TameWt 1 (fun p => 1 / (p : ℝ)) := by
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hsq1 : Real.sqrt p ≤ p := TA.sqrt_le_self (by linarith)
  exact ⟨by positivity, one_div_le_one_div_of_le hsq hsq1⟩

theorem TameWt.add_mul {a b : ℝ} {g₁ g₂ : ℕ → ℝ} (h₁ : TameWt a g₁) (h₂ : TameWt b g₂) :
    TameWt (a + b + a * b) (fun p => g₁ p + g₂ p + g₁ p * g₂ p) := by
  intro p hp
  obtain ⟨h1a, h1b⟩ := h₁ p hp
  obtain ⟨h2a, h2b⟩ := h₂ p hp
  have ha : 0 ≤ a := TA.nonneg_of_tameWt h₁
  have hb : 0 ≤ b := TA.nonneg_of_tameWt h₂
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hsq1 : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr hp1
  have hsq : 0 < Real.sqrt p := by linarith
  refine ⟨add_nonneg (add_nonneg h1a h2a) (mul_nonneg h1a h2a), ?_⟩
  have hab : 0 ≤ a * b / Real.sqrt p := div_nonneg (mul_nonneg ha hb) hsq.le
  calc g₁ p + g₂ p + g₁ p * g₂ p
      ≤ a / Real.sqrt p + b / Real.sqrt p + (a / Real.sqrt p) * (b / Real.sqrt p) :=
        add_le_add (add_le_add h1b h2b) (mul_le_mul h1b h2b h2a (h1a.trans h1b))
    _ = a / Real.sqrt p + b / Real.sqrt p + (a * b / Real.sqrt p) / Real.sqrt p := by
        field_simp
    _ ≤ a / Real.sqrt p + b / Real.sqrt p + a * b / Real.sqrt p := by
        have := div_le_self hab hsq1
        linarith
    _ = (a + b + a * b) / Real.sqrt p := by ring

theorem sum_sqfree_prod_le {a : ℕ → ℝ} (ha : ∀ p : ℕ, 0 ≤ a p) (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) ^ 2 * ∏ p ∈ d.primeFactors, a p
      ≤ ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 + a p) := by
  classical
  rw [Finset.prod_one_add]
  have h1 : ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) ^ 2 * ∏ p ∈ d.primeFactors, a p
      = ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, ∏ p ∈ d.primeFactors, a p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hd
    · rw [TA.moebius_sq_of_squarefree hd, one_mul]
    · rw [TA.moebius_sq_of_not_squarefree hd, zero_mul]
  have hinj : Set.InjOn Nat.primeFactors ((Finset.Icc 1 N).filter Squarefree : Finset ℕ) := by
    intro d hd e he hde
    rw [Finset.mem_coe, Finset.mem_filter] at hd he
    calc d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd.2).symm
      _ = ∏ p ∈ e.primeFactors, p := by rw [hde]
      _ = e := Nat.prod_primeFactors_of_squarefree he.2
  rw [h1, ← Finset.sum_image (f := fun S : Finset ℕ => ∏ p ∈ S, a p) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    rw [Finset.mem_image] at hS
    obtain ⟨d, hd, rfl⟩ := hS
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    rw [Finset.mem_powerset]
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpp.one_lt.le, (Nat.le_of_dvd (by omega) hpd).trans hd.1.2⟩, hpp⟩
  · intro S _ _
    exact Finset.prod_nonneg fun p _ => ha p

theorem prod_primes_le_exp {a : ℕ → ℝ} (ha : ∀ p : ℕ, 0 ≤ a p) (N : ℕ) :
    ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 + a p)
      ≤ Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, a p) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod (fun p _ => by linarith [ha p]) fun p _ => by
    linarith [Real.add_one_le_exp (a p)]

theorem TA.sum_inv_mul_sqrt_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, 1 / ((n : ℝ) * Real.sqrt n) ≤ 3 - 2 / Real.sqrt N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hs0 : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN0
    have ht0 : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hN1
    have hss : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = N := Real.mul_self_sqrt hN0.le
    have htt : Real.sqrt ((N + 1 : ℕ) : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by
      rw [Real.mul_self_sqrt hN1.le]
      push_cast
      ring
    have hst : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    have e1 : ((N + 1 : ℕ) : ℝ) = Real.sqrt ((N + 1 : ℕ) : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ) := by
      rw [htt]
      push_cast
      ring
    have key : 1 / (((N + 1 : ℕ) : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ))
        ≤ 2 / Real.sqrt (N : ℝ) - 2 / Real.sqrt ((N + 1 : ℕ) : ℝ) := by
      generalize Real.sqrt ((N + 1 : ℕ) : ℝ) = t at ht0 htt hst e1 ⊢
      generalize Real.sqrt (N : ℝ) = s at hs0 hss hst ⊢
      rw [e1, div_sub_div _ _ hs0.ne' ht0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (t - s) * (t + s) = 1 := by nlinarith
      have h2 : s * (t + s) ≤ 2 * (t * t) := by nlinarith
      have h3 : s ≤ 2 * (t * t) * (t - s) := by
        calc s = s * (t + s) * (t - s) := by rw [mul_assoc, mul_comm (t + s), h1, mul_one]
          _ ≤ 2 * (t * t) * (t - s) := mul_le_mul_of_nonneg_right h2 (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right h3 ht0.le]
    linarith

theorem sum_primes_inv_mul_sqrt_le (N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, 1 / ((p : ℝ) * Real.sqrt p) ≤ 3 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, 1 / ((p : ℝ) * Real.sqrt p)
      ≤ ∑ n ∈ Finset.Icc 1 N, 1 / ((n : ℝ) * Real.sqrt n) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => by
          positivity
    _ ≤ 3 - 2 / Real.sqrt N := TA.sum_inv_mul_sqrt_le N hN
    _ ≤ 3 := by
        have : 0 ≤ 2 / Real.sqrt (N : ℝ) := by positivity
        linarith

namespace TA

theorem sum_sqfree_prod_le_exp {c : ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hc : ∀ p : ℕ, p.Prime → 0 ≤ c p ∧ c p ≤ b / ((p : ℝ) * Real.sqrt p)) (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) ^ 2 * ∏ p ∈ d.primeFactors, c p ≤ Real.exp (3 * b) := by
  have hc' : ∀ p : ℕ, 0 ≤ (if p.Prime then c p else 0) := by
    intro p
    split_ifs with hp
    · exact (hc p hp).1
    · exact le_rfl
  have h1 : ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) ^ 2 * ∏ p ∈ d.primeFactors, c p
      = ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) ^ 2 *
          ∏ p ∈ d.primeFactors, (if p.Prime then c p else 0) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [if_pos (Nat.prime_of_mem_primeFactors hp)]
  rw [h1]
  refine (sum_sqfree_prod_le hc' N).trans ((prod_primes_le_exp hc' N).trans ?_)
  apply Real.exp_le_exp.mpr
  calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (if p.Prime then c p else 0)
      ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, b * (1 / ((p : ℝ) * Real.sqrt p)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpp := (Finset.mem_filter.mp hp).2
        rw [if_pos hpp, mul_one_div]
        exact (hc p hpp).2
    _ = b * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, 1 / ((p : ℝ) * Real.sqrt p) := by
        rw [Finset.mul_sum]
    _ ≤ b * 3 := mul_le_mul_of_nonneg_left (sum_primes_inv_mul_sqrt_le N) hb
    _ = 3 * b := by ring

theorem totient_cast_of_squarefree {d : ℕ} (hd : Squarefree d) :
    ((φ d : ℕ) : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hd,
    Nat.div_self (Nat.pos_of_ne_zero hd.ne_zero), one_mul, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]

theorem cast_eq_prod_of_squarefree {d : ℕ} (hd : Squarefree d) :
    (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]

end TA

theorem sum_sqfree_prod_div_le {a : ℝ} {g : ℕ → ℝ} (hg : TameWt a g) (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, g p) / d ≤ Real.exp (3 * a) ∧
    ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, g p) / φ d
      ≤ Real.exp (6 * a) := by
  have ha : 0 ≤ a := TA.nonneg_of_tameWt hg
  constructor
  · have h1 : ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, g p) / d
        = ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) ^ 2 * ∏ p ∈ d.primeFactors, g p / (p : ℝ) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : Squarefree d
      · rw [Finset.prod_div_distrib, ← TA.cast_eq_prod_of_squarefree hd, mul_div_assoc]
      · rw [TA.moebius_sq_of_not_squarefree hd, zero_mul, zero_mul, zero_div]
    rw [h1]
    refine TA.sum_sqfree_prod_le_exp ha (fun p hp => ?_) N
    obtain ⟨h0, h1⟩ := hg p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
    refine ⟨div_nonneg h0 hp0.le, ?_⟩
    calc g p / (p : ℝ) ≤ (a / Real.sqrt p) / p := div_le_div_of_nonneg_right h1 hp0.le
      _ = a / ((p : ℝ) * Real.sqrt p) := by rw [div_div, mul_comm]
  · have h1 : ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, g p) / φ d
        = ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) ^ 2 * ∏ p ∈ d.primeFactors, g p / ((p : ℝ) - 1) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : Squarefree d
      · rw [Finset.prod_div_distrib, ← TA.totient_cast_of_squarefree hd, mul_div_assoc]
      · rw [TA.moebius_sq_of_not_squarefree hd, zero_mul, zero_mul, zero_div]
    rw [h1]
    have h6 : (6 : ℝ) * a = 3 * (2 * a) := by ring
    rw [h6]
    refine TA.sum_sqfree_prod_le_exp (by linarith) (fun p hp => ?_) N
    obtain ⟨h0, h1⟩ := hg p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
    refine ⟨div_nonneg h0 hp1.le, ?_⟩
    have h2 : 1 / ((p : ℝ) - 1) ≤ 2 / p := by
      rw [div_le_div_iff₀ hp1 hp0]
      linarith
    calc g p / ((p : ℝ) - 1) = g p * (1 / ((p : ℝ) - 1)) := by rw [mul_one_div]
      _ ≤ (a / Real.sqrt p) * (2 / p) :=
          mul_le_mul h1 h2 (by positivity) (h0.trans h1)
      _ = 2 * a / ((p : ℝ) * Real.sqrt p) := by
          field_simp

theorem TA.sum_rpow_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (δ - 1) ≤ (N : ℝ) ^ δ / δ := by
  induction N with
  | zero => simp [Real.zero_rpow hδ.ne']
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hNm : (N : ℝ) = ((N + 1 : ℕ) : ℝ) - 1 := by
      push_cast
      ring
    rw [hNm] at ih
    generalize ((N + 1 : ℕ) : ℝ) = m at hm1 ih ⊢
    have hm : 0 < m := by linarith
    have hinv : 1 / m ≤ 1 := by
      rw [div_le_one hm]
      exact hm1
    have hb := rpow_one_add_le_one_add_mul_self (s := -(1 / m)) (by linarith) hδ.le hδ1
    have hfac : m - 1 = m * (1 + -(1 / m)) := by
      field_simp
      ring
    have hmδ : 0 ≤ m ^ δ := Real.rpow_nonneg hm.le _
    have hNδ : (m - 1) ^ δ ≤ m ^ δ - δ * m ^ (δ - 1) := by
      rw [hfac, Real.mul_rpow hm.le (by linarith)]
      calc m ^ δ * (1 + -(1 / m)) ^ δ ≤ m ^ δ * (1 + δ * -(1 / m)) :=
            mul_le_mul_of_nonneg_left hb hmδ
        _ = m ^ δ - δ * m ^ (δ - 1) := by
            rw [Real.rpow_sub_one hm.ne']
            ring
    have h2 : (m - 1) ^ δ / δ ≤ m ^ δ / δ - m ^ (δ - 1) := by
      rw [div_le_iff₀ hδ]
      have : (m ^ δ / δ - m ^ (δ - 1)) * δ = m ^ δ - δ * m ^ (δ - 1) := by
        field_simp
      linarith
    linarith

theorem sum_rpow_sub_one_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {z : ℝ} (hz : 1 ≤ z) :
    ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (n : ℝ) ^ (δ - 1) ≤ (1 + 1 / δ) * z ^ δ := by
  have h := TA.sum_rpow_le hδ hδ1 ⌊z⌋₊
  have hz0 : 0 < z := by linarith
  have h2 : (⌊z⌋₊ : ℝ) ^ δ ≤ z ^ δ :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hz0.le) hδ.le
  have h3 : 0 ≤ z ^ δ := Real.rpow_nonneg hz0.le _
  calc ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (n : ℝ) ^ (δ - 1) ≤ (⌊z⌋₊ : ℝ) ^ δ / δ := h
    _ ≤ z ^ δ / δ := div_le_div_of_nonneg_right h2 hδ.le
    _ ≤ (1 + 1 / δ) * z ^ δ := by
        rw [add_mul, one_mul, one_div_mul_eq_div]
        linarith

theorem TA.sum_Icc_sum_divisors (N : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, F d (k / d)
      = ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 (N / d), F d e := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨x.2, x.1 / x.2⟩) (fun x => ⟨x.1 * x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hk1, hkN⟩, hdk, hk0⟩ := h
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdk (by omega)
    have hdk' : d ≤ k := Nat.le_of_dvd (by omega) hdk
    exact ⟨⟨hd0, hdk'.trans hkN⟩, Nat.div_pos hdk' hd0, Nat.div_le_div_right hkN⟩
  · rintro ⟨d, e⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hd1, hdN⟩, he1, heN⟩ := h
    refine ⟨⟨Nat.mul_pos hd1 he1, ?_⟩, Dvd.intro _ rfl, (Nat.mul_pos hd1 he1).ne'⟩
    calc d * e ≤ d * (N / d) := Nat.mul_le_mul_left _ heN
      _ ≤ N := Nat.mul_div_le N d
  · rintro ⟨k, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h
    simp [Nat.mul_div_cancel' h.2.1]
  · rintro ⟨d, e⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h
    simp [Nat.mul_div_cancel_left e h.1.1]
  · rintro ⟨k, d⟩ h
    rfl

theorem sum_sqfree_tame_rpow (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ A : ℝ, ∀ g : ℕ → ℝ,
    TameWt a g → ∀ x : ℝ, 1 ≤ x →
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (μ k : ℝ) ^ 2 * pprod g k * (k : ℝ) ^ (δ - 1) ≤ A * x ^ δ := by
  refine ⟨(1 + 1 / δ) * Real.exp (3 * a), fun g hg x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hxδ : 0 ≤ x ^ δ := Real.rpow_nonneg hx0.le _
  have hδ' : 0 ≤ 1 + 1 / δ := by positivity
  have hg0 : ∀ d : ℕ, 0 ≤ ∏ p ∈ d.primeFactors, g p := fun d =>
    Finset.prod_nonneg fun p hp => (hg p (Nat.prime_of_mem_primeFactors hp)).1
  have hG0 : ∀ d : ℕ, 0 ≤ (μ d : ℝ) ^ 2 * ∏ p ∈ d.primeFactors, g p := fun d =>
    mul_nonneg (sq_nonneg _) (hg0 d)

  have step1 : ∀ k ∈ Finset.Icc 1 ⌊x⌋₊, (μ k : ℝ) ^ 2 * pprod g k * (k : ℝ) ^ (δ - 1)
      ≤ ∑ d ∈ k.divisors, (μ d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, g p) * (d : ℝ) ^ (δ - 1) *
          ((k / d : ℕ) : ℝ) ^ (δ - 1) := by
    intro k _
    by_cases hsq : Squarefree k
    · rw [TA.moebius_sq_of_squarefree hsq, one_mul, pprod_eq_sum_divisors g hsq, Finset.sum_mul]
      refine Finset.sum_le_sum fun d hd => ?_
      have hdk := Nat.dvd_of_mem_divisors hd
      rw [TA.moebius_sq_of_squarefree (hsq.squarefree_of_dvd hdk), one_mul, mul_assoc,
        ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul,
        Nat.mul_div_cancel' hdk]
    · rw [TA.moebius_sq_of_not_squarefree hsq, zero_mul, zero_mul]
      exact Finset.sum_nonneg fun d _ =>
        mul_nonneg (mul_nonneg (hG0 d) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)

  have step3 : ∀ d ∈ Finset.Icc 1 ⌊x⌋₊,
      ∑ e ∈ Finset.Icc 1 (⌊x⌋₊ / d),
          (μ d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, g p) * (d : ℝ) ^ (δ - 1) * (e : ℝ) ^ (δ - 1)
        ≤ (1 + 1 / δ) * x ^ δ * ((μ d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, g p) / d) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
    have hdx : (d : ℝ) ≤ x := le_trans (by exact_mod_cast hd.2) (Nat.floor_le hx0.le)
    have hz : 1 ≤ x / d := by
      rw [le_div_iff₀ hd0, one_mul]
      exact hdx
    have hs := sum_rpow_sub_one_le hδ hδ1 hz
    rw [Nat.floor_div_natCast] at hs
    rw [← Finset.mul_sum]
    have hdδ : 0 < (d : ℝ) ^ δ := Real.rpow_pos_of_pos hd0 _
    calc (μ d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, g p) * (d : ℝ) ^ (δ - 1) *
          ∑ e ∈ Finset.Icc 1 (⌊x⌋₊ / d), (e : ℝ) ^ (δ - 1)
        ≤ (μ d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, g p) * (d : ℝ) ^ (δ - 1) *
          ((1 + 1 / δ) * (x / d) ^ δ) :=
          mul_le_mul_of_nonneg_left hs
            (mul_nonneg (hG0 d) (Real.rpow_nonneg hd0.le _))
      _ = (1 + 1 / δ) * x ^ δ * ((μ d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, g p) / d) := by
          rw [Real.div_rpow hx0.le hd0.le, Real.rpow_sub_one hd0.ne']
          field_simp
  calc ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (μ k : ℝ) ^ 2 * pprod g k * (k : ℝ) ^ (δ - 1)
      ≤ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ k.divisors,
          (μ d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, g p) * (d : ℝ) ^ (δ - 1) *
            ((k / d : ℕ) : ℝ) ^ (δ - 1) := Finset.sum_le_sum step1
    _ = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ∑ e ∈ Finset.Icc 1 (⌊x⌋₊ / d),
          (μ d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, g p) * (d : ℝ) ^ (δ - 1) * (e : ℝ) ^ (δ - 1) :=
        TA.sum_Icc_sum_divisors ⌊x⌋₊ fun d e =>
          (μ d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, g p) * (d : ℝ) ^ (δ - 1) * (e : ℝ) ^ (δ - 1)
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
          (1 + 1 / δ) * x ^ δ * ((μ d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, g p) / d) :=
        Finset.sum_le_sum step3
    _ = (1 + 1 / δ) * x ^ δ *
          ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (μ d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, g p) / d := by
        rw [Finset.mul_sum]
    _ ≤ (1 + 1 / δ) * x ^ δ * Real.exp (3 * a) :=
        mul_le_mul_of_nonneg_left (sum_sqfree_prod_div_le hg ⌊x⌋₊).1 (mul_nonneg hδ' hxδ)
    _ = (1 + 1 / δ) * Real.exp (3 * a) * x ^ δ := by ring

end BHB.MT

end
end Src_BHB_MainT1_CommonTame

section Src_BHB_MainT1_CommonTotient

open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MT

open Classical in

def radSum (k M : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m ∈ Nat.factoredNumbers k.primeFactors), 1 / (m : ℝ)

namespace TO

def radSet (k M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter (fun m => m ∈ Nat.factoredNumbers k.primeFactors)

theorem mem_radSet {k M m : ℕ} :
    m ∈ radSet k M ↔ (1 ≤ m ∧ m ≤ M) ∧ m ∈ Nat.factoredNumbers k.primeFactors := by
  unfold radSet
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem radSum_eq (k M : ℕ) : radSum k M = ∑ m ∈ radSet k M, 1 / (m : ℝ) := by
  unfold radSum radSet
  exact Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ => rfl

def invHom : ℕ →* ℝ where
  toFun m := (m : ℝ)⁻¹
  map_one' := by simp
  map_mul' a b := by rw [Nat.cast_mul, mul_inv]

def invSqrtHom : ℕ →* ℝ where
  toFun m := (Real.sqrt m)⁻¹
  map_one' := by simp
  map_mul' a b := by rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a), mul_inv]

theorem prime_filter_primeFactors (k : ℕ) : k.primeFactors.filter Nat.Prime = k.primeFactors :=
  Finset.filter_true_of_mem fun _ hp => Nat.prime_of_mem_primeFactors hp

end TO

theorem hasSum_factoredNumbers_inv {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun m : Nat.factoredNumbers k.primeFactors => 1 / ((m : ℕ) : ℝ)) ((k : ℝ) / φ k) := by
  have hnorm : ∀ {p : ℕ}, p.Prime → ‖TO.invHom p‖ < 1 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    show ‖((p : ℝ))⁻¹‖ < 1
    rw [norm_inv, Real.norm_of_nonneg (by linarith)]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    hnorm k.primeFactors).2
  rw [TO.prime_filter_primeFactors] at h
  have hval : ∏ p ∈ k.primeFactors, (1 - TO.invHom p)⁻¹ = (k : ℝ) / φ k := by
    have h1 : ((φ k : ℚ) : ℝ) = (((k : ℚ) * ∏ p ∈ k.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
      rw [Nat.totient_eq_mul_prod_factors]
    push_cast at h1
    have hk0 : (k : ℝ) ≠ 0 := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      exact this.ne'
    have hne : ∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    rw [h1, Finset.prod_inv_distrib]
    show (∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ = _
    field_simp
  rw [hval] at h
  have hfun : (fun m : Nat.factoredNumbers k.primeFactors => 1 / ((m : ℕ) : ℝ))
      = fun m : Nat.factoredNumbers k.primeFactors => TO.invHom (m : ℕ) := by
    funext m
    exact one_div _
  rw [hfun]
  exact h

theorem hasSum_factoredNumbers_inv_sqrt (k : ℕ) :
    HasSum (fun m : Nat.factoredNumbers k.primeFactors => 1 / Real.sqrt ((m : ℕ) : ℝ))
      (pprod (fun p => 1 / (Real.sqrt p - 1)) k) := by
  have hsq : ∀ {p : ℕ}, p.Prime → 1 < Real.sqrt p := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hnorm : ∀ {p : ℕ}, p.Prime → ‖TO.invSqrtHom p‖ < 1 := by
    intro p hp
    show ‖(Real.sqrt p)⁻¹‖ < 1
    rw [norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact inv_lt_one_of_one_lt₀ (hsq hp)
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    hnorm k.primeFactors).2
  rw [TO.prime_filter_primeFactors] at h
  have hval : ∏ p ∈ k.primeFactors, (1 - TO.invSqrtHom p)⁻¹
      = pprod (fun p => 1 / (Real.sqrt p - 1)) k := by
    unfold pprod
    refine Finset.prod_congr rfl fun p hp => ?_
    have h1 := hsq (Nat.prime_of_mem_primeFactors hp)
    show (1 - (Real.sqrt p)⁻¹)⁻¹ = 1 + 1 / (Real.sqrt p - 1)
    have h2 : Real.sqrt p - 1 ≠ 0 := by linarith
    have h3 : Real.sqrt p ≠ 0 := by linarith
    field_simp
    ring
  rw [hval] at h
  have hfun : (fun m : Nat.factoredNumbers k.primeFactors => 1 / Real.sqrt ((m : ℕ) : ℝ))
      = fun m : Nat.factoredNumbers k.primeFactors => TO.invSqrtHom (m : ℕ) := by
    funext m
    exact one_div _
  rw [hfun]
  exact h

namespace TO

theorem hasSum_ind_inv {k : ℕ} (hk : 1 ≤ k) :
    HasSum ((Nat.factoredNumbers k.primeFactors).indicator fun m : ℕ => 1 / (m : ℝ))
      ((k : ℝ) / φ k) :=
  (hasSum_subtype_iff_indicator (f := fun m : ℕ => 1 / (m : ℝ))).mp (hasSum_factoredNumbers_inv hk)

theorem hasSum_ind_inv_sqrt (k : ℕ) :
    HasSum ((Nat.factoredNumbers k.primeFactors).indicator fun m : ℕ => 1 / Real.sqrt (m : ℝ))
      (pprod (fun p => 1 / (Real.sqrt p - 1)) k) :=
  (hasSum_subtype_iff_indicator (f := fun m : ℕ => 1 / Real.sqrt (m : ℝ))).mp
    (hasSum_factoredNumbers_inv_sqrt k)

end TO

theorem radSum_le {k : ℕ} (hk : 1 ≤ k) (M : ℕ) : radSum k M ≤ (k : ℝ) / φ k := by
  have h := TO.hasSum_ind_inv hk
  rw [TO.radSum_eq]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun m hm => ?_))
    (sum_le_hasSum (TO.radSet k M)
      (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) i) h)
  rw [Set.indicator_of_mem (TO.mem_radSet.mp hm).2]

theorem div_totient_le_radSum_add {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    (k : ℝ) / φ k
      ≤ radSum k (N / k) + Real.sqrt ((k : ℝ) / N) * pprod (fun p => 1 / (Real.sqrt p - 1)) k := by
  have h1 := TO.hasSum_ind_inv hk
  have h2 := (TO.hasSum_ind_inv_sqrt k).mul_left (Real.sqrt ((k : ℝ) / N))
  have h3 : HasSum ((↑(TO.radSet k (N / k)) : Set ℕ).indicator fun m : ℕ => 1 / (m : ℝ))
      (radSum k (N / k)) := by
    rw [TO.radSum_eq]
    exact (hasSum_subtype_iff_indicator (f := fun m : ℕ => 1 / (m : ℝ))).mp
      (Finset.hasSum (TO.radSet k (N / k)) _)
  refine hasSum_le (fun m => ?_) h1 (h3.add h2)
  by_cases hm : m ∈ Nat.factoredNumbers k.primeFactors
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
    have hm0 : 0 < m := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_factoredNumbers hm)
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
    by_cases hmN : m ≤ N / k
    · have hmem : m ∈ (↑(TO.radSet k (N / k)) : Set ℕ) :=
        Finset.mem_coe.mpr (TO.mem_radSet.mpr ⟨⟨hm0, hmN⟩, hm⟩)
      rw [Set.indicator_of_mem hmem]
      have : 0 ≤ Real.sqrt ((k : ℝ) / N) * (1 / Real.sqrt m) := by positivity
      linarith
    · have hnmem : m ∉ (↑(TO.radSet k (N / k)) : Set ℕ) :=
        fun h => hmN (TO.mem_radSet.mp (Finset.mem_coe.mp h)).1.2
      rw [Set.indicator_of_notMem hnmem, zero_add]
      have hlt : N < m * k := (Nat.div_lt_iff_lt_mul hk).mp (not_le.mp hmN)
      have hltR : (N : ℝ) < m * k := by exact_mod_cast hlt
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hk hkN)
      have hkR : (0 : ℝ) < k := by exact_mod_cast hk
      have hs : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hmR.le
      have hspos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmR
      have h4 : 1 / Real.sqrt m ≤ Real.sqrt ((k : ℝ) / N) := by
        rw [one_div, ← Real.sqrt_inv]
        apply Real.sqrt_le_sqrt
        rw [inv_eq_one_div, div_le_div_iff₀ hmR hNpos]
        linarith
      calc 1 / (m : ℝ) = (1 / Real.sqrt m) * (1 / Real.sqrt m) := by
            rw [div_mul_div_comm, one_mul, hs]
        _ ≤ Real.sqrt ((k : ℝ) / N) * (1 / Real.sqrt m) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
  · have hnmem : m ∉ (↑(TO.radSet k (N / k)) : Set ℕ) :=
      fun h => hm (TO.mem_radSet.mp (Finset.mem_coe.mp h)).2
    rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, Set.indicator_of_notMem hnmem]
    simp

namespace TO

def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem rad_dvd (n : ℕ) : rad n ∣ n := Nat.prod_primeFactors_dvd n

theorem rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem primeFactors_rad (n : ℕ) : (rad n).primeFactors = n.primeFactors :=
  Nat.primeFactors_prod_primeFactors n

theorem squarefree_rad (n : ℕ) : Squarefree (rad n) := by
  unfold rad
  rw [← Nat.radical_eq_prod_primeFactors]
  exact UniqueFactorizationMonoid.squarefree_radical

theorem rad_mul_of_mem {k m : ℕ} (hk : Squarefree k)
    (hm : m ∈ Nat.factoredNumbers k.primeFactors) : rad (k * m) = k := by
  unfold rad
  rw [Nat.primeFactors_mul hk.ne_zero (Nat.ne_zero_of_mem_factoredNumbers hm),
    Finset.union_eq_left.mpr (Nat.primeFactors_subset_of_mem_factoredNumbers hm),
    Nat.prod_primeFactors_of_squarefree hk]

theorem sum_fiber (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => rad n = k), 1 / (n : ℝ)
      = (μ k : ℝ) ^ 2 / k * radSum k (N / k) := by
  by_cases hsq : Squarefree k
  · have hμ : ((μ k : ℤ) : ℝ) ^ 2 = 1 := by
      have := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
      exact_mod_cast this
    rw [hμ, radSum_eq, Finset.mul_sum]
    refine Finset.sum_nbij' (fun n => n / k) (fun m => k * m) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn1, hnr⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn1
      have hkn : k ∣ n := by
        rw [← hnr]
        exact rad_dvd n
      have hq : 0 < n / k := Nat.div_pos (Nat.le_of_dvd hn1 hkn) hk
      rw [mem_radSet]
      refine ⟨⟨hq, Nat.div_le_div_right hnN⟩, ?_⟩
      refine Nat.mem_factoredNumbers_of_primeFactors_subset hq.ne' ?_
      rw [← hnr, primeFactors_rad]
      exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd (rad_dvd n)) (by omega)
    · intro m hm
      obtain ⟨⟨hm1, hmN⟩, hmf⟩ := mem_radSet.mp hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.mul_pos hk hm1, ?_⟩, rad_mul_of_mem hsq hmf⟩
      have := (Nat.le_div_iff_mul_le hk).mp hmN
      rwa [mul_comm]
    · intro n hn
      obtain ⟨_, hnr⟩ := Finset.mem_filter.mp hn
      have hkn : k ∣ n := by
        rw [← hnr]
        exact rad_dvd n
      exact Nat.mul_div_cancel' hkn
    · intro m _
      exact Nat.mul_div_cancel_left m hk
    · intro n hn
      obtain ⟨_, hnr⟩ := Finset.mem_filter.mp hn
      have hkn : k ∣ n := by
        rw [← hnr]
        exact rad_dvd n
      show 1 / (n : ℝ) = 1 / (k : ℝ) * (1 / ((n / k : ℕ) : ℝ))
      rw [one_div_mul_one_div, ← Nat.cast_mul, Nat.mul_div_cancel' hkn]
  · have hempty : (Finset.Icc 1 N).filter (fun n => rad n = k) = ∅ := by
      refine Finset.filter_false_of_mem fun n _ hnr => hsq ?_
      rw [← hnr]
      exact squarefree_rad n
    rw [hempty, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

end TO

theorem sum_inv_eq_sum_sqfree (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ)
      = ∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) ^ 2 / k * radSum k (N / k) := by
  have hmaps : ∀ n ∈ Finset.Icc 1 N, TO.rad n ∈ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨TO.rad_pos n, (Nat.le_of_dvd hn1 (TO.rad_dvd n)).trans hnN⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  exact Finset.sum_congr rfl fun k hk => TO.sum_fiber N (Finset.mem_Icc.mp hk).1

theorem tameWt_inv_sqrt_sub_one : TameWt 4 (fun p => 1 / (Real.sqrt p - 1)) := by
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs : (4 / 3 : ℝ) < Real.sqrt p := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
    linarith
  have hs1 : 0 < Real.sqrt p - 1 := by linarith
  refine ⟨by positivity, ?_⟩
  show 1 / (Real.sqrt p - 1) ≤ 4 / Real.sqrt p
  rw [div_le_div_iff₀ hs1 (by linarith)]
  linarith

theorem sum_inv_le_sum_mu_sq_div_totient (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) ^ 2 / φ k := by
  rw [sum_inv_eq_sum_sqfree]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk1 := (Finset.mem_Icc.mp hk).1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
  have hφ : (0 : ℝ) < φ k := by exact_mod_cast Nat.totient_pos.mpr hk1
  calc (μ k : ℝ) ^ 2 / k * radSum k (N / k) ≤ (μ k : ℝ) ^ 2 / k * ((k : ℝ) / φ k) :=
        mul_le_mul_of_nonneg_left (radSum_le hk1 _) (by positivity)
    _ = (μ k : ℝ) ^ 2 / φ k := by field_simp

theorem sum_mu_sq_div_totient_le : ∃ A : ℝ, ∀ N : ℕ, 1 ≤ N →
    ∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) ^ 2 / φ k ≤ ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) + A := by
  obtain ⟨A, hA⟩ := sum_sqfree_tame_rpow 4 (δ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨A, fun N hN => ?_⟩
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNR
  have hA' := hA _ tameWt_inv_sqrt_sub_one (N : ℝ) (by exact_mod_cast hN)
  rw [Nat.floor_natCast, ← Real.sqrt_eq_rpow] at hA'
  rw [sum_inv_eq_sum_sqfree]
  have hterm : ∀ k ∈ Finset.Icc 1 N, (μ k : ℝ) ^ 2 / φ k
      ≤ (μ k : ℝ) ^ 2 / k * radSum k (N / k)
        + ((μ k : ℝ) ^ 2 * pprod (fun p => 1 / (Real.sqrt p - 1)) k
            * (k : ℝ) ^ ((1 / 2 : ℝ) - 1)) / Real.sqrt N := by
    intro k hk
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
    have hφ : (0 : ℝ) < φ k := by exact_mod_cast Nat.totient_pos.mpr hk1
    have h1 := div_totient_le_radSum_add hk1 hkN
    have h2 : (k : ℝ) ^ ((1 / 2 : ℝ) - 1) = Real.sqrt k / k := by
      rw [Real.rpow_sub hkR, Real.rpow_one, Real.sqrt_eq_rpow]
    have h3 : Real.sqrt ((k : ℝ) / N) = Real.sqrt k / Real.sqrt N :=
      Real.sqrt_div (Nat.cast_nonneg k) _
    calc (μ k : ℝ) ^ 2 / φ k = (μ k : ℝ) ^ 2 / k * ((k : ℝ) / φ k) := by field_simp
      _ ≤ (μ k : ℝ) ^ 2 / k * (radSum k (N / k)
            + Real.sqrt ((k : ℝ) / N) * pprod (fun p => 1 / (Real.sqrt p - 1)) k) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by
          rw [h2, h3]
          field_simp
  calc ∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) ^ 2 / φ k
      ≤ ∑ k ∈ Finset.Icc 1 N, ((μ k : ℝ) ^ 2 / k * radSum k (N / k)
        + ((μ k : ℝ) ^ 2 * pprod (fun p => 1 / (Real.sqrt p - 1)) k
            * (k : ℝ) ^ ((1 / 2 : ℝ) - 1)) / Real.sqrt N) := Finset.sum_le_sum hterm
    _ = ∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) ^ 2 / k * radSum k (N / k)
        + (∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) ^ 2 * pprod (fun p => 1 / (Real.sqrt p - 1)) k
            * (k : ℝ) ^ ((1 / 2 : ℝ) - 1)) / Real.sqrt N := by
        rw [Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ ∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) ^ 2 / k * radSum k (N / k) + A := by
        have : (∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) ^ 2 * pprod (fun p => 1 / (Real.sqrt p - 1)) k
            * (k : ℝ) ^ ((1 / 2 : ℝ) - 1)) / Real.sqrt N ≤ A := by
          rw [div_le_iff₀ hsN]
          exact hA'
        linarith

theorem sum_mu_sq_div_totient : ∃ A : ℝ, ∀ x : ℝ, 1 ≤ x →
    |∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (μ k : ℝ) ^ 2 / φ k - Real.log x| ≤ A := by
  obtain ⟨A, hA⟩ := sum_mu_sq_div_totient_le
  refine ⟨1 + |A|, fun x hx => ?_⟩
  have hN : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hH : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 1 / (n : ℝ) = (harmonic ⌊x⌋₊ : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp only [one_div]
  have h1 := sum_inv_le_sum_mu_sq_div_totient ⌊x⌋₊
  have h2 := hA ⌊x⌋₊ hN
  rw [hH] at h1 h2
  have h3 := log_add_one_le_harmonic ⌊x⌋₊
  have h4 := harmonic_le_one_add_log ⌊x⌋₊
  have h5 : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast hN) (Nat.floor_le hx0.le)
  have h6 : Real.log x ≤ Real.log ((⌊x⌋₊ + 1 : ℕ) : ℝ) :=
    Real.log_le_log hx0 (by push_cast; exact (Nat.lt_floor_add_one x).le)
  have h7 := le_abs_self A
  have h8 := abs_nonneg A
  rw [abs_le]
  constructor <;> linarith

end BHB.MT
end
end Src_BHB_MainT1_CommonTotient

section Src_BHB_MainT1_CommonSqfree

open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MT

namespace SQ

def cw (k : ℕ) : ℝ := (μ k : ℝ) ^ 2 / φ k

theorem cw_nonneg (k : ℕ) : 0 ≤ cw k := by
  unfold cw
  positivity

theorem cw_zero : cw 0 = 0 := by simp [cw]

theorem cw_mul_of_coprime {d e : ℕ} (h : Nat.Coprime d e) : cw (d * e) = cw d * cw e := by
  unfold cw
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h, Nat.totient_mul h]
  push_cast
  ring

theorem cw_eq_zero {k : ℕ} (h : ¬ Squarefree k) : cw k = 0 := by
  unfold cw
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
  simp

theorem cw_prime {p : ℕ} (hp : p.Prime) : cw p = 1 / ((p : ℝ) - 1) := by
  unfold cw
  rw [ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le]
  norm_num

theorem sum_Icc_zero (N : ℕ) (F : ℕ → ℝ) (h0 : F 0 = 0) :
    ∑ k ∈ Finset.Icc 0 N, F k = ∑ k ∈ Finset.Icc 1 N, F k := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le N), Finset.sum_cons, h0, zero_add,
    ← Finset.Icc_add_one_left_eq_Ioc, zero_add]

theorem sum_cw_le : ∃ A : ℝ, 0 ≤ A ∧
    (∀ x : ℝ, 1 ≤ x → |∑ k ∈ Finset.Icc 1 ⌊x⌋₊, cw k - Real.log x| ≤ A) ∧
    ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, cw k ≤ A + Real.log N := by
  obtain ⟨A₀, hA₀⟩ := sum_mu_sq_div_totient
  refine ⟨|A₀|, abs_nonneg _, fun x hx => (hA₀ x hx).trans (le_abs_self _), fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have h := hA₀ (N : ℝ) (by exact_mod_cast hN)
    rw [Nat.floor_natCast] at h
    have h1 := (abs_le.mp h).2
    have h2 := le_abs_self A₀
    show ∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) ^ 2 / φ k ≤ _
    linarith

theorem sum_Icc_sum_divisors_le (N : ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ d e, 0 ≤ F d e) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, F d (n / d)
      ≤ ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N, F d e := by
  have h : ∀ (n : ℕ) (p : ℕ × ℕ), n ∈ Finset.Icc 1 N ∧ p ∈ n.divisorsAntidiagonal ↔
      n ∈ ({p.1 * p.2} : Finset ℕ) ∧
        p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p => p.1 * p.2 ≤ N := by
    intro n p
    simp only [Finset.mem_Icc, Nat.mem_divisorsAntidiagonal, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨-, h2⟩, h3, h4⟩
      subst h3
      have hp1 : 0 < p.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul h4)
      have hp2 : 0 < p.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul h4)
      exact ⟨rfl, ⟨⟨hp1, (Nat.le_mul_of_pos_right _ hp2).trans h2⟩,
        ⟨hp2, (Nat.le_mul_of_pos_left _ hp1).trans h2⟩⟩, h2⟩
    · rintro ⟨rfl, ⟨⟨h1, -⟩, ⟨h2, -⟩⟩, h3⟩
      exact ⟨⟨Nat.mul_pos h1 h2, h3⟩, rfl, (Nat.mul_pos h1 h2).ne'⟩
  have h0 : ∀ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, F d (n / d)
      = ∑ p ∈ n.divisorsAntidiagonal, F p.1 p.2 :=
    fun n _ => (Nat.sum_divisorsAntidiagonal (fun a b => F a b)).symm
  rw [Finset.sum_congr rfl h0, Finset.sum_comm' h]
  simp only [Finset.sum_singleton]
  rw [← Finset.sum_product']
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => hF p.1 p.2

theorem cw_mul_pprod_le (g : ℕ → ℝ) (hg : ∀ p : ℕ, p.Prime → 0 ≤ g p) (k : ℕ) :
    cw k * pprod g k
      ≤ ∑ d ∈ k.divisors, (μ d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, g p) / φ d * cw (k / d) := by
  by_cases hsq : Squarefree k
  · rw [pprod_eq_sum_divisors g hsq, Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun d hd => ?_)
    obtain ⟨e, rfl⟩ := Nat.dvd_of_mem_divisors hd
    have hcop : Nat.Coprime d e := (Nat.squarefree_mul_iff.mp hsq).1
    have hd0 : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul hsq.ne_zero)
    rw [Nat.mul_div_cancel_left e hd0, cw_mul_of_coprime hcop]
    unfold cw
    ring
  · rw [cw_eq_zero hsq, zero_mul]
    refine Finset.sum_nonneg fun d _ => ?_
    have h1 : 0 ≤ ∏ p ∈ d.primeFactors, g p :=
      Finset.prod_nonneg fun p hp => hg p (Nat.prime_of_mem_primeFactors hp)
    exact mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) h1) (Nat.cast_nonneg _)) (cw_nonneg _)

theorem sum_dvd_prime_le {g : ℕ → ℝ} (hg : ∀ p : ℕ, p.Prime → 0 ≤ g p) {p : ℕ} (hp : p.Prime)
    (N : ℕ) :
    ∑ k ∈ (Finset.Icc 1 N).filter (fun k => p ∣ k), cw k * pprod g k
      ≤ (1 + g p) / ((p : ℝ) - 1) * ∑ k ∈ Finset.Icc 1 N, cw k * pprod g k := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hgp := hg p hp
  have hc0 : 0 ≤ (1 + g p) / ((p : ℝ) - 1) := div_nonneg (by linarith) hp1.le
  have hnn : ∀ k, 0 ≤ cw k * pprod g k := fun k => mul_nonneg (cw_nonneg k) (pprod_nonneg hg k)
  have hbij : ∑ k ∈ (Finset.Icc 1 N).filter (fun k => p ∣ k), cw k * pprod g k
      = ∑ k' ∈ Finset.Icc 1 (N / p), cw (p * k') * pprod g (p * k') := by
    refine Finset.sum_nbij' (fun k => k / p) (fun k' => p * k') ?_ ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk1, hpk⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk1
      exact Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hk1 hpk) hp.pos, Nat.div_le_div_right hkN⟩
    · intro k' hk'
      obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk'
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.mul_pos hp.pos hk1, ?_⟩, dvd_mul_right p k'⟩
      have := (Nat.le_div_iff_mul_le hp.pos).mp hkN
      rwa [mul_comm]
    · intro k hk
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2
    · intro k' _
      exact Nat.mul_div_cancel_left k' hp.pos
    · intro k hk
      show cw k * pprod g k = cw (p * (k / p)) * pprod g (p * (k / p))
      rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2]
  have hterm : ∀ k' ∈ Finset.Icc 1 (N / p), cw (p * k') * pprod g (p * k')
      ≤ (1 + g p) / ((p : ℝ) - 1) * (cw k' * pprod g k') := by
    intro k' _
    by_cases hpk : p ∣ k'
    · have hnsq : ¬ Squarefree (p * k') := fun h =>
        hp.one_lt.ne' ((Nat.squarefree_mul_iff.mp h).1.eq_one_of_dvd hpk)
      rw [cw_eq_zero hnsq, zero_mul]
      exact mul_nonneg hc0 (hnn k')
    · have hcop : Nat.Coprime p k' := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpk
      have h2 : pprod g p = 1 + g p := by
        unfold pprod
        rw [hp.primeFactors, Finset.prod_singleton]
      rw [cw_mul_of_coprime hcop, pprod_mul_of_coprime g hcop, cw_prime hp, h2]
      apply le_of_eq
      ring
  rw [hbij, Finset.mul_sum]
  calc ∑ k' ∈ Finset.Icc 1 (N / p), cw (p * k') * pprod g (p * k')
      ≤ ∑ k' ∈ Finset.Icc 1 (N / p), (1 + g p) / ((p : ℝ) - 1) * (cw k' * pprod g k') :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ k' ∈ Finset.Icc 1 N, (1 + g p) / ((p : ℝ) - 1) * (cw k' * pprod g k') :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (Nat.div_le_self N p))
          (fun k' _ _ => mul_nonneg hc0 (hnn k'))

end SQ

theorem sum_sqfree_C1 : ∃ A : ℝ, 0 ≤ A ∧ ∀ G : ℝ → ℝ, ContDiff ℝ 1 G → ∀ V : ℝ, 0 ≤ V →
    |∑ k ∈ Finset.Icc 1 ⌊Real.exp V⌋₊, (μ k : ℝ) ^ 2 / φ k * G (Real.log k)
        - ∫ s in (0 : ℝ)..V, G s|
      ≤ A * (|G V| + ∫ s in (0 : ℝ)..V, |deriv G s|) := by
  obtain ⟨A, hA0, hA, -⟩ := SQ.sum_cw_le
  refine ⟨A, hA0, fun G hG V hV => ?_⟩
  have hG'c : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hGd : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hX1 : (1 : ℝ) ≤ Real.exp V := Real.one_le_exp hV
  have hlogX : Real.log (Real.exp V) = V := Real.log_exp V
  set X := Real.exp V with hXdef
  have hXpos : 0 < X := by linarith

  set f : ℝ → ℝ := fun t => G (Real.log t) with hf
  set f' : ℝ → ℝ := fun t => deriv G (Real.log t) * t⁻¹ with hf'
  have hfd : ∀ t : ℝ, 0 < t → HasDerivAt f (f' t) t := by
    intro t ht
    exact (hGd (Real.log t)).hasDerivAt.comp t (Real.hasDerivAt_log ht.ne')
  have hderiv : ∀ t : ℝ, 0 < t → deriv f t = f' t := fun t ht => (hfd t ht).deriv
  have hlogc : ContinuousOn Real.log (Set.Icc 1 X) :=
    Real.continuousOn_log.mono (fun t ht => by
      have : (0 : ℝ) < t := by linarith [ht.1]
      exact this.ne')
  have hinvc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc 1 X) :=
    continuousOn_inv₀.mono (fun t ht => by
      have : (0 : ℝ) < t := by linarith [ht.1]
      exact this.ne')
  have hf'cont : ContinuousOn f' (Set.Icc 1 X) := (hG'c.comp_continuousOn hlogc).mul hinvc
  have hf_diff : ∀ t ∈ Set.Icc 1 X, DifferentiableAt ℝ f t :=
    fun t ht => (hfd t (by linarith [ht.1])).differentiableAt
  have hderiv_Icc : ∀ t ∈ Set.Icc 1 X, deriv f t = f' t :=
    fun t ht => hderiv t (by linarith [ht.1])
  have hf_int : IntegrableOn (deriv f) (Set.Icc 1 X) :=
    hf'cont.integrableOn_Icc.congr_fun (fun t ht => (hderiv_Icc t ht).symm) measurableSet_Icc

  have abel := sum_mul_eq_sub_integral_mul₀ SQ.cw SQ.cw_zero X hf_diff hf_int
  have hfX : f X = G V := by
    simp only [hf]
    rw [hlogX]
  have hsumeq : ∑ k ∈ Finset.Icc 1 ⌊X⌋₊, (μ k : ℝ) ^ 2 / φ k * G (Real.log k)
      = ∑ k ∈ Finset.Icc 0 ⌊X⌋₊, f k * SQ.cw k := by
    rw [SQ.sum_Icc_zero _ (fun k : ℕ => f k * SQ.cw k) (by simp [SQ.cw_zero])]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _

  set S : ℝ → ℝ := fun t => ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, SQ.cw k with hS
  have hSE : ∀ t : ℝ, 1 ≤ t → |S t - Real.log t| ≤ A := by
    intro t ht
    simp only [hS]
    rw [SQ.sum_Icc_zero _ _ SQ.cw_zero]
    exact hA t ht
  have h_int_S : IntegrableOn (fun t => deriv f t * S t) (Set.Ioc 1 X) :=
    (integrableOn_mul_sum_Icc SQ.cw zero_le_one hf_int).mono_set Set.Ioc_subset_Icc_self
  have h_int_main : IntegrableOn (fun t => deriv f t * Real.log t) (Set.Ioc 1 X) := by
    have hc : ContinuousOn (fun t => f' t * Real.log t) (Set.Icc 1 X) := hf'cont.mul hlogc
    refine (hc.integrableOn_Icc.congr_fun (fun t ht => ?_) measurableSet_Icc).mono_set
      Set.Ioc_subset_Icc_self
    show f' t * Real.log t = deriv f t * Real.log t
    rw [hderiv_Icc t ht]
  have hsplit : ∫ t in Set.Ioc 1 X, deriv f t * S t
      = (∫ t in Set.Ioc 1 X, deriv f t * Real.log t)
        + ∫ t in Set.Ioc 1 X, deriv f t * (S t - Real.log t) := by
    have h := integral_sub h_int_S h_int_main
    have h2 : ∫ t in Set.Ioc 1 X, deriv f t * (S t - Real.log t)
        = ∫ t in Set.Ioc 1 X, (deriv f t * S t - deriv f t * Real.log t) := by
      congr 1
      ext t
      ring
    rw [h2, h]
    ring

  have hcv : ∀ g : ℝ → ℝ, Continuous g →
      ∫ t in (1 : ℝ)..X, (g ∘ Real.log) t * t⁻¹ = ∫ s in (0 : ℝ)..V, g s := by
    intro g hg
    have h := intervalIntegral.integral_comp_mul_deriv (a := 1) (b := X)
      (f := Real.log) (f' := fun t => t⁻¹) (g := g)
      (fun t ht => by
        rw [Set.uIcc_of_le hX1] at ht
        exact Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0))
      (by
        rw [Set.uIcc_of_le hX1]
        exact hinvc)
      hg
    rw [h, Real.log_one, hlogX]
  have hmain : ∫ t in Set.Ioc 1 X, deriv f t * Real.log t
      = ∫ s in (0 : ℝ)..V, s * deriv G s := by
    rw [← hcv (fun s => s * deriv G s) (continuous_id.mul hG'c),
      ← intervalIntegral.integral_of_le hX1]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le hX1] at ht
    simp only [Function.comp]
    rw [hderiv_Icc t ht]
    simp only [hf']
    ring

  have hparts : ∫ s in (0 : ℝ)..V, s * deriv G s = V * G V - ∫ s in (0 : ℝ)..V, G s := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := V)
      (u := fun s : ℝ => s) (v := G) (u' := fun _ : ℝ => (1 : ℝ)) (v' := deriv G)
      (fun x _ => hasDerivAt_id x)
      (fun x _ => (hGd x).hasDerivAt)
      (continuous_const.intervalIntegrable _ _)
      (hG'c.intervalIntegrable _ _)
    rw [h]
    simp only [one_mul, zero_mul, sub_zero]

  have herr : ‖∫ t in Set.Ioc 1 X, deriv f t * (S t - Real.log t)‖
      ≤ A * ∫ s in (0 : ℝ)..V, |deriv G s| := by
    have hbc : ContinuousOn (fun t : ℝ => A * (|deriv G (Real.log t)| * t⁻¹)) (Set.Icc 1 X) :=
      continuousOn_const.mul (((hG'c.abs).comp_continuousOn hlogc).mul hinvc)
    have hbound_int : IntegrableOn (fun t : ℝ => A * (|deriv G (Real.log t)| * t⁻¹))
        (Set.Ioc 1 X) := hbc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc 1 X)),
        ‖deriv f t * (S t - Real.log t)‖ ≤ A * (|deriv G (Real.log t)| * t⁻¹) := by
      refine (ae_restrict_mem measurableSet_Ioc).mono (fun t ht => ?_)
      have ht1 : 1 ≤ t := ht.1.le
      have htpos : 0 < t := by linarith
      rw [hderiv t htpos, norm_mul, Real.norm_eq_abs (S t - Real.log t)]
      simp only [hf', norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos htpos]
      calc |deriv G (Real.log t)| * t⁻¹ * |S t - Real.log t|
          ≤ |deriv G (Real.log t)| * t⁻¹ * A :=
            mul_le_mul_of_nonneg_left (hSE t ht1) (by positivity)
        _ = A * (|deriv G (Real.log t)| * t⁻¹) := by ring
    calc ‖∫ t in Set.Ioc 1 X, deriv f t * (S t - Real.log t)‖
        ≤ ∫ t in Set.Ioc 1 X, A * (|deriv G (Real.log t)| * t⁻¹) :=
          norm_integral_le_of_norm_le hbound_int hae
      _ = A * ∫ s in (0 : ℝ)..V, |deriv G s| := by
          rw [← hcv (fun s => |deriv G s|) hG'c.abs, ← intervalIntegral.integral_of_le hX1,
            intervalIntegral.integral_const_mul]
          rfl

  have hEX := hSE X hX1
  rw [hlogX] at hEX
  rw [hsumeq, abel, hfX, hsplit, hmain, hparts]
  have hid : G V * ∑ k ∈ Finset.Icc 0 ⌊X⌋₊, SQ.cw k
        - ((V * G V - ∫ s in (0 : ℝ)..V, G s)
          + ∫ t in Set.Ioc 1 X, deriv f t * (S t - Real.log t))
        - ∫ s in (0 : ℝ)..V, G s
      = G V * (S X - V) - ∫ t in Set.Ioc 1 X, deriv f t * (S t - Real.log t) := by
    simp only [hS]
    ring
  rw [hid]
  calc |G V * (S X - V) - ∫ t in Set.Ioc 1 X, deriv f t * (S t - Real.log t)|
      ≤ |G V * (S X - V)| + |∫ t in Set.Ioc 1 X, deriv f t * (S t - Real.log t)| := abs_sub _ _
    _ ≤ |G V| * A + A * ∫ s in (0 : ℝ)..V, |deriv G s| := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hEX (abs_nonneg _)) herr
    _ = A * (|G V| + ∫ s in (0 : ℝ)..V, |deriv G s|) := by ring

theorem sum_sqfree_coprime_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ (d : ℕ) (z : ℝ), 1 ≤ z →
    ∑ k ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun k => Nat.Coprime k d), (μ k : ℝ) ^ 2 / φ k
      ≤ A * (1 + Real.log z) := by
  obtain ⟨A, hA0, hA, -⟩ := SQ.sum_cw_le
  refine ⟨1 + A, by positivity, fun d z hz => ?_⟩
  have hlog : 0 ≤ Real.log z := Real.log_nonneg hz
  have h1 := (abs_le.mp (hA z hz)).2
  have h2 : ∑ k ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun k => Nat.Coprime k d), (μ k : ℝ) ^ 2 / φ k
      ≤ ∑ k ∈ Finset.Icc 1 ⌊z⌋₊, SQ.cw k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun k _ _ => SQ.cw_nonneg k)
  nlinarith [mul_nonneg hA0 hlog]

theorem sum_sqfree_tame (a : ℝ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ g : ℕ → ℝ, TameWt a g → ∀ x : ℝ, 1 ≤ x →
    ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (μ k : ℝ) ^ 2 / φ k * pprod g k ≤ A * (1 + Real.log x) := by
  obtain ⟨A₀, hA₀, -, hA₀N⟩ := SQ.sum_cw_le
  refine ⟨Real.exp (6 * a) * (1 + A₀), by positivity, fun g hg x hx => ?_⟩
  have hg0 : ∀ p : ℕ, p.Prime → 0 ≤ g p := fun p hp => (hg p hp).1
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogN : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := by
    rcases Nat.eq_zero_or_pos ⌊x⌋₊ with h0 | hpos
    · rw [h0]
      simpa using hlogx
    · exact Real.log_le_log (by exact_mod_cast hpos) (Nat.floor_le hx0.le)
  have hD := (sum_sqfree_prod_div_le hg ⌊x⌋₊).2
  have hGnn : ∀ d : ℕ, 0 ≤ (μ d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, g p) / φ d := by
    intro d
    have h1 : 0 ≤ ∏ p ∈ d.primeFactors, g p :=
      Finset.prod_nonneg fun p hp => hg0 p (Nat.prime_of_mem_primeFactors hp)
    exact div_nonneg (mul_nonneg (sq_nonneg _) h1) (Nat.cast_nonneg _)
  have hexp := Real.exp_pos (6 * a)
  calc ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (μ k : ℝ) ^ 2 / φ k * pprod g k
      ≤ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ k.divisors,
          (μ d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, g p) / φ d * SQ.cw (k / d) :=
        Finset.sum_le_sum fun k _ => SQ.cw_mul_pprod_le g hg0 k
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ∑ e ∈ Finset.Icc 1 ⌊x⌋₊,
          (μ d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, g p) / φ d * SQ.cw e :=
        SQ.sum_Icc_sum_divisors_le ⌊x⌋₊
          (fun d e => (μ d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, g p) / φ d * SQ.cw e)
          (fun d e => mul_nonneg (hGnn d) (SQ.cw_nonneg e))
    _ = (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (μ d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, g p) / φ d)
          * ∑ e ∈ Finset.Icc 1 ⌊x⌋₊, SQ.cw e := by
        rw [Finset.sum_mul_sum]
    _ ≤ Real.exp (6 * a) * (A₀ + Real.log x) :=
        mul_le_mul hD (by linarith [hA₀N ⌊x⌋₊])
          (Finset.sum_nonneg fun e _ => SQ.cw_nonneg e) hexp.le
    _ ≤ Real.exp (6 * a) * (1 + A₀) * (1 + Real.log x) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hexp.le
        nlinarith [mul_nonneg hA₀ hlogx]

theorem sum_sqfree_tame_additive (a : ℝ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ g : ℕ → ℝ, TameWt a g →
    ∀ f : ℕ → ℝ, (∀ p : ℕ, 0 ≤ f p) → ∀ x : ℝ, 1 ≤ x →
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (μ k : ℝ) ^ 2 / φ k * pprod g k * ∑ p ∈ k.primeFactors, f p
        ≤ A * (1 + Real.log x) * ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f p / p := by
  obtain ⟨A₁, hA₁, hA₁'⟩ := sum_sqfree_tame a
  refine ⟨2 * (1 + |a|) * A₁, by positivity, fun g hg f hf x hx => ?_⟩
  have hg0 : ∀ p : ℕ, p.Prime → 0 ≤ g p := fun p hp => (hg p hp).1
  have hS : ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, SQ.cw k * pprod g k ≤ A₁ * (1 + Real.log x) :=
    hA₁' g hg x hx
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx

  have hcomm : ∀ (k p : ℕ), k ∈ Finset.Icc 1 ⌊x⌋₊ ∧ p ∈ k.primeFactors ↔
      k ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun k => p ∣ k)
        ∧ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := by
    intro k p
    simp only [Finset.mem_Icc, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hk1, hkN⟩, hp, hpk, -⟩
      exact ⟨⟨⟨hk1, hkN⟩, hpk⟩, ⟨hp.pos, (Nat.le_of_dvd hk1 hpk).trans hkN⟩, hp⟩
    · rintro ⟨⟨⟨hk1, hkN⟩, hpk⟩, -, hp⟩
      exact ⟨⟨hk1, hkN⟩, hp, hpk, by omega⟩
  calc ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (μ k : ℝ) ^ 2 / φ k * pprod g k * ∑ p ∈ k.primeFactors, f p
      = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ∑ p ∈ k.primeFactors, SQ.cw k * pprod g k * f p := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        rfl
    _ = ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
          ∑ k ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun k => p ∣ k), SQ.cw k * pprod g k * f p :=
        Finset.sum_comm' hcomm
    _ ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
          2 * (1 + |a|) * A₁ * (1 + Real.log x) * (f p / p) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        rw [← Finset.sum_mul]
        have h1 := SQ.sum_dvd_prime_le hg0 hpp ⌊x⌋₊
        have hgp0 := hg0 p hpp
        have hsq : 1 ≤ Real.sqrt p := by
          rw [Real.one_le_sqrt]
          linarith
        have hga : g p ≤ |a| := by
          calc g p ≤ a / Real.sqrt p := (hg p hpp).2
            _ ≤ |a| / Real.sqrt p :=
                div_le_div_of_nonneg_right (le_abs_self a) (Real.sqrt_nonneg _)
            _ ≤ |a| := div_le_self (abs_nonneg a) hsq
        have h2 : (1 + g p) / ((p : ℝ) - 1) ≤ 2 * (1 + |a|) / p := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_nonneg (sub_nonneg.mpr hga) (by linarith : (0 : ℝ) ≤ p),
            mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + |a|) (by linarith : (0 : ℝ) ≤ (p : ℝ) - 2)]
        have hsum0 : 0 ≤ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, SQ.cw k * pprod g k :=
          Finset.sum_nonneg fun k _ => mul_nonneg (SQ.cw_nonneg k) (pprod_nonneg hg0 k)
        calc (∑ k ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun k => p ∣ k), SQ.cw k * pprod g k) * f p
            ≤ ((1 + g p) / ((p : ℝ) - 1) * ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, SQ.cw k * pprod g k) * f p :=
              mul_le_mul_of_nonneg_right h1 (hf p)
          _ ≤ (2 * (1 + |a|) / p * (A₁ * (1 + Real.log x))) * f p := by
              apply mul_le_mul_of_nonneg_right _ (hf p)
              exact mul_le_mul h2 hS hsum0 (by positivity)
          _ = 2 * (1 + |a|) * A₁ * (1 + Real.log x) * (f p / p) := by ring
    _ = 2 * (1 + |a|) * A₁ * (1 + Real.log x)
          * ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f p / p := by
        rw [Finset.mul_sum]

end BHB.MT
end
end Src_BHB_MainT1_CommonSqfree

section Src_BHB_MainT1_SumK

open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MT

namespace SK

theorem log_eq_sum_primeFactors {e : ℕ} (he : Squarefree e) :
    Real.log e = ∑ p ∈ e.primeFactors, Real.log p := by
  have h2 : ((∏ p ∈ e.primeFactors, p : ℕ) : ℝ) = (e : ℝ) := by
    exact_mod_cast Nat.prod_primeFactors_of_squarefree he
  have h3 : Real.log ((∏ p ∈ e.primeFactors, p : ℕ) : ℝ) = ∑ p ∈ e.primeFactors, Real.log p := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [← h3, h2]

theorem sum_divisors_filter_dvd_le (k p : ℕ) :
    ∑ e ∈ k.divisors.filter (fun e => p ∣ e), 1 / (e : ℝ)
      ≤ 1 / (p : ℝ) * ∑ e ∈ k.divisors, 1 / (e : ℝ) := by
  have hinj : Set.InjOn (fun e : ℕ => e / p) (k.divisors.filter (fun e => p ∣ e) : Finset ℕ) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    have hab' : a / p = b / p := hab
    calc a = a / p * p := (Nat.div_mul_cancel ha').symm
      _ = b / p * p := by rw [hab']
      _ = b := Nat.div_mul_cancel hb'
  have himg : (k.divisors.filter (fun e => p ∣ e)).image (fun e => e / p) ⊆ k.divisors := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
    have he1 := Finset.mem_filter.mp he
    have hd := Nat.mem_divisors.mp he1.1
    exact Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd he1.2).trans hd.1, hd.2⟩
  have hterm : ∀ e ∈ k.divisors.filter (fun e => p ∣ e),
      1 / (e : ℝ) = 1 / (p : ℝ) * (1 / ((e / p : ℕ) : ℝ)) := by
    intro e he
    have hpe := (Finset.mem_filter.mp he).2
    have hcast : (e : ℝ) = (p : ℝ) * ((e / p : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hpe]
    rw [one_div_mul_one_div, ← hcast]
  calc ∑ e ∈ k.divisors.filter (fun e => p ∣ e), 1 / (e : ℝ)
      = ∑ e ∈ k.divisors.filter (fun e => p ∣ e), 1 / (p : ℝ) * (1 / ((e / p : ℕ) : ℝ)) :=
        Finset.sum_congr rfl hterm
    _ = 1 / (p : ℝ)
          * ∑ e' ∈ (k.divisors.filter (fun e => p ∣ e)).image (fun e => e / p), 1 / (e' : ℝ) := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ 1 / (p : ℝ) * ∑ e ∈ k.divisors, 1 / (e : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg himg
        intro i _ _
        positivity

theorem log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.sqrt (Real.sqrt x) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)
  have h1 : t ^ 2 = Real.sqrt x := by
    rw [ht]
    exact Real.sq_sqrt (Real.sqrt_nonneg x)
  have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have h3 : t ^ 4 = x := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = x := by rw [h1, h2]
  have h4 : Real.log x = 4 * Real.log t := by
    rw [← h3, Real.log_pow]
    norm_num
  have h5 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
  rw [h4, ← h1]
  nlinarith [sq_nonneg (t - 2)]

def Wder (L₀ ly v : ℝ) : ℝ :=
  -v * dPpoly (1 - v / ly) / ly + (L₀ ^ 2 - v ^ 2) / 2 / ly ^ 2 + 3 * Ppoly (1 - v / ly)
    - (L₀ + 2 * v) * dPpoly (1 - v / ly) / ly

theorem hasDerivAt_Wmain (L₀ : ℝ) {ly : ℝ} (hly : ly ≠ 0) (v : ℝ) :
    HasDerivAt (Wmain L₀ ly) (Wder L₀ ly v) v := by
  have hx : HasDerivAt (fun v : ℝ => 1 - v / ly) (-(1 / ly)) v := by
    have h := ((hasDerivAt_id' v).div_const ly).const_sub 1
    exact h.congr_deriv (by ring)
  have hdP : HasDerivAt (fun v : ℝ => dPpoly (1 - v / ly)) (-1 * -(1 / ly)) v := by
    have := (hasDerivAt_dPpoly (1 - v / ly)).comp v hx
    exact this
  have hP : HasDerivAt (fun v : ℝ => Ppoly (1 - v / ly)) (dPpoly (1 - v / ly) * -(1 / ly)) v := by
    have := (hasDerivAt_Ppoly (1 - v / ly)).comp v hx
    exact this
  have hPP : HasDerivAt (fun v : ℝ => PPpoly (1 - v / ly)) (Ppoly (1 - v / ly) * -(1 / ly)) v := by
    have := (hasDerivAt_PPpoly (1 - v / ly)).comp v hx
    exact this
  have hsq : HasDerivAt (fun v : ℝ => v ^ 2) ((2 : ℕ) * v ^ (2 - 1) * 1) v :=
    (hasDerivAt_id' v).pow 2
  have hA : HasDerivAt (fun v : ℝ => (1 / (2 * ly) : ℝ) * (L₀ ^ 2 - v ^ 2))
      ((1 / (2 * ly) : ℝ) * (0 - (2 : ℕ) * v ^ (2 - 1) * 1)) v :=
    ((hasDerivAt_const v (L₀ ^ 2)).fun_sub hsq).const_mul _
  have hB : HasDerivAt (fun v : ℝ => L₀ + 2 * v) (2 * 1) v :=
    ((hasDerivAt_id' v).const_mul 2).const_add L₀
  have h := ((hA.fun_mul hdP).fun_add (hB.fun_mul hP)).fun_sub (hPP.const_mul ly)
  have e : Wmain L₀ ly = fun v : ℝ =>
      (1 / (2 * ly) : ℝ) * (L₀ ^ 2 - v ^ 2) * dPpoly (1 - v / ly)
        + (L₀ + 2 * v) * Ppoly (1 - v / ly) - ly * PPpoly (1 - v / ly) := by
    funext v
    unfold Wmain
    field_simp
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold Wder
  field_simp
  ring

theorem Wmain_Wder_abs_le {θ L L₀ v : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hL : 1 / θ ≤ L)
    (hL0 : 0 ≤ L₀) (hL0L : L₀ ≤ L) (hv0 : 0 ≤ v) (hv1 : v ≤ θ * L) :
    |Wmain L₀ (θ * L) v| ≤ (10 + 10 / θ + 1 / θ ^ 2) * L ∧
      |Wder L₀ (θ * L) v| ≤ 10 + 10 / θ + 1 / θ ^ 2 := by
  have hr0 : 0 < 1 / θ := by positivity
  have hLpos : 0 < L := lt_of_lt_of_le hr0 hL
  obtain ⟨ly, hly⟩ : ∃ ly : ℝ, ly = θ * L := ⟨_, rfl⟩
  rw [← hly] at hv1 ⊢
  have hly0 : 0 < ly := by rw [hly]; positivity
  have hlyL : ly ≤ L := by rw [hly]; nlinarith
  have hvL : v ≤ L := le_trans hv1 hlyL

  have hq0 : 0 ≤ v / ly := div_nonneg hv0 hly0.le
  have hq1 : v / ly ≤ 1 := (div_le_one hly0).mpr hv1
  obtain ⟨hP0, hP1⟩ := Ppoly_mem (sub_nonneg.mpr hq1) (by linarith : 1 - v / ly ≤ 1)
  obtain ⟨hD0, hD1⟩ := dPpoly_mem (sub_nonneg.mpr hq1) (by linarith : 1 - v / ly ≤ 1)
  obtain ⟨hQ0, hQ1⟩ := PPpoly_mem (sub_nonneg.mpr hq1) (by linarith : 1 - v / ly ≤ 1)

  have hLly : L / ly = 1 / θ := by
    rw [hly]
    field_simp
  have hLly2 : L ^ 2 / ly ^ 2 = 1 / θ ^ 2 := by
    rw [hly]
    field_simp
  have hL0ly : L₀ / ly ≤ 1 / θ := by
    rw [← hLly]
    exact div_le_div_of_nonneg_right hL0L hly0.le
  have hL0ly0 : 0 ≤ L₀ / ly := div_nonneg hL0 hly0.le

  have ha : |(L₀ ^ 2 - v ^ 2) / 2| ≤ L ^ 2 / 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hD : |dPpoly (1 - v / ly)| ≤ 3 / 2 := by
    rw [abs_of_nonneg hD0]
    exact hD1
  constructor
  ·
    have e : Wmain L₀ ly v = (L₀ ^ 2 - v ^ 2) / 2 * dPpoly (1 - v / ly) / ly
        + (L₀ + 2 * v) * Ppoly (1 - v / ly) - ly * PPpoly (1 - v / ly) := by
      unfold Wmain
      ring
    have t1 : |(L₀ ^ 2 - v ^ 2) / 2 * dPpoly (1 - v / ly) / ly| ≤ 3 / 4 * (1 / θ) * L := by
      rw [abs_div, abs_mul, abs_of_pos hly0]
      calc |(L₀ ^ 2 - v ^ 2) / 2| * |dPpoly (1 - v / ly)| / ly
          ≤ L ^ 2 / 2 * (3 / 2) / ly := by
            apply div_le_div_of_nonneg_right _ hly0.le
            exact mul_le_mul ha hD (abs_nonneg _) (by positivity)
        _ = 3 / 4 * (L / ly) * L := by ring
        _ = 3 / 4 * (1 / θ) * L := by rw [hLly]
    have t2a : 0 ≤ (L₀ + 2 * v) * Ppoly (1 - v / ly) := mul_nonneg (by linarith) hP0
    have t2b : (L₀ + 2 * v) * Ppoly (1 - v / ly) ≤ 3 * L := by
      calc (L₀ + 2 * v) * Ppoly (1 - v / ly) ≤ (3 * L) * 1 :=
            mul_le_mul (by linarith) hP1 hP0 (by linarith)
        _ = 3 * L := by ring
    have t3a : 0 ≤ ly * PPpoly (1 - v / ly) := mul_nonneg hly0.le hQ0
    have t3b : ly * PPpoly (1 - v / ly) ≤ L := by
      calc ly * PPpoly (1 - v / ly) ≤ L * 1 := mul_le_mul hlyL hQ1 hQ0 hLpos.le
        _ = L := by ring
    have hC : 3 / 4 * (1 / θ) * L + 3 * L + L ≤ (10 + 10 / θ + 1 / θ ^ 2) * L := by
      have h1 : 0 ≤ 1 / θ ^ 2 := by positivity
      have h2 : 3 / 4 * (1 / θ) + 3 + 1 ≤ 10 + 10 / θ + 1 / θ ^ 2 := by
        have : 10 / θ = 10 * (1 / θ) := by ring
        rw [this]
        linarith
      calc 3 / 4 * (1 / θ) * L + 3 * L + L = (3 / 4 * (1 / θ) + 3 + 1) * L := by ring
        _ ≤ (10 + 10 / θ + 1 / θ ^ 2) * L := mul_le_mul_of_nonneg_right h2 hLpos.le
    rw [e]
    have t1' := abs_le.mp t1
    rw [abs_le]
    constructor <;> linarith [t1'.1, t1'.2]
  ·
    have e : Wder L₀ ly v = -(v / ly) * dPpoly (1 - v / ly) + (L₀ ^ 2 - v ^ 2) / 2 / ly ^ 2
        + 3 * Ppoly (1 - v / ly) - (L₀ / ly + 2 * (v / ly)) * dPpoly (1 - v / ly) := by
      unfold Wder
      ring
    have t1a : 0 ≤ v / ly * dPpoly (1 - v / ly) := mul_nonneg hq0 hD0
    have t1b : v / ly * dPpoly (1 - v / ly) ≤ 3 / 2 := by
      calc v / ly * dPpoly (1 - v / ly) ≤ 1 * (3 / 2) := mul_le_mul hq1 hD1 hD0 zero_le_one
        _ = 3 / 2 := by ring
    have t2 : |(L₀ ^ 2 - v ^ 2) / 2 / ly ^ 2| ≤ 1 / 2 * (1 / θ ^ 2) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ly ^ 2)]
      calc |(L₀ ^ 2 - v ^ 2) / 2| / ly ^ 2 ≤ L ^ 2 / 2 / ly ^ 2 :=
            div_le_div_of_nonneg_right ha (by positivity)
        _ = 1 / 2 * (L ^ 2 / ly ^ 2) := by ring
        _ = 1 / 2 * (1 / θ ^ 2) := by rw [hLly2]
    have t4a : 0 ≤ (L₀ / ly + 2 * (v / ly)) * dPpoly (1 - v / ly) :=
      mul_nonneg (by linarith) hD0
    have t4b : (L₀ / ly + 2 * (v / ly)) * dPpoly (1 - v / ly) ≤ (1 / θ + 2) * (3 / 2) :=
      mul_le_mul (by linarith) hD1 hD0 (by linarith)
    have h1 : 0 ≤ 1 / θ ^ 2 := by positivity
    have h10 : 10 / θ = 10 * (1 / θ) := by ring
    rw [e, h10]
    have t2' := abs_le.mp t2
    rw [abs_le]
    constructor <;> linarith [t2'.1, t2'.2]

end SK

theorem s1_le {k : ℕ} (hk : Squarefree k) :
    s1 k ≤ (∑ e ∈ k.divisors, 1 / (e : ℝ)) * (1 + ∑ p ∈ k.primeFactors, Real.log p / p) := by
  unfold s1
  have h1 : ∀ e ∈ k.divisors, (1 + Real.log e) / (e : ℝ)
      = 1 / (e : ℝ) + ∑ p ∈ e.primeFactors, Real.log p * (1 / (e : ℝ)) := by
    intro e he
    rw [SK.log_eq_sum_primeFactors (hk.squarefree_of_dvd (Nat.dvd_of_mem_divisors he)),
      ← Finset.sum_mul]
    ring
  have h2 : ∑ e ∈ k.divisors, ∑ p ∈ e.primeFactors, Real.log p * (1 / (e : ℝ))
      = ∑ p ∈ k.primeFactors, ∑ e ∈ k.divisors.filter (fun e => p ∣ e),
          Real.log p * (1 / (e : ℝ)) := by
    apply Finset.sum_comm'
    intro e p
    simp only [Nat.mem_divisors, Nat.mem_primeFactors, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hek, hk0⟩, hp, hpe, -⟩
      exact ⟨⟨⟨hek, hk0⟩, hpe⟩, hp, hpe.trans hek, hk0⟩
    · rintro ⟨⟨⟨hek, hk0⟩, hpe⟩, hp, -, -⟩
      refine ⟨⟨hek, hk0⟩, hp, hpe, ?_⟩
      rintro rfl
      exact hk0 (Nat.eq_zero_of_zero_dvd hek)
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, h2, mul_add, mul_one, Finset.mul_sum]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro p _
  rw [← Finset.mul_sum]
  calc Real.log p * ∑ e ∈ k.divisors.filter (fun e => p ∣ e), 1 / (e : ℝ)
      ≤ Real.log p * (1 / (p : ℝ) * ∑ e ∈ k.divisors, 1 / (e : ℝ)) :=
        mul_le_mul_of_nonneg_left (SK.sum_divisors_filter_dvd_le k p) (Real.log_natCast_nonneg p)
    _ = (∑ e ∈ k.divisors, 1 / (e : ℝ)) * (Real.log p / p) := by ring

theorem sum_primes_log_div_sq_le (N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / p / p ≤ 3 := by
  refine le_trans (Finset.sum_le_sum ?_) (sum_primes_inv_mul_sqrt_le N)
  intro p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have h := SK.log_le_sqrt hp0
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc Real.log p * ((p : ℝ) * Real.sqrt p) ≤ Real.sqrt p * ((p : ℝ) * Real.sqrt p) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = (p : ℝ) * (Real.sqrt p * Real.sqrt p) := by ring
    _ = 1 * ((p : ℝ) * p) := by rw [Real.mul_self_sqrt hp0.le, one_mul]

theorem exists_tame_rho : ∃ (a : ℝ) (g : ℕ → ℝ), TameWt a g ∧ ∀ k : ℕ, Squarefree k →
    (k : ℝ) / φ k * mobiusF (1 / 32) k * (∑ e ∈ k.divisors, 1 / (e : ℝ)) = pprod g k := by
  have t2 := (tameWt_div_totient.add_mul tameWt_mobiusF).add_mul tameWt_inv
  refine ⟨_, _, t2, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk.ne_zero
  rw [div_totient_eq_pprod hk1, mobiusF_eq_pprod, sum_divisors_inv_eq_pprod hk, pprod_mul_pprod,
    pprod_mul_pprod]

theorem exists_tame_rho' : ∃ (a : ℝ) (g : ℕ → ℝ), TameWt a g ∧ ∀ k : ℕ, 1 ≤ k →
    ((k : ℝ) / φ k) ^ 2 * mobiusF (1 / 32) k = pprod g k := by
  have t2 := (tameWt_div_totient.add_mul tameWt_div_totient).add_mul tameWt_mobiusF
  refine ⟨_, _, t2, fun k hk => ?_⟩
  rw [pow_two, div_totient_eq_pprod hk, mobiusF_eq_pprod, pprod_mul_pprod, pprod_mul_pprod]

theorem sum_rho_s1 : ∃ A : ℝ, ∀ x : ℝ, 1 ≤ x →
    ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (μ k : ℝ) ^ 2 / φ k * ((k : ℝ) / φ k * mobiusF (1 / 32) k * s1 k)
      ≤ A * (1 + Real.log x) := by
  obtain ⟨a, g, hg, hgk⟩ := exists_tame_rho
  obtain ⟨A₁, hA₁, h1⟩ := sum_sqfree_tame a
  obtain ⟨A₂, hA₂, h2⟩ := sum_sqfree_tame_additive a
  refine ⟨A₁ + A₂ * 3, fun x hx => ?_⟩
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hf : ∀ p : ℕ, 0 ≤ Real.log p / p := fun p =>
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have a1 := h1 g hg x hx
  have a2 := h2 g hg (fun p => Real.log p / p) hf x hx
  have a3 := sum_primes_log_div_sq_le ⌊x⌋₊
  have term : ∀ k ∈ Finset.Icc 1 ⌊x⌋₊,
      (μ k : ℝ) ^ 2 / φ k * ((k : ℝ) / φ k * mobiusF (1 / 32) k * s1 k)
      ≤ (μ k : ℝ) ^ 2 / φ k * pprod g k
        + (μ k : ℝ) ^ 2 / φ k * pprod g k * ∑ p ∈ k.primeFactors, Real.log p / p := by
    intro k _
    by_cases hk : Squarefree k
    · have hs := s1_le hk
      have hw := hgk k hk
      have hc : 0 ≤ (μ k : ℝ) ^ 2 / φ k := by positivity
      have hd : 0 ≤ (k : ℝ) / φ k * mobiusF (1 / 32) k :=
        mul_nonneg (by positivity) (mobiusF_pos (by norm_num) k).le
      calc (μ k : ℝ) ^ 2 / φ k * ((k : ℝ) / φ k * mobiusF (1 / 32) k * s1 k)
          ≤ (μ k : ℝ) ^ 2 / φ k * ((k : ℝ) / φ k * mobiusF (1 / 32) k *
              ((∑ e ∈ k.divisors, 1 / (e : ℝ))
                * (1 + ∑ p ∈ k.primeFactors, Real.log p / p))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hd) hc
        _ = (μ k : ℝ) ^ 2 / φ k * pprod g k
              + (μ k : ℝ) ^ 2 / φ k * pprod g k * ∑ p ∈ k.primeFactors, Real.log p / p := by
            rw [← hw]
            ring
    · have h0 : (μ k : ℝ) = 0 := by
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hk]
        simp
      rw [h0]
      simp
  calc ∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
        (μ k : ℝ) ^ 2 / φ k * ((k : ℝ) / φ k * mobiusF (1 / 32) k * s1 k)
      ≤ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ((μ k : ℝ) ^ 2 / φ k * pprod g k
        + (μ k : ℝ) ^ 2 / φ k * pprod g k * ∑ p ∈ k.primeFactors, Real.log p / p) :=
        Finset.sum_le_sum term
    _ = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (μ k : ℝ) ^ 2 / φ k * pprod g k
        + ∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
            (μ k : ℝ) ^ 2 / φ k * pprod g k * ∑ p ∈ k.primeFactors, Real.log p / p :=
        Finset.sum_add_distrib
    _ ≤ A₁ * (1 + Real.log x) + A₂ * (1 + Real.log x) * 3 := by
        refine add_le_add a1 (le_trans a2 ?_)
        exact mul_le_mul_of_nonneg_left a3 (mul_nonneg hA₂ (by linarith))
    _ = (A₁ + A₂ * 3) * (1 + Real.log x) := by ring

theorem sum_rho_rpow : ∃ A : ℝ, ∀ x : ℝ, 1 ≤ x →
    ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (μ k : ℝ) ^ 2 / φ k
        * ((k : ℝ) / φ k * mobiusF (1 / 32) k * ((k : ℝ) / x) ^ (1 / 32 : ℝ)) ≤ A := by
  obtain ⟨a, g, hg, hgk⟩ := exists_tame_rho'
  obtain ⟨A, hA⟩ := sum_sqfree_tame_rpow a (δ := 1 / 32) (by norm_num) (by norm_num)
  refine ⟨A, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hxp : 0 < x ^ (1 / 32 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have term : ∀ k ∈ Finset.Icc 1 ⌊x⌋₊,
      (μ k : ℝ) ^ 2 / φ k * ((k : ℝ) / φ k * mobiusF (1 / 32) k * ((k : ℝ) / x) ^ (1 / 32 : ℝ))
      = (x ^ (1 / 32 : ℝ))⁻¹
          * ((μ k : ℝ) ^ 2 * pprod g k * (k : ℝ) ^ ((1 / 32 : ℝ) - 1)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hφ : (0 : ℝ) < φ k := by exact_mod_cast Nat.totient_pos.mpr hk1
    rw [← hgk k hk1, Real.div_rpow hk0.le hx0.le, Real.rpow_sub_one hk0.ne']
    field_simp
  rw [Finset.sum_congr rfl term, ← Finset.mul_sum]
  calc (x ^ (1 / 32 : ℝ))⁻¹
        * ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (μ k : ℝ) ^ 2 * pprod g k * (k : ℝ) ^ ((1 / 32 : ℝ) - 1)
      ≤ (x ^ (1 / 32 : ℝ))⁻¹ * (A * x ^ (1 / 32 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hA g hg x hx) (inv_nonneg.mpr hxp.le)
    _ = A := by field_simp

theorem sum_rho_le {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * rho θ T k ≤ C * Real.log T := by
  obtain ⟨A₁, h1⟩ := sum_rho_s1
  obtain ⟨A₂, h2⟩ := sum_rho_rpow
  refine ⟨2 * |A₁| + |A₂|, Real.exp 1, fun T hT => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hTone : 1 ≤ T := le_trans (Real.one_le_exp zero_le_one) hT
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hT
  have hy1 : 1 ≤ ymol θ T := Real.one_le_rpow hTone hθ.le
  have hly0 : 0 ≤ Real.log (ymol θ T) := Real.log_nonneg hy1
  have hly : Real.log (ymol θ T) ≤ Real.log T := by
    rw [log_ymol hT0]
    nlinarith
  have e : ∀ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * rho θ T k
      = (μ k : ℝ) ^ 2 / φ k * ((k : ℝ) / φ k * mobiusF (1 / 32) k * s1 k)
        + Real.log T * ((μ k : ℝ) ^ 2 / φ k
            * ((k : ℝ) / φ k * mobiusF (1 / 32) k * ((k : ℝ) / ymol θ T) ^ (1 / 32 : ℝ))) := by
    intro k _
    unfold rho
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum]
  have a := h1 (ymol θ T) hy1
  have b := h2 (ymol θ T) hy1
  unfold Krange
  have a' : A₁ * (1 + Real.log (ymol θ T)) ≤ |A₁| * (2 * Real.log T) := by
    calc A₁ * (1 + Real.log (ymol θ T)) ≤ |A₁| * (1 + Real.log (ymol θ T)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ |A₁| * (2 * Real.log T) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have b' : Real.log T * A₂ ≤ Real.log T * |A₂| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
  have b'' := mul_le_mul_of_nonneg_left b (by linarith : (0 : ℝ) ≤ Real.log T)
  calc _ ≤ A₁ * (1 + Real.log (ymol θ T)) + Real.log T * A₂ := add_le_add a b''
    _ ≤ |A₁| * (2 * Real.log T) + Real.log T * |A₂| := add_le_add a' b'
    _ = (2 * |A₁| + |A₂|) * Real.log T := by ring

theorem hasDerivAt_Wprim (L₀ : ℝ) {ly : ℝ} (hly : ly ≠ 0) (v : ℝ) :
    HasDerivAt (Wprim L₀ ly) (Wmain L₀ ly v) v := by
  have hx : HasDerivAt (fun v : ℝ => 1 - v / ly) (-(1 / ly)) v := by
    have h := ((hasDerivAt_id' v).div_const ly).const_sub 1
    exact h.congr_deriv (by ring)
  have hP : HasDerivAt (fun v : ℝ => Ppoly (1 - v / ly)) (dPpoly (1 - v / ly) * -(1 / ly)) v := by
    have := (hasDerivAt_Ppoly (1 - v / ly)).comp v hx
    exact this
  have hPP : HasDerivAt (fun v : ℝ => PPpoly (1 - v / ly)) (Ppoly (1 - v / ly) * -(1 / ly)) v := by
    have := (hasDerivAt_PPpoly (1 - v / ly)).comp v hx
    exact this
  have hsq : HasDerivAt (fun v : ℝ => v ^ 2) ((2 : ℕ) * v ^ (2 - 1) * 1) v :=
    (hasDerivAt_id' v).pow 2
  have hA : HasDerivAt (fun v : ℝ => (-(1 / 2 : ℝ)) * (L₀ ^ 2 - v ^ 2))
      ((-(1 / 2 : ℝ)) * (0 - (2 : ℕ) * v ^ (2 - 1) * 1)) v :=
    ((hasDerivAt_const v (L₀ ^ 2)).fun_sub hsq).const_mul _
  have hB : HasDerivAt (fun v : ℝ => ly * (L₀ + v)) (ly * 1) v :=
    ((hasDerivAt_id' v).const_add L₀).const_mul ly
  have h := (hA.fun_mul hP).fun_sub (hB.fun_mul hPP)
  have e : Wprim L₀ ly = fun v : ℝ =>
      (-(1 / 2 : ℝ)) * (L₀ ^ 2 - v ^ 2) * Ppoly (1 - v / ly)
        - ly * (L₀ + v) * PPpoly (1 - v / ly) := by
    funext v
    unfold Wprim
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold Wmain
  field_simp
  ring

theorem continuous_Wmain (L₀ ly : ℝ) : Continuous (Wmain L₀ ly) := by
  unfold Wmain dPpoly Ppoly PPpoly
  fun_prop

theorem integral_Wmain (L₀ : ℝ) {ly : ℝ} (hly : ly ≠ 0) :
    ∫ v in (0 : ℝ)..ly, Wmain L₀ ly v = L₀ ^ 2 / 2 + ly * L₀ * (7 / 12) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hasDerivAt_Wprim L₀ hly v)
    ((continuous_Wmain L₀ ly).intervalIntegrable _ _)]
  unfold Wprim
  rw [div_self hly, sub_self, zero_div, sub_zero, Ppoly_zero, PPpoly_zero, Ppoly_one, PPpoly_one]
  ring

theorem contDiff_Wmain (L₀ ly : ℝ) : ContDiff ℝ 1 (Wmain L₀ ly) := by
  unfold Wmain dPpoly Ppoly PPpoly
  fun_prop

theorem Wmain_bound {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ∀ v ∈ Set.Icc 0 (Real.log (ymol θ T)),
      |Wmain (L0 T) (Real.log (ymol θ T)) v| ≤ C * Real.log T ∧
      |deriv (Wmain (L0 T) (Real.log (ymol θ T))) v| ≤ C := by
  refine ⟨10 + 10 / θ + 1 / θ ^ 2, max (2 * π) (Real.exp (1 / θ)), fun T hT v hv => ?_⟩
  have hT2 : 2 * π ≤ T := le_trans (le_max_left _ _) hT
  have hTe : Real.exp (1 / θ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hL : 1 / θ ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hTe
  have hLpos : 0 < Real.log T := lt_of_lt_of_le (by positivity) hL
  have h2pi : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hL0 : 0 ≤ L0 T := by
    unfold L0
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hL0L : L0 T ≤ Real.log T := by
    rw [L0_eq hT0]
    linarith
  have hly : Real.log (ymol θ T) = θ * Real.log T := log_ymol hT0 θ
  rw [hly] at hv ⊢
  have hne : θ * Real.log T ≠ 0 := (mul_pos hθ hLpos).ne'
  rw [(SK.hasDerivAt_Wmain (L0 T) hne v).deriv]
  exact SK.Wmain_Wder_abs_le hθ hθ1 hL hL0 hL0L hv.1 hv.2

theorem sum_Wmain {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Wmain (L0 T) (Real.log (ymol θ T)) (Real.log k)
        - (L0 T ^ 2 / 2 + Real.log (ymol θ T) * L0 T * (7 / 12))| ≤ C * Real.log T := by
  obtain ⟨A, hA0, hA⟩ := sum_sqfree_C1
  obtain ⟨C, T₁, hC⟩ := Wmain_bound hθ hθ1
  refine ⟨A * (|C| + |C|), max T₁ (Real.exp (1 / θ)), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hTe : Real.exp (1 / θ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hL : 1 / θ ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hTe
  have hL0 : 0 < Real.log T := lt_of_lt_of_le (by positivity) hL
  have hb := hC T hT1
  have hK : Krange θ T = Finset.Icc 1 ⌊Real.exp (Real.log (ymol θ T))⌋₊ := by
    unfold Krange
    rw [exp_log_ymol hT0]
  have hly1 : 1 ≤ Real.log (ymol θ T) := by
    rw [log_ymol hT0]
    calc (1 : ℝ) = θ * (1 / θ) := by field_simp
      _ ≤ θ * Real.log T := mul_le_mul_of_nonneg_left hL hθ.le
  have hlyL : Real.log (ymol θ T) ≤ Real.log T := by
    rw [log_ymol hT0]
    nlinarith
  set ly := Real.log (ymol θ T) with hly
  have key := hA (Wmain (L0 T) ly) (contDiff_Wmain _ _) ly (by linarith)
  rw [integral_Wmain (L0 T) (by linarith : ly ≠ 0)] at key
  rw [hK]
  refine le_trans key ?_
  have h1 : |Wmain (L0 T) ly ly| ≤ |C| * Real.log T :=
    le_trans (hb ly ⟨by linarith, le_rfl⟩).1
      (mul_le_mul_of_nonneg_right (le_abs_self C) hL0.le)
  have h2 : ∫ s in (0 : ℝ)..ly, |deriv (Wmain (L0 T) ly) s| ≤ |C| * Real.log T := by
    have hmono : ∫ s in (0 : ℝ)..ly, |deriv (Wmain (L0 T) ly) s| ≤ ∫ _s in (0 : ℝ)..ly, |C| := by
      apply intervalIntegral.integral_mono_on (by linarith)
      · exact (((contDiff_Wmain (L0 T) ly).continuous_deriv le_rfl).abs).intervalIntegrable _ _
      · exact intervalIntegrable_const
      · intro s hs
        exact le_trans (hb s hs).2 (le_abs_self C)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    calc ∫ s in (0 : ℝ)..ly, |deriv (Wmain (L0 T) ly) s| ≤ ly * |C| := hmono
      _ ≤ Real.log T * |C| := mul_le_mul_of_nonneg_right hlyL (abs_nonneg _)
      _ = |C| * Real.log T := mul_comm _ _
  calc A * (|Wmain (L0 T) ly ly| + ∫ s in (0 : ℝ)..ly, |deriv (Wmain (L0 T) ly) s|)
      ≤ A * (|C| * Real.log T + |C| * Real.log T) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hA0
    _ = A * (|C| + |C|) * Real.log T := by ring

end BHB.MT
end
end Src_BHB_MainT1_SumK

section Src_BHB_MainT1_Main

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MT

theorem weight_mul_Xk (T : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Xk T k = (μ k : ℝ) ^ 2 / φ k * (T / (2 * π)) := by
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact this.ne'
  have hφ : (φ k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < φ k := by exact_mod_cast Nat.totient_pos.mpr hk
    exact this.ne'
  unfold Xk
  field_simp

theorem log_two_pi_mem : 0 ≤ Real.log (2 * π) ∧ Real.log (2 * π) ≤ 2 := by
  have hπ3 : (3 : ℝ) < π := Real.pi_gt_three
  have hπ4 : π < 3.15 := Real.pi_lt_d2
  constructor
  · exact Real.log_nonneg (by linarith)
  · rw [Real.log_le_iff_le_exp (by positivity)]
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [h2]
    nlinarith

theorem lead_diff {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {T : ℝ} (hT : Real.exp 1 ≤ T) :
    |(L0 T ^ 2 / 2 + Real.log (ymol θ T) * L0 T * (7 / 12)) - c1 θ * Real.log T ^ 2|
      ≤ 8 * Real.log T := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hT
  obtain ⟨hc0, hc2⟩ := log_two_pi_mem
  rw [log_ymol hT0, L0_eq hT0]
  set L := Real.log T with hLdef
  set c := Real.log (2 * π) with hcdef
  unfold c1
  have e : (L - c) ^ 2 / 2 + θ * L * (L - c) * (7 / 12) - (1 / 2 + 7 * θ / 12) * L ^ 2
      = c ^ 2 / 2 - c * L * (1 + 7 * θ / 12) := by ring
  rw [e, abs_le]
  have h1 : 0 ≤ c * L := mul_nonneg hc0 (by linarith)
  have h2 : c * L ≤ 2 * L := mul_le_mul_of_nonneg_right hc2 (by linarith)
  have h3 : c ^ 2 ≤ 4 := by nlinarith
  have h4 : 0 ≤ c ^ 2 := sq_nonneg c
  have h5 : c * L * (1 + 7 * θ / 12) ≤ 2 * L * 2 := by
    apply mul_le_mul h2 (by linarith) (by positivity) (by linarith)
  have h6 : 0 ≤ c * L * (1 + 7 * θ / 12) := mul_nonneg h1 (by positivity)
  constructor <;> nlinarith

theorem Main1_asymp_O (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ}
    (hM : MobiusHyp C₀) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ‖Main1 w.h θ T - ((c1 θ * w.kap1 * T * Real.log T ^ 2 / (2 * π) : ℝ) : ℂ)‖
        ≤ C * T * Real.log T := by
  obtain ⟨C₁, T₁, h1⟩ := Ik_asymp w hθ hθ1 hM
  obtain ⟨C₂, T₂, h2⟩ := sum_rho_le hθ hθ1
  obtain ⟨C₃, T₃, h3⟩ := sum_Wmain hθ hθ1
  refine ⟨(|C₁| * |C₂| + |w.kap1| * |C₃| + |w.kap1| * 8) / (2 * π),
    max (max T₁ T₂) (max T₃ (Real.exp 1)), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hTe : Real.exp 1 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hTone : 1 ≤ T := le_trans (Real.one_le_exp zero_le_one) hTe
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hTe
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hTπ : 0 ≤ T / (2 * π) := by positivity
  rw [Main1_eq w θ hT0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  set κ := w.kap1 with hκ
  set ly := Real.log (ymol θ T) with hly
  set L := Real.log T with hLdef
  set I0 := L0 T ^ 2 / 2 + ly * L0 T * (7 / 12) with hI0

  have hA : ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Ik w θ T k
      = ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Ik w θ T k - κ * Xk T k * Wmain (L0 T) ly (Real.log k))
        + κ * (T / (2 * π))
            * ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Wmain (L0 T) ly (Real.log k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (mem_Krange.mp hk).1
    have hw := weight_mul_Xk T hk1
    have e1 : (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Ik w θ T k
        = (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Ik w θ T k - κ * Xk T k * Wmain (L0 T) ly (Real.log k))
          + κ * Wmain (L0 T) ly (Real.log k) * ((μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Xk T k) := by
      ring
    rw [e1, hw]
    ring
  have hsplit : (∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Ik w θ T k)
        - c1 θ * κ * T * L ^ 2 / (2 * π)
      = ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Ik w θ T k - κ * Xk T k * Wmain (L0 T) ly (Real.log k))
        + κ * (T / (2 * π))
            * (∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Wmain (L0 T) ly (Real.log k) - I0)
        + κ * (T / (2 * π)) * (I0 - c1 θ * L ^ 2) := by
    rw [hA]
    ring
  rw [hsplit]

  have hB1 : |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
        * (Ik w θ T k - κ * Xk T k * Wmain (L0 T) ly (Real.log k))|
      ≤ |C₁| * |C₂| * (T / (2 * π)) * L := by
    have hterm : ∀ k ∈ Krange θ T, |(μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
          * (Ik w θ T k - κ * Xk T k * Wmain (L0 T) ly (Real.log k))|
        ≤ |C₁| * (T / (2 * π)) * ((μ k : ℝ) ^ 2 / φ k * rho θ T k) := by
      intro k hk
      have hk1 : 1 ≤ k := (mem_Krange.mp hk).1
      have hw := weight_mul_Xk T hk1
      have ha0 : 0 ≤ (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) := by positivity
      have hX : 0 ≤ Xk T k := (Xk_pos hT0 hk1).le
      have hρ : 0 ≤ rho θ T k := le_trans zero_le_one (one_le_rho hTone hk1)
      have hb := h1 T hT1 k hk
      have hb' : |Ik w θ T k - κ * Xk T k * Wmain (L0 T) ly (Real.log k)|
          ≤ |C₁| * Xk T k * rho θ T k :=
        le_trans hb (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) hX) hρ)
      rw [abs_mul, abs_of_nonneg ha0]
      calc (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * |Ik w θ T k - κ * Xk T k * Wmain (L0 T) ly (Real.log k)|
          ≤ (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * (|C₁| * Xk T k * rho θ T k) :=
            mul_le_mul_of_nonneg_left hb' ha0
        _ = |C₁| * rho θ T k * ((μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Xk T k) := by ring
        _ = |C₁| * (T / (2 * π)) * ((μ k : ℝ) ^ 2 / φ k * rho θ T k) := by
            rw [hw]
            ring
    have hsum := h2 T hT2
    have hC₁ : 0 ≤ |C₁| * (T / (2 * π)) := by positivity
    calc |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Ik w θ T k - κ * Xk T k * Wmain (L0 T) ly (Real.log k))|
        ≤ ∑ k ∈ Krange θ T, |(μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Ik w θ T k - κ * Xk T k * Wmain (L0 T) ly (Real.log k))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Krange θ T, |C₁| * (T / (2 * π)) * ((μ k : ℝ) ^ 2 / φ k * rho θ T k) :=
          Finset.sum_le_sum hterm
      _ = |C₁| * (T / (2 * π)) * ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * rho θ T k := by
          rw [Finset.mul_sum]
      _ ≤ |C₁| * (T / (2 * π)) * (C₂ * L) := mul_le_mul_of_nonneg_left hsum hC₁
      _ ≤ |C₁| * (T / (2 * π)) * (|C₂| * L) := by
          apply mul_le_mul_of_nonneg_left _ hC₁
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ = |C₁| * |C₂| * (T / (2 * π)) * L := by ring

  have hB2 : |κ * (T / (2 * π))
        * (∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Wmain (L0 T) ly (Real.log k) - I0)|
      ≤ |κ| * |C₃| * (T / (2 * π)) * L := by
    have hb := h3 T hT3
    have hb' : |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Wmain (L0 T) ly (Real.log k) - I0|
        ≤ |C₃| * L := le_trans hb (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    rw [abs_mul, abs_mul, abs_of_nonneg hTπ]
    calc |κ| * (T / (2 * π))
          * |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Wmain (L0 T) ly (Real.log k) - I0|
        ≤ |κ| * (T / (2 * π)) * (|C₃| * L) :=
          mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = |κ| * |C₃| * (T / (2 * π)) * L := by ring

  have hB3 : |κ * (T / (2 * π)) * (I0 - c1 θ * L ^ 2)| ≤ |κ| * 8 * (T / (2 * π)) * L := by
    have hb := lead_diff hθ hθ1 hTe
    rw [abs_mul, abs_mul, abs_of_nonneg hTπ]
    calc |κ| * (T / (2 * π)) * |I0 - c1 θ * L ^ 2|
        ≤ |κ| * (T / (2 * π)) * (8 * L) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = |κ| * 8 * (T / (2 * π)) * L := by ring
  have tri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := by
    intro a b c
    calc |a + b + c| ≤ |a + b| + |c| := abs_add_le _ _
      _ ≤ |a| + |b| + |c| := by
          have := abs_add_le a b
          linarith
  refine le_trans (tri _ _ _) ?_
  have hfin : (|C₁| * |C₂| + |κ| * |C₃| + |κ| * 8) / (2 * π) * T * L
      = |C₁| * |C₂| * (T / (2 * π)) * L + |κ| * |C₃| * (T / (2 * π)) * L
        + |κ| * 8 * (T / (2 * π)) * L := by
    field_simp
  rw [hfin]
  exact add_le_add (add_le_add hB1 hB2) hB3

end BHB.MT

open BHB.MT in

theorem BHB.Main1_asymp (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) :
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ‖Main1 w.h θ T - ((c1 θ * w.kap1 * T * Real.log T ^ 2 / (2 * π) : ℝ) : ℂ)‖
        ≤ δ * T * Real.log T ^ 2 := by
  intro δ hδ
  obtain ⟨C₀, hM⟩ := mobiusHyp_of_RH hRH
  obtain ⟨C, T₁, hC⟩ := Main1_asymp_O w hθ (by linarith) hM
  refine ⟨max T₁ (Real.exp (max 1 (|C| / δ))), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hTe : Real.exp (max 1 (|C| / δ)) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hL : max 1 (|C| / δ) ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hTe
  have hL1 : 1 ≤ Real.log T := le_trans (le_max_left _ _) hL
  have hL2 : |C| ≤ δ * Real.log T := by
    have := le_trans (le_max_right _ _) hL
    rw [div_le_iff₀ hδ] at this
    linarith
  refine le_trans (hC T hT1) ?_
  have hTL : 0 ≤ T * Real.log T := mul_nonneg hT0.le (by linarith)
  calc C * T * Real.log T = C * (T * Real.log T) := by ring
    _ ≤ |C| * (T * Real.log T) := mul_le_mul_of_nonneg_right (le_abs_self C) hTL
    _ ≤ δ * Real.log T * (T * Real.log T) := mul_le_mul_of_nonneg_right hL2 hTL
    _ = δ * T * Real.log T ^ 2 := by ring

end
end Src_BHB_MainT1_Main

section Src_BHB_Partial2

open MeasureTheory Complex
open scoped BigOperators Real

noncomputable section

namespace BHB

structure Remaining2 : Prop where
  mM : ∀ (w : Weight) {θ : ℝ}, 0 < θ → θ < 1 / 2 →
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      |M2inf w.h θ T - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)| ≤ δ * T * Real.log T ^ 3
  mP : ∀ (w : Weight) {θ : ℝ}, 0 < θ → θ < 1 / 2 →
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      |(MainP w.h θ T).re - cP θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)| ≤ δ * T * Real.log T ^ 3

theorem remaining_of_remaining2 (hRH : RiemannHypothesis) (R : Remaining2) : Remaining where
  m1 := fun w _ hθ hθ' => Main1_asymp hRH w hθ hθ'
  m2 := fun w _ hθ hθ' => m2_of_parts (ne_of_gt hθ) (R.mM w hθ hθ') (R.mP w hθ hθ')

end BHB

end
end Src_BHB_Partial2

section Src_BHB_MainT2_Defs

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

open BHB.Red

def Om0 (t : ℝ) : ℝ := (1 / 2) * Real.log (t ^ 2 + 1) - Real.log (2 * π)

theorem gammaBracket_eq (r : ℝ) : Zeta23.EF.gammaBracket r = Om0 r + TMA.Kernel.rho r := by
  unfold Om0 TMA.Kernel.rho
  ring

def H0 (w : Weight) (T t : ℝ) : ℝ := w.h (t / T) * Om0 t / (2 * π)

def Phi (w : Weight) (T s : ℝ) : ℝ :=
  w.h s * (Real.log (T / (2 * π)) + TMA.omegaT T s) / (2 * π)

def G0 (w : Weight) (T lam : ℝ) : ℂ :=
  ∫ t : ℝ, (H0 w T t : ℂ) * cexp (-(I * (t : ℂ) * (lam : ℂ)))

def dG0 (w : Weight) (T lam : ℝ) : ℂ :=
  ∫ t : ℝ, (-(I * (t : ℂ))) * (H0 w T t : ℂ) * cexp (-(I * (t : ℂ) * (lam : ℂ)))

structure HypW (F : ℝ → ℝ) (T K : ℝ) : Prop where
  contDiff : ContDiff ℝ 1 F
  bound_sq : ∀ t : ℝ, 0 ≤ t → |F t| ≤ K * (t / T) ^ 2
  bound : ∀ t : ℝ, 0 ≤ t → |F t| ≤ K / (1 + t / T) ^ 5
  dbound : ∀ t : ℝ, 0 ≤ t → |deriv F t| ≤ K / T / (1 + t / T) ^ 5

structure PairOK (T : ℝ) (a₁ q : ℕ) : Prop where
  ha : 1 ≤ a₁
  haT : (a₁ : ℝ) ≤ T
  hq : 1 ≤ q
  hqT : (q : ℝ) ≤ T
  cop : Nat.Coprime a₁ q

def stj (i : ℕ) : ℝ :=
  limUnder atTop (fun N : ℕ =>
    ∑ n ∈ Finset.Icc 1 N, Real.log n ^ i / n - Real.log N ^ (i + 1) / ((i : ℝ) + 1))

def Br (l a b : ℝ) : ℝ :=
  (a * b + (l - b) * (l - a)) * ((l - a - b) / 2 + stj 0) - (l - a - b) ^ 3 / 6
    - 2 * stj 1 * (l - a - b) + 2 * stj 2

theorem Br_expand (l a b : ℝ) :
    Br l a b = l ^ 3 / 3 - (a + b) * l ^ 2 / 2 + a * b * l
      + (a ^ 3 / 6 + b ^ 3 / 6 - a ^ 2 * b / 2 - a * b ^ 2 / 2)
      + stj 0 * (l ^ 2 - l * (a + b) + 2 * a * b) - 2 * stj 1 * (l - a - b) + 2 * stj 2 := by
  unfold Br
  ring

def aOf (k₁ k₂ : ℕ) : ℕ := k₁ / Nat.gcd k₁ k₂

def qOf (k₁ k₂ : ℕ) : ℕ := k₂ / Nat.gcd k₁ k₂

def Jint (w : Weight) (T : ℝ) (a₁ q : ℕ) : ℝ :=
  ∫ t : ℝ, H0 w T t * Br (Real.log (|t| / (2 * π))) (Real.log q) (Real.log a₁)

def Jp (F : ℝ → ℝ) (a₁ q : ℕ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), F t * Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)

def M2pred (w : Weight) (θ T : ℝ) : ℝ :=
  ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
    bcoef θ T k₁ * bcoef θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
      * Jint w T (aOf k₁ k₂) (qOf k₁ k₂)

def BrSum (θ T l : ℝ) : ℝ :=
  ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
    bcoef θ T k₁ * bcoef θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
      * Br l (Real.log (qOf k₁ k₂)) (Real.log (aOf k₁ k₂))

def M2tr0 (w : Weight) (θ T : ℝ) : ℝ :=
  ∫ r : ℝ, H0 w T r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2

def Am (k₁ k₂ m : ℕ) : ℝ := (m : ℝ) * k₁ / k₂

def T1 (w : Weight) (T : ℝ) (k₁ k₂ m n : ℕ) : ℂ :=
  ((dco (Xtr T) m * dco (Xtr T) n / Real.sqrt (((m : ℝ) * k₁) * ((n : ℝ) * k₂)) : ℝ) : ℂ)
    * G0 w T (Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂)))

def MM0 (w : Weight) (T : ℝ) (k₁ k₂ : ℕ) : ℂ :=
  ∑ m ∈ Mrange (Xtr T), ∑ n ∈ Mrange (Xtr T), T1 w T k₁ k₂ m n

def T2 (w : Weight) (T : ℝ) (k₁ k₂ m : ℕ) (n : ℤ) : ℂ :=
  ((dco (Xtr T) m * Real.log (Am k₁ k₂ m) * vcut (Am k₁ k₂ m / Xtr T)
      / ((k₂ : ℝ) * Am k₁ k₂ m) : ℝ) : ℂ)
    * G0 w T ((Am k₁ k₂ m - (n : ℝ)) / Am k₁ k₂ m)

def Ut (w : Weight) (T : ℝ) (k₁ k₂ : ℕ) : ℂ :=
  ∑ m ∈ Mrange (Xtr T), ∑' n : ℤ, T2 w T k₁ k₂ m n

def al (c x : ℝ) : ℝ := Real.log x * (Real.log x + c)

def Vsum (w : Weight) (T β : ℝ) : ℂ :=
  ∑' m : ℕ, ∑' j : ℤ, (al (Real.log β) m : ℂ) * e (-((j : ℝ) * m * β))
    * (H0 w T (2 * π * β * m * j) : ℂ)

def vterm (F : ℝ → ℝ) (β c : ℝ) (m j : ℕ) : ℂ :=
  (al c m : ℂ) * e (-((j : ℝ) * m * β)) * (F (2 * π * β * m * j) : ℂ)

def Vp (F : ℝ → ℝ) (β c : ℝ) : ℂ := ∑' m : ℕ, ∑' j : ℕ, vterm F β c m j

def rowS (F : ℝ → ℝ) (β c : ℝ) (m : ℕ) : ℂ := ∑' i : ℕ, vterm F β c m (m + 1 + i)

def colS (F : ℝ → ℝ) (β c : ℝ) (j : ℕ) : ℂ := ∑' i : ℕ, vterm F β c (j + 1 + i) j

def diagS (F : ℝ → ℝ) (β c : ℝ) : ℂ := ∑' m : ℕ, vterm F β c m m

def wfun (W β T x : ℝ) : ℝ := W / (1 + β * x ^ 2 / T)

def I1 (F : ℝ → ℝ) (a₁ q : ℕ) (c : ℝ) : ℝ :=
  ∑' n : ℕ, al c ((q : ℝ) * n) * ∫ x in Set.Ioi ((q : ℝ) * n), F (2 * π * a₁ * n * x)

def I2 (F : ℝ → ℝ) (a₁ q : ℕ) (c : ℝ) : ℝ :=
  ∑' n : ℕ, ∫ x in Set.Ioi ((q : ℝ) * n), al c x * F (2 * π * a₁ * n * x)

def Qsum (a₁ q : ℕ) (c t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
    (1 / (n : ℝ)) * (al c ((q : ℝ) * n) + al c (t / (2 * π * a₁ * n)))

theorem one_le_log {T : ℝ} (hT : 3 ≤ T) : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h := Real.exp_one_lt_d9
  linarith

end BHB.M2
end
end Src_BHB_MainT2_Defs

section Src_BHB_MainT2_WeightReg

open MeasureTheory Complex Filter
open scoped BigOperators Real SchwartzMap

noncomputable section

namespace BHB.M2

theorem weight_contDiff (w : Weight) (n : ℕ) : ContDiff ℝ n w.h :=
  BHB.Arith.WeightAux.weight_contDiff w n

namespace WR

theorem iteratedDeriv_re_schwartz (n : ℕ) : ∀ F : 𝓢(ℝ, ℂ),
    iteratedDeriv n (fun x : ℝ => (F x).re)
      = fun x : ℝ => (((SchwartzMap.derivCLM ℝ ℂ)^[n] F) x).re := by
  induction n with
  | zero =>
    intro F
    rw [iteratedDeriv_zero]
    rfl
  | succ n ih =>
    intro F
    rw [iteratedDeriv_succ']
    have e : deriv (fun x : ℝ => (F x).re)
        = fun x : ℝ => ((SchwartzMap.derivCLM ℝ ℂ F) x).re :=
      funext fun x => (BHB.Arith.WeightAux.schwartz_re_hasDerivAt F x).deriv
    rw [e, ih (SchwartzMap.derivCLM ℝ ℂ F), Function.iterate_succ_apply]

end WR

theorem weight_iteratedDeriv_decay (w : Weight) (n K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv n w.h x| ≤ C / (1 + |x|) ^ K := by
  obtain ⟨H, hH⟩ := BHB.Arith.WeightAux.weight_eq_re w
  obtain ⟨C, hC0, hC⟩ :=
    BHB.Arith.WeightAux.schwartz_decay ((SchwartzMap.derivCLM ℝ ℂ)^[n] H) K
  refine ⟨C, hC0, fun x => ?_⟩
  rw [hH, WR.iteratedDeriv_re_schwartz n H]
  exact (Complex.abs_re_le_norm _).trans (hC x)

theorem deriv_weight_zero (w : Weight) : deriv w.h 0 = 0 := by
  have hmin : IsLocalMin w.h 0 := by
    refine Filter.Eventually.of_forall fun x => ?_
    rw [w.h_zero]
    exact w.h_nonneg x
  exact hmin.deriv_eq_zero

theorem weight_taylor (w : Weight) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |w.h s| ≤ M * s ^ 2 ∧ |deriv w.h s| ≤ M * |s| := by
  obtain ⟨M, hM0, hM⟩ := weight_iteratedDeriv_decay w 2 0
  have hM' : ∀ x, |deriv (deriv w.h) x| ≤ M := fun x => by
    have h := hM x
    rwa [pow_zero, div_one, iteratedDeriv_succ, iteratedDeriv_one] at h
  have hc : ContDiff ℝ 2 w.h := weight_contDiff w 2
  have hd0 : Differentiable ℝ w.h := hc.differentiable (by norm_num)
  have hc1 : ContDiff ℝ 1 (deriv w.h) := by
    have h : ContDiff ℝ (1 + 1) w.h := by
      norm_num
      exact hc
    exact h.deriv'
  have hd1 : Differentiable ℝ (deriv w.h) := hc1.differentiable (by norm_num)
  have hb1 : ∀ s : ℝ, |deriv w.h s| ≤ M * |s| := by
    intro s
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := deriv w.h)
      (f' := deriv (deriv w.h)) (s := Set.univ) (C := M)
      (fun t _ => (hd1 t).hasDerivAt.hasDerivWithinAt) (fun t _ => hM' t) convex_univ
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ s)
    rw [deriv_weight_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h
  refine ⟨M, hM0, fun s => ⟨?_, hb1 s⟩⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := w.h)
    (f' := deriv w.h) (s := Metric.closedBall (0 : ℝ) |s|) (C := M * |s|)
    (fun t _ => (hd0 t).hasDerivAt.hasDerivWithinAt)
    (fun t ht => by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht
      exact (hb1 t).trans (mul_le_mul_of_nonneg_left ht hM0))
    (convex_closedBall _ _) (Metric.mem_closedBall_self (abs_nonneg s))
    (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero])
  rw [w.h_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have e : M * |s| * |s| = M * s ^ 2 := by
    rw [mul_assoc, ← pow_two, sq_abs]
  rw [e] at h
  exact h

theorem weight_bounds (w : Weight) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ,
    |w.h s| ≤ M * min (s ^ 2) (1 / (1 + |s|) ^ 6) ∧
    |deriv w.h s| ≤ M * min |s| (1 / (1 + |s|) ^ 6) ∧
    |iteratedDeriv 2 w.h s| ≤ M / (1 + |s|) ^ 6 ∧
    |iteratedDeriv 3 w.h s| ≤ M / (1 + |s|) ^ 6 := by
  obtain ⟨M, hM0, hM⟩ := weight_taylor w
  obtain ⟨C0, hC00, hC0⟩ := weight_iteratedDeriv_decay w 0 6
  obtain ⟨C1, hC10, hC1⟩ := weight_iteratedDeriv_decay w 1 6
  obtain ⟨C2, hC20, hC2⟩ := weight_iteratedDeriv_decay w 2 6
  obtain ⟨C3, hC30, hC3⟩ := weight_iteratedDeriv_decay w 3 6
  have hN0 : 0 ≤ M + C0 + C1 + C2 + C3 := by positivity
  refine ⟨M + C0 + C1 + C2 + C3, hN0, fun s => ?_⟩
  have hu : (0 : ℝ) < (1 + |s|) ^ 6 := by positivity
  have h0 := hC0 s
  rw [iteratedDeriv_zero] at h0
  have h1 := hC1 s
  rw [iteratedDeriv_one] at h1
  have hMN : M ≤ M + C0 + C1 + C2 + C3 := by linarith
  have h0N : C0 ≤ M + C0 + C1 + C2 + C3 := by linarith
  have h1N : C1 ≤ M + C0 + C1 + C2 + C3 := by linarith
  have h2N : C2 ≤ M + C0 + C1 + C2 + C3 := by linarith
  have h3N : C3 ≤ M + C0 + C1 + C2 + C3 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_min_of_nonneg _ _ hN0, mul_one_div]
    exact le_min ((hM s).1.trans (mul_le_mul_of_nonneg_right hMN (sq_nonneg s)))
      (h0.trans (div_le_div_of_nonneg_right h0N hu.le))
  · rw [mul_min_of_nonneg _ _ hN0, mul_one_div]
    exact le_min ((hM s).2.trans (mul_le_mul_of_nonneg_right hMN (abs_nonneg s)))
      (h1.trans (div_le_div_of_nonneg_right h1N hu.le))
  · exact (hC2 s).trans (div_le_div_of_nonneg_right h2N hu.le)
  · exact (hC3 s).trans (div_le_div_of_nonneg_right h3N hu.le)

end BHB.M2

end
end Src_BHB_MainT2_WeightReg

section Src_BHB_MainT2_H0Bounds

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

theorem H0_zero (w : Weight) (T : ℝ) : H0 w T 0 = 0 := by
  unfold H0
  rw [zero_div, w.h_zero]
  ring

theorem contDiff_Om0 (n : ℕ) : ContDiff ℝ n Om0 := by
  have h1 : ContDiff ℝ n (fun t : ℝ => t ^ 2 + 1) := by fun_prop
  have h2 : ContDiff ℝ n (fun t : ℝ => Real.log (t ^ 2 + 1)) :=
    h1.log (fun t => by positivity)
  exact (contDiff_const.mul h2).sub contDiff_const

theorem hasDerivAt_Om0 (t : ℝ) : HasDerivAt Om0 (t / (t ^ 2 + 1)) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 1) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).add_const 1)
  have h2 := h1.log (by positivity : t ^ 2 + 1 ≠ 0)
  have h3 := (h2.const_mul (1 / 2 : ℝ)).sub_const (Real.log (2 * π))
  refine h3.congr_deriv ?_
  field_simp

theorem contDiff_H0 (w : Weight) (T : ℝ) (n : ℕ) : ContDiff ℝ n (H0 w T) := by
  have h1 : ContDiff ℝ n (fun t : ℝ => w.h (t / T)) :=
    (weight_contDiff w n).comp (contDiff_id.div_const T)
  exact (h1.mul (contDiff_Om0 n)).div_const (2 * π)

theorem continuous_H0 (w : Weight) (T : ℝ) : Continuous (H0 w T) :=
  (contDiff_H0 w T 0).continuous

theorem abs_Om0_le {T : ℝ} (hT : 4 ≤ T) (t : ℝ) :
    |Om0 t| ≤ Real.log T + Real.log (2 + |t| / T) := by
  have hT0 : 0 < T := by linarith
  have h2pi : 0 < Real.log (2 * π) := Real.log_pos (by linarith [Real.pi_gt_three])
  have hsum : Real.log T + Real.log (2 + |t| / T) = Real.log (2 * T + |t|) := by
    rw [← Real.log_mul hT0.ne' (by positivity)]
    congr 1
    field_simp
  rw [hsum]
  have hlog0 : 0 ≤ Real.log (t ^ 2 + 1) := Real.log_nonneg (by nlinarith [sq_nonneg t])
  have hup : (1 / 2) * Real.log (t ^ 2 + 1) ≤ Real.log (1 + |t|) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < t ^ 2 + 1)
      (by nlinarith [abs_nonneg t, sq_abs t] : t ^ 2 + 1 ≤ (1 + |t|) ^ 2)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h1 : Real.log (1 + |t|) ≤ Real.log (2 * T + |t|) :=
    Real.log_le_log (by positivity) (by linarith)
  have h8 : Real.log (2 * π) ≤ Real.log (2 * T + |t|) :=
    Real.log_le_log (by positivity) (by nlinarith [Real.pi_le_four, abs_nonneg t])
  unfold Om0
  rw [abs_le]
  constructor <;> linarith

namespace HB

theorem abs_Om0_le_mul {T : ℝ} (hT : 4 ≤ T) (t : ℝ) :
    |Om0 t| ≤ 2 * Real.log T * (1 + |t| / T) := by
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hx0 : 0 ≤ |t| / T := by positivity
  have h1 := abs_Om0_le hT t
  have h2 : Real.log (2 + |t| / T) ≤ 1 + |t| / T := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + |t| / T)
    linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hL) hx0]

theorem hasDerivAt_H0 (w : Weight) (T t : ℝ) :
    HasDerivAt (H0 w T)
      ((deriv w.h (t / T) * (1 / T) * Om0 t + w.h (t / T) * (t / (t ^ 2 + 1))) / (2 * π)) t := by
  have hh : HasDerivAt w.h (deriv w.h (t / T)) (t / T) :=
    ((weight_contDiff w 1).differentiable (by norm_num) (t / T)).hasDerivAt
  have hd : HasDerivAt (fun x : ℝ => x / T) (1 / T) t := (hasDerivAt_id t).div_const T
  have hc : HasDerivAt (fun x : ℝ => w.h (x / T)) (deriv w.h (t / T) * (1 / T)) t :=
    hh.comp t hd
  exact (hc.mul (hasDerivAt_Om0 t)).div_const (2 * π)

theorem h_mul_le {M T : ℝ} (hT : 0 < T) (hM : 0 ≤ M) {v t : ℝ}
    (h1 : |v| ≤ M * (t / T) ^ 2) (h2 : |v| ≤ M / (1 + |t| / T) ^ 6) :
    |v| * (|t| / (t ^ 2 + 1)) ≤ 32 * M / T / (1 + |t| / T) ^ 5 := by
  have hx0 : 0 ≤ |t| / T := by positivity
  rcases le_total (|t| / T) 1 with hx1 | hx1
  · have e1 : |v| * (|t| / (t ^ 2 + 1)) ≤ M / T := by
      have e3 : t ^ 2 / (t ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      calc |v| * (|t| / (t ^ 2 + 1)) ≤ M * (t / T) ^ 2 * (|t| / (t ^ 2 + 1)) := by gcongr
        _ = M / T * (t ^ 2 / (t ^ 2 + 1)) * (|t| / T) := by field_simp
        _ ≤ M / T * 1 * 1 := by gcongr
        _ = M / T := by ring
    have e2 : (1 + |t| / T) ^ 5 ≤ 32 := by
      calc (1 + |t| / T) ^ 5 ≤ (1 + 1) ^ 5 := by gcongr
        _ = 32 := by norm_num
    rw [le_div_iff₀ (by positivity)]
    have hMT : 0 ≤ M / T := by positivity
    calc |v| * (|t| / (t ^ 2 + 1)) * (1 + |t| / T) ^ 5 ≤ M / T * 32 := by gcongr
      _ = 32 * M / T := by ring
  · have ht : T ≤ |t| := by rwa [le_div_iff₀ hT, one_mul] at hx1
    have ht0 : 0 < |t| := lt_of_lt_of_le hT ht
    have e1 : |t| / (t ^ 2 + 1) ≤ 1 / T := by
      rw [div_le_div_iff₀ (by positivity) hT]
      nlinarith [sq_abs t]
    have e2 : M / (1 + |t| / T) ^ 6 ≤ M / (1 + |t| / T) ^ 5 := by
      gcongr
      · linarith
      · norm_num
    calc |v| * (|t| / (t ^ 2 + 1)) ≤ M / (1 + |t| / T) ^ 5 * (1 / T) := by
          gcongr
          exact h2.trans e2
      _ = 1 * M / T / (1 + |t| / T) ^ 5 := by ring
      _ ≤ 32 * M / T / (1 + |t| / T) ^ 5 := by gcongr; norm_num

end HB

theorem H0_decay (w : Weight) (N : ℕ) : ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T₀ ≤ T → ∀ t : ℝ,
    |H0 w T t| ≤ C * Real.log T / (1 + |t| / T) ^ N := by
  obtain ⟨C, hC0, hC⟩ := w.h_decay' (N + 1)
  refine ⟨C, 4, hC0, fun T hT t => ?_⟩
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hx0 : 0 ≤ |t| / T := by positivity
  have habs : |t / T| = |t| / T := by rw [abs_div, abs_of_pos hT0]
  have h1 := hC (t / T)
  rw [habs] at h1
  have h2 := HB.abs_Om0_le_mul hT t
  unfold H0
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc |w.h (t / T)| * |Om0 t| * (1 + |t| / T) ^ N
      ≤ C / (1 + |t| / T) ^ (N + 1) * (2 * Real.log T * (1 + |t| / T)) * (1 + |t| / T) ^ N := by
        gcongr
    _ = C * Real.log T * 2 := by
        rw [pow_succ]
        field_simp
    _ ≤ C * Real.log T * (2 * π) := by
        gcongr
        linarith [Real.pi_gt_three]

theorem H0_le_sq (w : Weight) : ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T₀ ≤ T → ∀ t : ℝ,
    |H0 w T t| ≤ C * Real.log T * (t / T) ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := weight_bounds w
  refine ⟨M, 4, hM0, fun T hT t => ?_⟩
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hx0 : 0 ≤ |t| / T := by positivity
  have habs : |t / T| = |t| / T := by rw [abs_div, abs_of_pos hT0]
  have hsq : (t / T) ^ 2 = (|t| / T) ^ 2 := by rw [← habs, sq_abs]
  have h1 : |w.h (t / T)| ≤ M * (|t| / T) ^ 2 := by
    rw [← hsq]
    exact (hM (t / T)).1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hM0)
  have h1' : |w.h (t / T)| ≤ M / (1 + |t| / T) ^ 6 := by
    have := (hM (t / T)).1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM0)
    rwa [habs, mul_one_div] at this
  have h2 := HB.abs_Om0_le_mul hT t
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  unfold H0
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
    div_le_iff₀ (by positivity), hsq]
  rcases le_total (|t| / T) 1 with hx1 | hx1
  · have h2' : |Om0 t| ≤ 2 * Real.log T * (1 + 1) := h2.trans (by gcongr)
    calc |w.h (t / T)| * |Om0 t|
        ≤ M * (|t| / T) ^ 2 * (2 * Real.log T * (1 + 1)) := by
          gcongr
      _ = M * Real.log T * (|t| / T) ^ 2 * 4 := by ring
      _ ≤ M * Real.log T * (|t| / T) ^ 2 * (2 * π) := by
          gcongr
          linarith
  · have e5 : (1 : ℝ) ≤ (1 + |t| / T) ^ 5 := one_le_pow₀ (by linarith)
    have e6 : (1 : ℝ) ≤ (|t| / T) ^ 2 := one_le_pow₀ hx1
    calc |w.h (t / T)| * |Om0 t|
        ≤ M / (1 + |t| / T) ^ 6 * (2 * Real.log T * (1 + |t| / T)) := by
          gcongr
      _ = M * Real.log T * 2 / (1 + |t| / T) ^ 5 := by
          field_simp
      _ ≤ M * Real.log T * 2 / 1 := by
          gcongr
      _ = M * Real.log T * 1 * 2 := by ring
      _ ≤ M * Real.log T * (|t| / T) ^ 2 * (2 * π) := by
          gcongr
          linarith

theorem deriv_H0_le (w : Weight) : ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T₀ ≤ T → ∀ t : ℝ,
    |deriv (H0 w T) t| ≤ C * Real.log T / T / (1 + |t| / T) ^ 5 := by
  obtain ⟨M, hM0, hM⟩ := weight_bounds w
  refine ⟨6 * M, 4, by positivity, fun T hT t => ?_⟩
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hx0 : 0 ≤ |t| / T := by positivity
  have habs : |t / T| = |t| / T := by rw [abs_div, abs_of_pos hT0]
  have hsq : (t / T) ^ 2 = (|t| / T) ^ 2 := by rw [← habs, sq_abs]
  have h1 : |w.h (t / T)| ≤ M * (t / T) ^ 2 :=
    (hM (t / T)).1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hM0)
  have h1' : |w.h (t / T)| ≤ M / (1 + |t| / T) ^ 6 := by
    have := (hM (t / T)).1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM0)
    rwa [habs, mul_one_div] at this
  have h3 : |deriv w.h (t / T)| ≤ M / (1 + |t| / T) ^ 6 := by
    have := (hM (t / T)).2.1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM0)
    rwa [habs, mul_one_div] at this
  have h2 := HB.abs_Om0_le_mul hT t
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hsecond := HB.h_mul_le hT0 hM0 h1 h1'
  rw [(HB.hasDerivAt_H0 w T t).deriv, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
    div_le_iff₀ (by positivity)]
  have hfirst : |deriv w.h (t / T) * (1 / T) * Om0 t|
      ≤ 2 * M * Real.log T / T / (1 + |t| / T) ^ 5 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / T)]
    calc |deriv w.h (t / T)| * (1 / T) * |Om0 t|
        ≤ M / (1 + |t| / T) ^ 6 * (1 / T) * (2 * Real.log T * (1 + |t| / T)) := by
          gcongr
      _ = 2 * M * Real.log T / T / (1 + |t| / T) ^ 5 := by
          field_simp
  have hsecond' : |w.h (t / T) * (t / (t ^ 2 + 1))| ≤ 32 * M * Real.log T / T / (1 + |t| / T) ^ 5 := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2 + 1)]
    refine hsecond.trans ?_
    have : 32 * M / T / (1 + |t| / T) ^ 5 * 1 ≤ 32 * M / T / (1 + |t| / T) ^ 5 * Real.log T := by
      gcongr
    calc 32 * M / T / (1 + |t| / T) ^ 5 = 32 * M / T / (1 + |t| / T) ^ 5 * 1 := by ring
      _ ≤ 32 * M / T / (1 + |t| / T) ^ 5 * Real.log T := this
      _ = 32 * M * Real.log T / T / (1 + |t| / T) ^ 5 := by ring
  calc |deriv w.h (t / T) * (1 / T) * Om0 t + w.h (t / T) * (t / (t ^ 2 + 1))|
      ≤ 2 * M * Real.log T / T / (1 + |t| / T) ^ 5
        + 32 * M * Real.log T / T / (1 + |t| / T) ^ 5 := (abs_add_le _ _).trans (add_le_add hfirst hsecond')
    _ = M * Real.log T / T / (1 + |t| / T) ^ 5 * 34 := by ring
    _ ≤ M * Real.log T / T / (1 + |t| / T) ^ 5 * (6 * (2 * π)) := by
        gcongr
        linarith
    _ = 6 * M * Real.log T / T / (1 + |t| / T) ^ 5 * (2 * π) := by ring

theorem hypW_H0 (w : Weight) : ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T₀ ≤ T →
    HypW (H0 w T) T (C * Real.log T) ∧ HypW (fun t : ℝ => H0 w T (-t)) T (C * Real.log T) := by
  obtain ⟨C₁, T₁, hC₁, h₁⟩ := H0_le_sq w
  obtain ⟨C₂, T₂, hC₂, h₂⟩ := H0_decay w 5
  obtain ⟨C₃, T₃, hC₃, h₃⟩ := deriv_H0_le w
  refine ⟨C₁ + C₂ + C₃, max 4 (max T₁ (max T₂ T₃)), by positivity, fun T hT => ?_⟩
  have hT4 : 4 ≤ T := (le_max_left _ _).trans hT
  have hT1 : T₁ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hT2 : T₂ ≤ T :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT
  have hT3 : T₃ ≤ T :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 0 ≤ Real.log T := le_trans zero_le_one (one_le_log (by linarith))
  have b1 : ∀ t : ℝ, |H0 w T t| ≤ (C₁ + C₂ + C₃) * Real.log T * (t / T) ^ 2 := fun t =>
    (h₁ T hT1 t).trans (by gcongr; linarith)
  have b2 : ∀ t : ℝ, |H0 w T t| ≤ (C₁ + C₂ + C₃) * Real.log T / (1 + |t| / T) ^ 5 := fun t =>
    (h₂ T hT2 t).trans (by gcongr; linarith)
  have b3 : ∀ t : ℝ, |deriv (H0 w T) t|
      ≤ (C₁ + C₂ + C₃) * Real.log T / T / (1 + |t| / T) ^ 5 := fun t =>
    (h₃ T hT3 t).trans (by gcongr; linarith)
  constructor
  · refine ⟨contDiff_H0 w T 1, fun t _ => b1 t, fun t ht => ?_, fun t ht => ?_⟩
    · have := b2 t
      rwa [abs_of_nonneg ht] at this
    · have := b3 t
      rwa [abs_of_nonneg ht] at this
  · have hd : ∀ t : ℝ, deriv (fun t : ℝ => H0 w T (-t)) t = -deriv (H0 w T) (-t) := fun t => by
      have h := (HB.hasDerivAt_H0 w T (-t)).comp t (hasDerivAt_neg t)
      have h' : HasDerivAt (fun t : ℝ => H0 w T (-t)) (-deriv (H0 w T) (-t)) t := by
        rw [(HB.hasDerivAt_H0 w T (-t)).deriv]
        refine h.congr_deriv ?_
        ring
      exact h'.deriv
    refine ⟨(contDiff_H0 w T 1).comp contDiff_neg, fun t _ => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · have := b1 (-t)
      rwa [neg_div, neg_sq] at this
    · have := b2 (-t)
      rwa [abs_neg, abs_of_nonneg ht] at this
    · have := b3 (-t)
      rw [abs_neg, abs_of_nonneg ht] at this
      rwa [hd, abs_neg]

namespace HB

theorem log_two_pi_pos : 0 < Real.log (2 * π) :=
  Real.log_pos (by linarith [Real.pi_gt_three])

theorem log_two_pi_le : Real.log (2 * π) ≤ 7 := by
  have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * π)
  linarith [Real.pi_le_four]

theorem abs_le_exp_abs_log {s : ℝ} (hs : s ≠ 0) : |s| ≤ Real.exp |Real.log s| := by
  calc |s| = Real.exp (Real.log |s|) := (Real.exp_log (abs_pos.2 hs)).symm
    _ ≤ Real.exp |Real.log s| := Real.exp_le_exp.2 (by rw [Real.log_abs]; exact le_abs_self _)

theorem one_add_abs_log_pow_le (p : ℕ) {s : ℝ} (hs : s ≠ 0) :
    (1 + |Real.log s|) ^ p ≤ (p.factorial : ℝ) * Real.exp 1 * (|s| + |s|⁻¹) := by
  have hpos : 0 < |s| := abs_pos.2 hs
  have h0 : (0 : ℝ) ≤ 1 + |Real.log s| := by positivity
  have h1 := Real.pow_div_factorial_le_exp (1 + |Real.log s|) h0 p
  have h2 : Real.exp |Real.log s| ≤ |s| + |s|⁻¹ := by
    rcases abs_choice (Real.log s) with h | h
    · rw [h, ← Real.log_abs, Real.exp_log hpos]
      linarith [inv_pos.2 hpos]
    · rw [h, ← Real.log_abs, Real.exp_neg, Real.exp_log hpos]
      linarith
  have hf : (0 : ℝ) < p.factorial := by exact_mod_cast p.factorial_pos
  rw [div_le_iff₀ hf, Real.exp_add] at h1
  calc (1 + |Real.log s|) ^ p ≤ Real.exp 1 * Real.exp |Real.log s| * p.factorial := h1
    _ ≤ Real.exp 1 * (|s| + |s|⁻¹) * p.factorial := by gcongr
    _ = (p.factorial : ℝ) * Real.exp 1 * (|s| + |s|⁻¹) := by ring

theorem h_log_le (w : Weight) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, w.h s * (1 + |Real.log s|) ^ p ≤ C * (1 + s ^ 2)⁻¹ := by
  obtain ⟨M, hM0, hM⟩ := weight_bounds w
  refine ⟨4 * M * ((p.factorial : ℝ) * Real.exp 1), by positivity, fun s => ?_⟩
  rcases eq_or_ne s 0 with rfl | hs
  · rw [w.h_zero, zero_mul]
    positivity
  have hpos : 0 < |s| := abs_pos.2 hs
  have hh0 := w.h_nonneg s
  have h1 : w.h s ≤ M * |s| ^ 2 := by
    have := (hM s).1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hM0)
    rwa [abs_of_nonneg hh0, ← sq_abs] at this
  have h2 : w.h s ≤ M / (1 + |s|) ^ 6 := by
    have := (hM s).1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM0)
    rwa [abs_of_nonneg hh0, mul_one_div] at this
  have hkey : w.h s * (|s| + |s|⁻¹) ≤ 4 * M * (1 + s ^ 2)⁻¹ := by
    rw [← sq_abs s]
    rcases le_total |s| 1 with hx1 | hx1
    · have e1 : w.h s * (|s| + |s|⁻¹) ≤ 2 * M := by
        have e3 : |s| ^ 3 ≤ 1 := pow_le_one₀ hpos.le hx1
        calc w.h s * (|s| + |s|⁻¹) ≤ M * |s| ^ 2 * (|s| + |s|⁻¹) := by gcongr
          _ = M * (|s| ^ 3 + |s|) := by field_simp
          _ ≤ M * (1 + 1) := by gcongr
          _ = 2 * M := by ring
      have e2 : (2 : ℝ)⁻¹ ≤ (1 + |s| ^ 2)⁻¹ := by
        apply inv_anti₀ (by positivity)
        nlinarith
      calc w.h s * (|s| + |s|⁻¹) ≤ 2 * M := e1
        _ = 4 * M * 2⁻¹ := by ring
        _ ≤ 4 * M * (1 + |s| ^ 2)⁻¹ := by gcongr
    · have e0 : |s|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
      have e1 : w.h s * (|s| + |s|⁻¹) ≤ M / (1 + |s|) ^ 5 := by
        calc w.h s * (|s| + |s|⁻¹) ≤ M / (1 + |s|) ^ 6 * (|s| + 1) := by gcongr
          _ = M / (1 + |s|) ^ 5 := by
              field_simp
              ring
      have e2 : 1 + |s| ^ 2 ≤ (1 + |s|) ^ 5 := by
        calc 1 + |s| ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith
          _ ≤ (1 + |s|) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc w.h s * (|s| + |s|⁻¹) ≤ M / (1 + |s|) ^ 5 := e1
        _ ≤ M / (1 + |s| ^ 2) := by gcongr
        _ = 1 * M * (1 + |s| ^ 2)⁻¹ := by ring
        _ ≤ 4 * M * (1 + |s| ^ 2)⁻¹ := by gcongr; norm_num
  calc w.h s * (1 + |Real.log s|) ^ p
      ≤ w.h s * ((p.factorial : ℝ) * Real.exp 1 * (|s| + |s|⁻¹)) := by
        gcongr
        exact one_add_abs_log_pow_le p hs
    _ = (p.factorial : ℝ) * Real.exp 1 * (w.h s * (|s| + |s|⁻¹)) := by ring
    _ ≤ (p.factorial : ℝ) * Real.exp 1 * (4 * M * (1 + s ^ 2)⁻¹) := by gcongr
    _ = 4 * M * ((p.factorial : ℝ) * Real.exp 1) * (1 + s ^ 2)⁻¹ := by ring

end HB

theorem integrable_h_log (w : Weight) (p : ℕ) :
    Integrable (fun s : ℝ => w.h s * (1 + |Real.log s|) ^ p) := by
  obtain ⟨C, hC0, hC⟩ := HB.h_log_le w p
  have hm : Measurable (fun s : ℝ => w.h s * (1 + |Real.log s|) ^ p) :=
    w.h_cont.measurable.mul
      ((measurable_const.add (continuous_abs.measurable.comp Real.measurable_log)).pow_const p)
  refine (integrable_inv_one_add_sq.const_mul C).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (w.h_nonneg s) (by positivity))]
  exact hC s

theorem abs_omegaT_le_log {T : ℝ} (hT : 1 ≤ T) {s : ℝ} (hs : s ≠ 0) :
    |TMA.omegaT T s| ≤ 1 + |Real.log s| := by
  have hpos : 0 < |s| := abs_pos.2 hs
  have hs2 : 0 < s ^ 2 := by positivity
  have hT2 : 1 / T ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hT2' : 0 < 1 / T ^ 2 := by positivity
  have hlow : 2 * Real.log s ≤ Real.log (s ^ 2 + 1 / T ^ 2) := by
    have := Real.log_le_log hs2 (by linarith : s ^ 2 ≤ s ^ 2 + 1 / T ^ 2)
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hup : Real.log (s ^ 2 + 1 / T ^ 2) ≤ 2 + 2 * |Real.log s| := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have ha := HB.abs_le_exp_abs_log hs
    have hb : 1 ≤ Real.exp |Real.log s| := Real.one_le_exp (abs_nonneg _)
    have he : 2 ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    have hexp : Real.exp (2 + 2 * |Real.log s|) = Real.exp 2 * Real.exp |Real.log s| ^ 2 := by
      rw [Real.exp_add, two_mul, Real.exp_add, sq]
    rw [hexp]
    have hsq : s ^ 2 ≤ Real.exp |Real.log s| ^ 2 := by
      rw [← sq_abs]
      gcongr
    have h1 : 1 ≤ Real.exp |Real.log s| ^ 2 := one_le_pow₀ hb
    nlinarith
  unfold TMA.omegaT
  rw [abs_le]
  constructor
  · have := neg_abs_le (Real.log s)
    linarith
  · linarith [abs_nonneg (Real.log s)]

namespace HB

theorem integral_scale {T : ℝ} (hT : 0 < T) (g : ℝ → ℝ) :
    ∫ t : ℝ, g t = T * ∫ s : ℝ, g (T * s) := by
  rw [MeasureTheory.Measure.integral_comp_mul_left g T, abs_of_pos (inv_pos.2 hT), smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]

theorem Om0_scale {T : ℝ} (hT : 0 < T) (s : ℝ) :
    Om0 (T * s) = Real.log T + (TMA.omegaT T s - Real.log (2 * π)) := by
  unfold Om0 TMA.omegaT
  have h1 : (T * s) ^ 2 + 1 = T ^ 2 * (s ^ 2 + 1 / T ^ 2) := by field_simp
  rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring

theorem log_scale {T : ℝ} (hT : 0 < T) {s : ℝ} (hs : s ≠ 0) :
    Real.log (|T * s| / (2 * π)) = Real.log T + (Real.log s - Real.log (2 * π)) := by
  rw [abs_mul, abs_of_pos hT, Real.log_div (by positivity) (by positivity),
    Real.log_mul hT.ne' (abs_ne_zero.2 hs), Real.log_abs]
  ring

theorem H0_scale (w : Weight) {T : ℝ} (hT : 0 < T) (s : ℝ) :
    H0 w T (T * s) = w.h s * Om0 (T * s) / (2 * π) := by
  unfold H0
  rw [mul_div_cancel_left₀ s hT.ne']

theorem log_one_add_abs_le (s : ℝ) : Real.log (1 + |s|) ≤ 1 + |Real.log s| := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  have ha := abs_le_exp_abs_log hs
  have hb : 1 ≤ Real.exp |Real.log s| := Real.one_le_exp (abs_nonneg _)
  have he : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  nlinarith

theorem abs_Om0_scale_le {T : ℝ} (hT : 0 < T) (s : ℝ) :
    |Om0 (T * s)| ≤ (Real.log (1 + T) + 8) * (1 + |Real.log s|) := by
  have hlT : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
  have h0 : 0 ≤ Real.log ((T * s) ^ 2 + 1) :=
    Real.log_nonneg (by nlinarith [sq_nonneg (T * s)])
  have h1 : (1 / 2) * Real.log ((T * s) ^ 2 + 1) ≤ Real.log (1 + |T * s|) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (T * s) ^ 2 + 1)
      (by nlinarith [abs_nonneg (T * s), sq_abs (T * s)] :
        (T * s) ^ 2 + 1 ≤ (1 + |T * s|) ^ 2)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h2 : Real.log (1 + |T * s|) ≤ Real.log (1 + T) + Real.log (1 + |s|) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [abs_mul, abs_of_pos hT]
    nlinarith [abs_nonneg s]
  have h3 := log_one_add_abs_le s
  have h4 := log_two_pi_le
  have h5 := log_two_pi_pos
  have hu : 0 ≤ |Real.log s| := abs_nonneg _
  have hprod := mul_nonneg hlT hu
  have e : (Real.log (1 + T) + 8) * (1 + |Real.log s|)
      = Real.log (1 + T) + Real.log (1 + T) * |Real.log s| + 8 + 8 * |Real.log s| := by ring
  unfold Om0
  rw [e, abs_le]
  constructor <;> linarith

theorem abs_log_scale_le {T : ℝ} (hT : 0 < T) (s : ℝ) :
    |Real.log (|T * s| / (2 * π))| ≤ (|Real.log T| + 8) * (1 + |Real.log s|) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
    positivity
  have h4 := log_two_pi_le
  have h5 := log_two_pi_pos
  have hu : 0 ≤ |Real.log s| := abs_nonneg _
  have hprod := mul_nonneg (abs_nonneg (Real.log T)) hu
  have e : (|Real.log T| + 8) * (1 + |Real.log s|)
      = |Real.log T| + |Real.log T| * |Real.log s| + 8 + 8 * |Real.log s| := by ring
  rw [log_scale hT hs, e]
  calc |Real.log T + (Real.log s - Real.log (2 * π))|
      ≤ |Real.log T| + |Real.log s - Real.log (2 * π)| := abs_add_le _ _
    _ ≤ |Real.log T| + (|Real.log s| + |Real.log (2 * π)|) := by
        gcongr
        exact abs_sub _ _
    _ ≤ |Real.log T| + |Real.log T| * |Real.log s| + 8 + 8 * |Real.log s| := by
        rw [abs_of_pos h5]
        linarith

theorem abs_A_le {T : ℝ} (hT : 1 ≤ T) {s : ℝ} (hs : s ≠ 0) :
    |TMA.omegaT T s - Real.log (2 * π)| ≤ 8 * (1 + |Real.log s|) := by
  have h1 := abs_omegaT_le_log hT hs
  have h2 := log_two_pi_le
  have h3 := log_two_pi_pos
  calc |TMA.omegaT T s - Real.log (2 * π)|
      ≤ |TMA.omegaT T s| + |Real.log (2 * π)| := abs_sub _ _
    _ ≤ (1 + |Real.log s|) + 7 := by
        rw [abs_of_pos h3]
        linarith
    _ ≤ 8 * (1 + |Real.log s|) := by linarith [abs_nonneg (Real.log s)]

theorem abs_B_le (s : ℝ) :
    1 + |Real.log s - Real.log (2 * π)| ≤ 8 * (1 + |Real.log s|) := by
  have h2 := log_two_pi_le
  have h3 := log_two_pi_pos
  have : |Real.log s - Real.log (2 * π)| ≤ |Real.log s| + |Real.log (2 * π)| := abs_sub _ _
  rw [abs_of_pos h3] at this
  linarith [abs_nonneg (Real.log s)]

theorem poly_bound {L : ℝ} (hL : 1 ≤ L) (A B : ℝ) (j : ℕ) :
    |(L + A) * (L + B) ^ j - L ^ (j + 1)| ≤ (|A| + j) * L ^ j * (1 + |B|) ^ j := by
  have hL0 : 0 ≤ L := by linarith
  induction j with
  | zero => simp
  | succ j ih =>
    have hB0 : 0 ≤ |B| := abs_nonneg B
    have hA0 : 0 ≤ |A| := abs_nonneg A
    have e : (L + A) * (L + B) ^ (j + 1) - L ^ (j + 1 + 1)
        = (L + B) * ((L + A) * (L + B) ^ j - L ^ (j + 1)) + B * L ^ (j + 1) := by ring
    have h1 : |L + B| ≤ L * (1 + |B|) := by
      calc |L + B| ≤ |L| + |B| := abs_add_le _ _
        _ = L + |B| := by rw [abs_of_nonneg hL0]
        _ ≤ L * (1 + |B|) := by nlinarith
    have h2 : |B| ≤ (1 + |B|) ^ (j + 1) := by
      calc |B| ≤ 1 + |B| := by linarith
        _ = (1 + |B|) ^ 1 := (pow_one _).symm
        _ ≤ (1 + |B|) ^ (j + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    rw [e]
    calc |(L + B) * ((L + A) * (L + B) ^ j - L ^ (j + 1)) + B * L ^ (j + 1)|
        ≤ |L + B| * |(L + A) * (L + B) ^ j - L ^ (j + 1)| + |B| * L ^ (j + 1) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hL0 (j + 1))]
      _ ≤ L * (1 + |B|) * ((|A| + j) * L ^ j * (1 + |B|) ^ j)
            + (1 + |B|) ^ (j + 1) * L ^ (j + 1) := by
          gcongr
      _ = (|A| + (j + 1 : ℕ)) * L ^ (j + 1) * (1 + |B|) ^ (j + 1) := by
          push_cast
          ring

theorem moment_pointwise (w : Weight) {T : ℝ} (hT : 4 ≤ T) {j : ℕ} (hj : j ≤ 3) (s : ℝ) :
    |H0 w T (T * s) * Real.log (|T * s| / (2 * π)) ^ j
        - Real.log T ^ (j + 1) / (2 * π) * w.h s|
      ≤ 1000 * Real.log T ^ j * (w.h s * (1 + |Real.log s|) ^ 4) := by
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hL0 : 0 ≤ Real.log T := by linarith
  rcases eq_or_ne s 0 with rfl | hs
  · rw [H0_scale w hT0, w.h_zero]
    simp
  have hu1 : 1 ≤ 1 + |Real.log s| := by linarith [abs_nonneg (Real.log s)]
  have hAb := abs_A_le (by linarith : (1 : ℝ) ≤ T) hs
  have hBb := abs_B_le s
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hh0 := w.h_nonneg s
  rw [H0_scale w hT0, Om0_scale hT0, log_scale hT0 hs]
  have e : w.h s * (Real.log T + (TMA.omegaT T s - Real.log (2 * π))) / (2 * π)
        * (Real.log T + (Real.log s - Real.log (2 * π))) ^ j
        - Real.log T ^ (j + 1) / (2 * π) * w.h s
      = w.h s / (2 * π) * ((Real.log T + (TMA.omegaT T s - Real.log (2 * π)))
        * (Real.log T + (Real.log s - Real.log (2 * π))) ^ j - Real.log T ^ (j + 1)) := by
    ring
  rw [e, abs_mul, abs_of_nonneg (div_nonneg hh0 (by positivity))]
  have h1 := poly_bound hL (TMA.omegaT T s - Real.log (2 * π))
    (Real.log s - Real.log (2 * π)) j
  have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
  have h2 : (|TMA.omegaT T s - Real.log (2 * π)| + j) * Real.log T ^ j
      * (1 + |Real.log s - Real.log (2 * π)|) ^ j
      ≤ 5632 * Real.log T ^ j * (1 + |Real.log s|) ^ 4 := by
    calc (|TMA.omegaT T s - Real.log (2 * π)| + j) * Real.log T ^ j
          * (1 + |Real.log s - Real.log (2 * π)|) ^ j
        ≤ (8 * (1 + |Real.log s|) + 3 * (1 + |Real.log s|)) * Real.log T ^ j
          * (8 * (1 + |Real.log s|)) ^ j := by
          gcongr
          linarith
      _ ≤ (8 * (1 + |Real.log s|) + 3 * (1 + |Real.log s|)) * Real.log T ^ j
          * (8 * (1 + |Real.log s|)) ^ 3 := by
          gcongr
          linarith
      _ = 5632 * Real.log T ^ j * (1 + |Real.log s|) ^ 4 := by ring
  calc w.h s / (2 * π) * |(Real.log T + (TMA.omegaT T s - Real.log (2 * π)))
        * (Real.log T + (Real.log s - Real.log (2 * π))) ^ j - Real.log T ^ (j + 1)|
      ≤ w.h s / (2 * π) * (5632 * Real.log T ^ j * (1 + |Real.log s|) ^ 4) := by
        gcongr
        exact h1.trans h2
    _ = 5632 / (2 * π) * (Real.log T ^ j * (w.h s * (1 + |Real.log s|) ^ 4)) := by ring
    _ ≤ 1000 * (Real.log T ^ j * (w.h s * (1 + |Real.log s|) ^ 4)) := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        linarith
    _ = 1000 * Real.log T ^ j * (w.h s * (1 + |Real.log s|) ^ 4) := by ring

theorem abs_moment_pointwise (w : Weight) {T : ℝ} (hT : 4 ≤ T) (s : ℝ) :
    |H0 w T (T * s)| * (1 + |Real.log (|T * s| / (2 * π))| + Real.log T) ^ 3
      ≤ 1500 * Real.log T ^ 4 * (w.h s * (1 + |Real.log s|) ^ 4) := by
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hL0 : 0 ≤ Real.log T := by linarith
  rcases eq_or_ne s 0 with rfl | hs
  · rw [H0_scale w hT0, w.h_zero]
    simp
  have hu0 : 0 ≤ |Real.log s| := abs_nonneg _
  have hAb := abs_A_le (by linarith : (1 : ℝ) ≤ T) hs
  have hBb := abs_B_le s
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hh0 := w.h_nonneg s
  have hLu : Real.log T * 1 ≤ Real.log T * (1 + |Real.log s|) := by gcongr; linarith
  have huL : 1 * (1 + |Real.log s|) ≤ Real.log T * (1 + |Real.log s|) := by gcongr
  rw [H0_scale w hT0, Om0_scale hT0, log_scale hT0 hs, abs_div, abs_mul, abs_of_nonneg hh0,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  have h1 : |Real.log T + (TMA.omegaT T s - Real.log (2 * π))|
      ≤ 9 * (Real.log T * (1 + |Real.log s|)) := by
    calc |Real.log T + (TMA.omegaT T s - Real.log (2 * π))|
        ≤ |Real.log T| + |TMA.omegaT T s - Real.log (2 * π)| := abs_add_le _ _
      _ ≤ Real.log T + 8 * (1 + |Real.log s|) := by
          rw [abs_of_nonneg hL0]
          linarith
      _ ≤ 9 * (Real.log T * (1 + |Real.log s|)) := by linarith
  have h2 : 1 + |Real.log T + (Real.log s - Real.log (2 * π))| + Real.log T
      ≤ 10 * (Real.log T * (1 + |Real.log s|)) := by
    have : |Real.log T + (Real.log s - Real.log (2 * π))|
        ≤ Real.log T + |Real.log s - Real.log (2 * π)| := by
      calc |Real.log T + (Real.log s - Real.log (2 * π))|
          ≤ |Real.log T| + |Real.log s - Real.log (2 * π)| := abs_add_le _ _
        _ = Real.log T + |Real.log s - Real.log (2 * π)| := by rw [abs_of_nonneg hL0]
    linarith
  have h3 : 0 ≤ 1 + |Real.log T + (Real.log s - Real.log (2 * π))| + Real.log T := by
    linarith [abs_nonneg (Real.log T + (Real.log s - Real.log (2 * π)))]
  calc w.h s * |Real.log T + (TMA.omegaT T s - Real.log (2 * π))| / (2 * π)
        * (1 + |Real.log T + (Real.log s - Real.log (2 * π))| + Real.log T) ^ 3
      ≤ w.h s * (9 * (Real.log T * (1 + |Real.log s|))) / (2 * π)
        * (10 * (Real.log T * (1 + |Real.log s|))) ^ 3 := by
        gcongr
    _ = 9000 / (2 * π) * (Real.log T ^ 4 * (w.h s * (1 + |Real.log s|) ^ 4)) := by ring
    _ ≤ 1500 * (Real.log T ^ 4 * (w.h s * (1 + |Real.log s|) ^ 4)) := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        linarith
    _ = 1500 * Real.log T ^ 4 * (w.h s * (1 + |Real.log s|) ^ 4) := by ring

end HB

theorem integrable_H0_log (w : Weight) {T : ℝ} (hT : 0 < T) (p : ℕ) :
    Integrable (fun t : ℝ => H0 w T t * Real.log (|t| / (2 * π)) ^ p) := by
  have hm : Measurable (fun t : ℝ => H0 w T t * Real.log (|t| / (2 * π)) ^ p) :=
    (continuous_H0 w T).measurable.mul
      ((Real.measurable_log.comp ((continuous_abs.measurable).div_const _)).pow_const p)
  rw [← integrable_comp_mul_left_iff _ hT.ne']
  refine ((integrable_h_log w (p + 1)).const_mul
    ((Real.log (1 + T) + 8) / (2 * π) * (|Real.log T| + 8) ^ p)).mono'
    (hm.comp (measurable_const_mul T)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  have hh0 := w.h_nonneg s
  have h1 := HB.abs_Om0_scale_le hT s
  have h2 := HB.abs_log_scale_le hT s
  rw [Real.norm_eq_abs, abs_mul, abs_pow, HB.H0_scale w hT, abs_div, abs_mul,
    abs_of_nonneg hh0, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  calc w.h s * |Om0 (T * s)| / (2 * π) * |Real.log (|T * s| / (2 * π))| ^ p
      ≤ w.h s * ((Real.log (1 + T) + 8) * (1 + |Real.log s|)) / (2 * π)
        * ((|Real.log T| + 8) * (1 + |Real.log s|)) ^ p := by
        have hlT : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
        gcongr
    _ = (Real.log (1 + T) + 8) / (2 * π) * (|Real.log T| + 8) ^ p
        * (w.h s * (1 + |Real.log s|) ^ (p + 1)) := by
        rw [mul_pow, pow_succ]
        ring

theorem integrable_H0 (w : Weight) {T : ℝ} (hT : 0 < T) : Integrable (H0 w T) := by
  simpa using integrable_H0_log w hT 0

theorem integrable_H0_Br (w : Weight) {T : ℝ} (hT : 0 < T) (a b : ℝ) :
    Integrable (fun t : ℝ => H0 w T t * Br (Real.log (|t| / (2 * π))) a b) := by
  have h := ((integrable_H0_log w hT 3).const_mul (1 / 3)).add
    (((integrable_H0_log w hT 2).const_mul (stj 0 - (a + b) / 2)).add
      (((integrable_H0_log w hT 1).const_mul (a * b - stj 0 * (a + b) - 2 * stj 1)).add
        ((integrable_H0_log w hT 0).const_mul
          (a ^ 3 / 6 + b ^ 3 / 6 - a ^ 2 * b / 2 - a * b ^ 2 / 2 + 2 * stj 0 * a * b
            + 2 * stj 1 * (a + b) + 2 * stj 2))))
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [Pi.add_apply]
  rw [Br_expand]
  ring

theorem H0_moment (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ j : ℕ, j ≤ 3 →
    |(∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ j)
        - w.kap1 / (2 * π) * T * Real.log T ^ (j + 1)| ≤ C * T * Real.log T ^ j := by
  refine ⟨1000 * ∫ s : ℝ, w.h s * (1 + |Real.log s|) ^ 4, 4, fun T hT j hj => ?_⟩
  have hT0 : 0 < T := by linarith
  have hint := integrable_H0_log w hT0 j
  have hint' : Integrable
      (fun s : ℝ => H0 w T (T * s) * Real.log (|T * s| / (2 * π)) ^ j) :=
    hint.comp_mul_left' hT0.ne'
  have hmain : Integrable (fun s : ℝ => Real.log T ^ (j + 1) / (2 * π) * w.h s) :=
    w.h_int.const_mul _
  have h1 := norm_integral_le_of_norm_le
    ((integrable_h_log w 4).const_mul (1000 * Real.log T ^ j))
    (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs]
      exact HB.moment_pointwise w hT hj s :
      ∀ᵐ s : ℝ, ‖H0 w T (T * s) * Real.log (|T * s| / (2 * π)) ^ j
        - Real.log T ^ (j + 1) / (2 * π) * w.h s‖
        ≤ 1000 * Real.log T ^ j * (w.h s * (1 + |Real.log s|) ^ 4))
  rw [integral_sub hint' hmain, integral_const_mul, integral_const_mul, Real.norm_eq_abs] at h1
  rw [HB.integral_scale hT0 (fun t : ℝ => H0 w T t * Real.log (|t| / (2 * π)) ^ j)]
  have hk : w.kap1 = ∫ s : ℝ, w.h s := rfl
  rw [hk]
  have e : T * (∫ s : ℝ, H0 w T (T * s) * Real.log (|T * s| / (2 * π)) ^ j)
        - (∫ s : ℝ, w.h s) / (2 * π) * T * Real.log T ^ (j + 1)
      = T * ((∫ s : ℝ, H0 w T (T * s) * Real.log (|T * s| / (2 * π)) ^ j)
        - Real.log T ^ (j + 1) / (2 * π) * ∫ s : ℝ, w.h s) := by ring
  rw [e, abs_mul, abs_of_pos hT0]
  calc T * |(∫ s : ℝ, H0 w T (T * s) * Real.log (|T * s| / (2 * π)) ^ j)
        - Real.log T ^ (j + 1) / (2 * π) * ∫ s : ℝ, w.h s|
      ≤ T * (1000 * Real.log T ^ j * ∫ s : ℝ, w.h s * (1 + |Real.log s|) ^ 4) := by
        gcongr
    _ = 1000 * (∫ s : ℝ, w.h s * (1 + |Real.log s|) ^ 4) * T * Real.log T ^ j := by ring

theorem H0_abs_moment (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    Integrable (fun t : ℝ => |H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3) ∧
    ∫ t : ℝ, |H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3
      ≤ C * T * Real.log T ^ 4 := by
  refine ⟨1500 * ∫ s : ℝ, w.h s * (1 + |Real.log s|) ^ 4, 4, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hm : Measurable
      (fun t : ℝ => |H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3) :=
    (continuous_abs.measurable.comp (continuous_H0 w T).measurable).mul
      (((measurable_const.add (continuous_abs.measurable.comp
        (Real.measurable_log.comp ((continuous_abs.measurable).div_const _)))).add
          measurable_const).pow_const 3)
  have hdom := (integrable_h_log w 4).const_mul (1500 * Real.log T ^ 4)
  have hsc : Integrable (fun s : ℝ =>
      |H0 w T (T * s)| * (1 + |Real.log (|T * s| / (2 * π))| + Real.log T) ^ 3) := by
    refine hdom.mono' (hm.comp (measurable_const_mul T)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => ?_)
    have h3 : 0 ≤ 1 + |Real.log (|T * s| / (2 * π))| + Real.log T := by
      linarith [abs_nonneg (Real.log (|T * s| / (2 * π)))]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg h3 3))]
    exact HB.abs_moment_pointwise w hT s
  refine ⟨(integrable_comp_mul_left_iff _ hT0.ne').mp hsc, ?_⟩
  rw [HB.integral_scale hT0
    (fun t : ℝ => |H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3)]
  calc T * ∫ s : ℝ, |H0 w T (T * s)| * (1 + |Real.log (|T * s| / (2 * π))| + Real.log T) ^ 3
      ≤ T * ∫ s : ℝ, 1500 * Real.log T ^ 4 * (w.h s * (1 + |Real.log s|) ^ 4) :=
        mul_le_mul_of_nonneg_left
          (integral_mono hsc hdom (fun s => HB.abs_moment_pointwise w hT s)) hT0.le
    _ = 1500 * (∫ s : ℝ, w.h s * (1 + |Real.log s|) ^ 4) * T * Real.log T ^ 4 := by
        rw [integral_const_mul]
        ring

end BHB.M2
end
end Src_BHB_MainT2_H0Bounds
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

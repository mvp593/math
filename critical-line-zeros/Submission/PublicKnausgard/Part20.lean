/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part19
import Lean
section Src_LowBand_Smooth

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

theorem smooth_one (w : Weight) : ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y →
    Summable (fun j : ℕ => BHB.MT.Hsym w.h (j / Y)) ∧
    |∑' j : ℕ, BHB.MT.Hsym w.h (j / Y) - w.kap1 * Y| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := BHB.MT.tameBy_Hsym w
  obtain ⟨A, hA⟩ := BHB.MT.smooth_sum
  refine ⟨|A| * C₀, fun Y hY => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hu : (0 : ℝ) < 1 / Y := by positivity
  have he : (fun j : ℕ => BHB.MT.Hsym w.h (j / Y)) = fun j : ℕ => BHB.MT.Hsym w.h (j * (1 / Y)) := by
    funext j; rw [mul_one_div]
  rw [he]
  refine ⟨BHB.MT.SM1.summable_scale hC₀ hu, ?_⟩
  have h := hA _ _ hC₀ (1 / Y) hu
  rw [BHB.MT.kapF_Hsym, div_div_eq_mul_div, div_one] at h
  refine h.trans (SmoothAux.le_absC hC₀.nonneg (le_min hu.le (by positivity)) ((min_le_left _ _).trans ?_))
  rw [div_le_one hY0]; exact hY

theorem smooth_log (w : Weight) : ∃ βL C : ℝ, ∀ Y : ℝ, 1 ≤ Y →
    Summable (fun j : ℕ => Real.log j * BHB.MT.Hsym w.h (j / Y)) ∧
    |∑' j : ℕ, Real.log j * BHB.MT.Hsym w.h (j / Y) - w.kap1 * Y * (Real.log Y + βL)| ≤ C * (1 + Real.log Y) := by
  obtain ⟨C₀, hC₀⟩ := BHB.MT.tameBy_Hsym w
  obtain ⟨A, hA⟩ := BHB.MT.smooth_sum_log
  have hk : 1 ≤ w.kap1 := BHB.Final.one_le_kap1 w.toHeightWeight
  refine ⟨BHB.MT.mom1 (BHB.MT.Hsym w.h) / w.kap1, |A| * C₀, fun Y hY => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hu : (0 : ℝ) < 1 / Y := by positivity
  have hu1 : 1 / Y ≤ 1 := by rw [div_le_one hY0]; exact hY
  have he : (fun j : ℕ => Real.log j * BHB.MT.Hsym w.h (j / Y))
      = fun j : ℕ => BHB.MT.Hsym w.h (j * (1 / Y)) * Real.log j := by
    funext j; rw [mul_one_div, mul_comm]
  rw [he]
  refine ⟨hC₀.summable_mul hu BHB.MT.SM2.abs_log_nat_le, ?_⟩
  have h := hA _ _ hC₀ (1 / Y) hu hu1
  rw [BHB.MT.kapF_Hsym] at h
  have hk0 : w.kap1 ≠ 0 := by linarith
  have e1 : (BHB.MT.mom1 (BHB.MT.Hsym w.h) - w.kap1 * Real.log (1 / Y)) / (1 / Y)
      = w.kap1 * Y * (Real.log Y + BHB.MT.mom1 (BHB.MT.Hsym w.h) / w.kap1) := by
    rw [one_div, Real.log_inv]; field_simp; ring
  have e2 : Real.log (2 / (1 / Y)) = Real.log 2 + Real.log Y := by
    rw [div_div_eq_mul_div, div_one, Real.log_mul two_ne_zero hY0.ne']
  rw [e1, e2] at h
  refine h.trans ?_
  have ht0 : 0 ≤ Real.log 2 + Real.log Y := by
    have := Real.log_nonneg hY; have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); linarith
  have ht1 : Real.log 2 + Real.log Y ≤ 1 + Real.log Y := by linarith [Real.log_two_lt_d9]
  calc A * C₀ * (1 / Y) * (Real.log 2 + Real.log Y) ≤ |A| * C₀ * (Real.log 2 + Real.log Y) :=
        mul_le_mul_of_nonneg_right (SmoothAux.le_absC hC₀.nonneg hu.le hu1) ht0
    _ ≤ |A| * C₀ * (1 + Real.log Y) :=
        mul_le_mul_of_nonneg_left ht1 (mul_nonneg (abs_nonneg A) hC₀.nonneg)

theorem smooth_val (w : Weight) : ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → ∀ q : ℕ, q.Prime →
    Summable (fun j : ℕ => (padicValNat q j : ℝ) * BHB.MT.Hsym w.h (j / Y)) ∧
    |∑' j : ℕ, (padicValNat q j : ℝ) * BHB.MT.Hsym w.h (j / Y) - w.kap1 * Y / ((q : ℝ) - 1)|
      ≤ C * (1 + Real.log Y) := by
  obtain ⟨C₀, hC₀⟩ := BHB.MT.tameBy_Hsym w
  obtain ⟨A, hA⟩ := BHB.MT.smooth_sum
  refine ⟨2 * (|A| * C₀), fun Y hY q hq => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hu : (0 : ℝ) < 1 / Y := by positivity
  have hC := hC₀.nonneg
  have hq2 : 2 ≤ q := hq.two_le
  have hq2' : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hq0 : (0 : ℝ) < q := by linarith
  have : Fact q.Prime := ⟨hq⟩
  set H := BHB.MT.Hsym w.h with hHdef

  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ → ℝ, g = fun a j => if q ^ (a + 1) ∣ j then 1 * H (j * (1 / Y)) else 0 :=
    ⟨_, rfl⟩
  have hg0 : ∀ a j, 0 ≤ g a j := by
    intro a j
    simp only [hg]
    split_ifs
    · rw [one_mul]; exact SmoothAux.Hsym_nonneg w _
    · exact le_rfl

  have hrow : ∀ a : ℕ, Summable (g a) ∧
      ∑' j, g a j = ∑' i : ℕ, H (i * ((q : ℝ) ^ (a + 1) * (1 / Y))) := by
    intro a
    have h := BHB.MT.SM1.tsum_dvd hC₀ hu (e := q ^ (a + 1)) (Nat.one_le_pow _ _ hq.pos) 1
    simp only [hg]
    refine ⟨h.1, ?_⟩
    rw [h.2, one_mul]
    push_cast
    rfl

  have hcol : ∀ j : ℕ, HasSum (fun a => g a j) ((padicValNat q j : ℝ) * H (j / Y)) := by
    intro j
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      have e : (fun a => g a 0) = fun _ => (0 : ℝ) := by
        funext a
        simp only [hg, hHdef, Nat.cast_zero, zero_mul, BHB.MT.Hsym_zero, mul_zero, ite_self]
      rw [e]
      simp
    · have hj0 : j ≠ 0 := hpos.ne'
      have hsupp : ∀ a ∉ Finset.range (padicValNat q j), g a j = 0 := by
        intro a ha
        simp only [Finset.mem_range, not_lt] at ha
        simp only [hg]
        rw [if_neg]
        rw [padicValNat_dvd_iff_le hj0]
        omega
      have hin : ∀ a ∈ Finset.range (padicValNat q j), g a j = H (j / Y) := by
        intro a ha
        simp only [Finset.mem_range] at ha
        simp only [hg]
        rw [if_pos ((padicValNat_dvd_iff_le hj0).2 (by omega)), one_mul, mul_one_div]
      have h : HasSum (fun a => g a j) (∑ a ∈ Finset.range (padicValNat q j), g a j) :=
        hasSum_sum_of_ne_finset_zero hsupp
      rw [Finset.sum_congr rfl hin, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
      exact h

  have hRa : ∀ a : ℕ, |∑' i : ℕ, H (i * ((q : ℝ) ^ (a + 1) * (1 / Y))) - w.kap1 * (Y / (q : ℝ) ^ (a + 1))|
      ≤ |A| * C₀ * min 1 (Y / (q : ℝ) ^ (a + 1)) := by
    intro a
    have hu' : 0 < (q : ℝ) ^ (a + 1) * (1 / Y) := by positivity
    have h := hA _ _ hC₀ _ hu'
    rw [BHB.MT.kapF_Hsym] at h
    have e1 : w.kap1 / ((q : ℝ) ^ (a + 1) * (1 / Y)) = w.kap1 * (Y / (q : ℝ) ^ (a + 1)) := by
      field_simp
    have e2 : 1 / ((q : ℝ) ^ (a + 1) * (1 / Y)) = Y / (q : ℝ) ^ (a + 1) := by field_simp
    rw [e1, e2] at h
    refine h.trans ?_
    have hm0 : 0 ≤ min ((q : ℝ) ^ (a + 1) * (1 / Y)) (Y / (q : ℝ) ^ (a + 1)) :=
      le_min hu'.le (by positivity)
    have hm1 : min ((q : ℝ) ^ (a + 1) * (1 / Y)) (Y / (q : ℝ) ^ (a + 1))
        ≤ min 1 (Y / (q : ℝ) ^ (a + 1)) := by
      refine le_min ?_ (min_le_right _ _)
      rcases le_total ((q : ℝ) ^ (a + 1) * (1 / Y)) 1 with h1 | h1
      · exact (min_le_left _ _).trans h1
      · refine (min_le_right _ _).trans ?_
        rw [div_le_one (by positivity)]
        rw [mul_one_div, one_le_div hY0] at h1
        exact h1
    calc A * C₀ * min ((q : ℝ) ^ (a + 1) * (1 / Y)) (Y / (q : ℝ) ^ (a + 1))
        ≤ |A| * C₀ * min ((q : ℝ) ^ (a + 1) * (1 / Y)) (Y / (q : ℝ) ^ (a + 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self A) hC) hm0
      _ ≤ |A| * C₀ * min 1 (Y / (q : ℝ) ^ (a + 1)) :=
          mul_le_mul_of_nonneg_left hm1 (mul_nonneg (abs_nonneg _) hC)

  have hM : HasSum (fun a : ℕ => w.kap1 * (Y / (q : ℝ) ^ (a + 1))) (w.kap1 * Y / ((q : ℝ) - 1)) := by
    have hr0 : (0 : ℝ) ≤ 1 / q := by positivity
    have hr1 : (1 : ℝ) / q < 1 := by rw [div_lt_one hq0]; linarith
    have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (w.kap1 * Y / q)
    have e : (fun a : ℕ => w.kap1 * (Y / (q : ℝ) ^ (a + 1)))
        = fun a : ℕ => w.kap1 * Y / q * (1 / (q : ℝ)) ^ a := by
      funext a
      rw [one_div_pow, pow_succ]
      field_simp
    rw [e]
    have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
    have e2 : (1 : ℝ) - 1 / q = (q - 1) / q := by field_simp
    have e3 : w.kap1 * Y / ((q : ℝ) - 1) = w.kap1 * Y / q * (1 - 1 / (q : ℝ))⁻¹ := by
      rw [e2, inv_div]
      field_simp
    rw [e3]
    exact h

  obtain ⟨hEs, hEb⟩ := SmoothAux.sum_min_geom hY hq2
  have hD : Summable (fun a : ℕ => ∑' i : ℕ, H (i * ((q : ℝ) ^ (a + 1) * (1 / Y)))
      - w.kap1 * (Y / (q : ℝ) ^ (a + 1))) :=
    Summable.of_norm_bounded (hEs.mul_left (|A| * C₀)) (fun a => by
      rw [Real.norm_eq_abs]; exact hRa a)
  have hR : Summable (fun a : ℕ => ∑' i : ℕ, H (i * ((q : ℝ) ^ (a + 1) * (1 / Y)))) :=
    (hD.add hM.summable).congr (fun a => by ring)

  have hU : Summable (Function.uncurry g) := by
    show Summable (fun p : ℕ × ℕ => g p.1 p.2)
    rw [summable_prod_of_nonneg (fun p => hg0 p.1 p.2)]
    exact ⟨fun a => (hrow a).1, hR.congr (fun a => ((hrow a).2).symm)⟩
  have hswap := hU.tsum_comm' (fun a => (hrow a).1) (fun j => (hcol j).summable)
  have hval : ∑' j : ℕ, (padicValNat q j : ℝ) * H (j / Y)
      = ∑' a : ℕ, ∑' i : ℕ, H (i * ((q : ℝ) ^ (a + 1) * (1 / Y))) := by
    calc ∑' j : ℕ, (padicValNat q j : ℝ) * H (j / Y) = ∑' j : ℕ, ∑' a : ℕ, g a j :=
          tsum_congr (fun j => (hcol j).tsum_eq.symm)
      _ = ∑' a : ℕ, ∑' j : ℕ, g a j := hswap
      _ = ∑' a : ℕ, ∑' i : ℕ, H (i * ((q : ℝ) ^ (a + 1) * (1 / Y))) :=
          tsum_congr (fun a => (hrow a).2)
  constructor
  · have hU' : Summable (Function.uncurry g ∘ Prod.swap) := hU.comp_injective Prod.swap_injective
    have hU'' : Summable (fun p : ℕ × ℕ => g p.2 p.1) := hU'
    exact hU''.prod.congr (fun j => (hcol j).tsum_eq)
  · rw [hval, ← hM.tsum_eq, ← hR.tsum_sub hM.summable]
    have hb := tsum_of_norm_bounded (hEs.mul_left (|A| * C₀)).hasSum (fun a => by
      rw [Real.norm_eq_abs]; exact hRa a)
    rw [Real.norm_eq_abs] at hb
    refine hb.trans ?_
    rw [tsum_mul_left]
    calc |A| * C₀ * ∑' a : ℕ, min 1 (Y / (q : ℝ) ^ (a + 1)) ≤ |A| * C₀ * (2 * (1 + Real.log Y)) :=
          mul_le_mul_of_nonneg_left hEb (mul_nonneg (abs_nonneg _) hC)
      _ = 2 * (|A| * C₀) * (1 + Real.log Y) := by ring

theorem smooth_kap2 (hRH : RiemannHypothesis) (w : Weight) : ∃ β₀ β₁ C : ℝ, ∀ Y : ℝ, 1 ≤ Y →
    Summable (fun j : ℕ => BHB.MT.kap2 j * BHB.MT.Hsym w.h (j / Y)) ∧
    |∑' j : ℕ, BHB.MT.kap2 j * BHB.MT.Hsym w.h (j / Y) - w.kap1 * Y * Qpoly β₀ β₁ (Real.log Y)|
      ≤ C * Y ^ (1 - δ) := by
  obtain ⟨b, c, D, hD, hK⟩ := ReflectedPrincipal.kap2_summatory_of_RH hRH
  obtain ⟨C₀, hC₀⟩ := BHB.MT.tameBy_Hsym w
  have hk : 1 ≤ w.kap1 := BHB.Final.one_le_kap1 w.toHeightWeight
  have hk0 : w.kap1 ≠ 0 := by linarith
  refine ⟨(SmoothAux.mom2 (BHB.MT.Hsym w.h) / 2 + (b + 1) * BHB.MT.mom1 (BHB.MT.Hsym w.h)) / w.kap1 + b + c,
    BHB.MT.mom1 (BHB.MT.Hsym w.h) / w.kap1 + b + 1,
    |c| * C₀ + C₀ * (2 + |b + 1| + |b + c|) + D * C₀, fun Y hY => ?_⟩
  obtain ⟨hs, hb⟩ := SmoothAux.kap2_general hC₀ hD hK hY
  refine ⟨hs, ?_⟩
  rw [BHB.MT.kapF_Hsym] at hb
  have e : w.kap1 * Y * Qpoly
      ((SmoothAux.mom2 (BHB.MT.Hsym w.h) / 2 + (b + 1) * BHB.MT.mom1 (BHB.MT.Hsym w.h)) / w.kap1 + b + c)
      (BHB.MT.mom1 (BHB.MT.Hsym w.h) / w.kap1 + b + 1) (Real.log Y)
      = Y * ((Real.log Y ^ 2 / 2 + (b + 1) * Real.log Y + (b + c)) * w.kap1
        + (Real.log Y + b + 1) * BHB.MT.mom1 (BHB.MT.Hsym w.h) + SmoothAux.mom2 (BHB.MT.Hsym w.h) / 2) := by
    unfold Qpoly
    field_simp
    ring
  rw [e]
  exact hb

theorem smooth_sums (hRH : RiemannHypothesis) (w : Weight) : ∃ β : Betas, SmoothSums w β := by
  obtain ⟨β₀, β₁, C₁, h₁⟩ := smooth_kap2 hRH w
  obtain ⟨βL, C₂, h₂⟩ := smooth_log w
  exact ⟨⟨β₀, β₁, βL⟩, ⟨⟨C₁, h₁⟩, smooth_one w, ⟨C₂, h₂⟩, smooth_val w⟩⟩

end LowBand
end
end Src_LowBand_Smooth

section Src_LowBand_PerK

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

namespace PerKAux

theorem acoefV_eq {k p : ℕ} (hk : 0 < k) (hp : 0 < p) (M : ℕ) :
    acoefV k p M = BHB.MT.kap2 M + (Real.log p - Real.log k) * Real.log M := by
  have hk₀ : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hp₀ : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [acoefV, BHB.MT.kap2, ← ArithmeticFunction.vonMangoldt_sum (n := M), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn₀ : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hn).ne'
  rw [Real.log_div (mul_ne_zero hn₀ hp₀) hk₀, Real.log_mul hn₀ hp₀]
  ring

theorem tsum_eq_Iper (w : Weight) {T : ℝ} (hT : 0 < T) {k p : ℕ} (hk : 0 < k) (hp : 0 < p)
    (hsq : Squarefree k) :
    ∑' M : ℕ, (acoefV k p M : ℂ) * wmean w.h T ((M:ℝ) * p / k) (rmean k (M * p)) =
      ((Iper w (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k) : ℝ) : ℂ) := by
  rw [Iper, Complex.ofReal_tsum]
  refine tsum_congr fun M => ?_
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have harg : 2 * π * ((M:ℝ) * p / k) / T = (M:ℝ) / (k * T / (2 * π * p)) := by
    field_simp
  rw [BHB.MT.rmean_mul_right hsq, Nat.gcd_comm, wmean, harg, acoefV_eq hk hp, BHB.MT.Hsym]
  unfold kred
  push_cast
  ring

end PerKAux

theorem MainV_eq_Iper (w : Weight) (D : Data) : ∃ T₀ : ℝ, ∀ T ≥ T₀, MainV w D T = ((∑ p ∈ D.S T, D.v T p *
    ∑ k ∈ Krange D.θ T, D.b T k / k * Iper w (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k) : ℝ) : ℂ) := by
  refine ⟨2, fun T hT => ?_⟩
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  rw [MainV_eq_perp D w hT1, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpP : p.Prime := ((mem_S_iff D hT1).1 hp).1
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 0 < k := by
    simp only [Krange, Finset.mem_Icc] at hk
    exact hk.1
  rw [Complex.ofReal_mul]
  by_cases hsq : Squarefree k
  · rw [PerKAux.tsum_eq_Iper w hT0 hk1 hpP.pos hsq]
  · rw [b_eq_zero_of_not_squarefree D hsq]
    simp

namespace PerKAux

theorem sum_mul_moebius_div {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (d : ℝ) * (ArithmeticFunction.moebius (n / d) : ℝ) = (Nat.totient n : ℝ) := by
  have h : ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℝ) * (x.2 : ℝ) =
      (Nat.totient n : ℝ) :=
    (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
      (f := fun n => (Nat.totient n : ℝ)) (g := fun n => (n : ℝ))).1 (fun m _ => by
        show ∑ i ∈ m.divisors, (Nat.totient i : ℝ) = (m : ℝ)
        exact_mod_cast Nat.sum_totient m) n hn
  rw [← h, Nat.sum_divisorsAntidiagonal' (fun a b => (ArithmeticFunction.moebius a : ℝ) * (b : ℝ))]
  exact Finset.sum_congr rfl fun d _ => mul_comm _ _

end PerKAux

theorem rmean_ramanujan {K : ℕ} (hK : Squarefree K) (M : ℕ) :
    rmean K M = (∑ d ∈ K.divisors, if d ∣ M then (d : ℝ) * (ArithmeticFunction.moebius (K / d) : ℝ) else 0)
      / (Nat.totient K : ℝ) := by
  have hK0 : K ≠ 0 := hK.ne_zero
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd K M := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = K / g := ⟨_, rfl⟩
  have hgK : g ∣ K := hg ▸ Nat.gcd_dvd_left K M
  have hKgh : K = g * h := by rw [hh, Nat.mul_div_cancel' hgK]
  have hg0 : 0 < g := hg ▸ Nat.gcd_pos_of_pos_left M (Nat.pos_of_ne_zero hK0)
  have hsq : Squarefree (g * h) := by rw [← hKgh]; exact hK
  have hcop : Nat.Coprime g h := (Nat.squarefree_mul_iff.1 hsq).1
  have hfil : K.divisors.filter (· ∣ M) = g.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, hg, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h3⟩, Nat.gcd_ne_zero_left h2⟩
    · rintro ⟨⟨h1, h3⟩, _⟩
      exact ⟨⟨h1, hK0⟩, h3⟩
  rw [← Finset.sum_filter, hfil]
  have hsum : ∑ d ∈ g.divisors, (d : ℝ) * (ArithmeticFunction.moebius (K / d) : ℝ)
      = (ArithmeticFunction.moebius h : ℝ) * (Nat.totient g : ℝ) := by
    rw [← PerKAux.sum_mul_moebius_div hg0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hKd : K / d = (g / d) * h := by
      rw [hKgh, Nat.mul_comm g h, Nat.mul_div_assoc h hdg, Nat.mul_comm]
    have hcop' : Nat.Coprime (g / d) h := Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hdg) hcop
    rw [hKd, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop']
    push_cast
    ring
  rw [hsum]
  have hφ : (Nat.totient K : ℝ) = (Nat.totient g : ℝ) * (Nat.totient h : ℝ) := by
    rw [hKgh, Nat.totient_mul hcop]
    push_cast
    ring
  have hg' : (Nat.totient g : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hg0).ne'
  have hKg : K / Nat.gcd K M = h := by rw [← hg, hh]
  rw [rmean, hKg, hφ]
  field_simp

theorem kap2_mul_sqfree {d j : ℕ} (hd : Squarefree d) (hj : 1 ≤ j) :
    BHB.MT.kap2 (d * j) = BHB.MT.kap2 j + ∑ q ∈ d.primeFactors, Real.log q ^ 2 * (1 + padicValNat q j) := by
  have h := BHB.MT.acoef_mul_sqfree (k := 1) (l := d) (m := j) le_rfl hd hj
  have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne_zero
  have hj0 : (j:ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hj)
  have hac : BHB.acoef (1 * d) (d * j) = BHB.MT.kap2 (d * j) - Real.log d * Real.log ((d:ℝ) * j) := by
    rw [BHB.acoef, BHB.MT.kap2, one_mul, ← Nat.cast_mul,
      ← ArithmeticFunction.vonMangoldt_sum (n := d * j), Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hn).ne'
    rw [Real.log_div hn0 hd0]
    ring
  rw [hac] at h
  simp only [Nat.cast_one, one_mul] at h
  rw [Real.log_mul hd0 hj0] at h
  have hsum : ∑ q ∈ d.primeFactors, (1 + (padicValNat q j : ℝ)) * Real.log q ^ 2 =
      ∑ q ∈ d.primeFactors, Real.log q ^ 2 * (1 + padicValNat q j) :=
    Finset.sum_congr rfl fun q _ => mul_comm _ _
  rw [hsum] at h
  linarith

namespace PerKAux

theorem sum_log_sq_le {d : ℕ} (hd : d ≠ 0) :
    ∑ q ∈ d.primeFactors, Real.log q ^ 2 ≤ Real.log d ^ 2 := by
  have hnn : ∀ q ∈ d.primeFactors, 0 ≤ Real.log q := fun q hq =>
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le)
  have hsum : ∑ q ∈ d.primeFactors, Real.log q ≤ Real.log d := by
    rw [← Real.log_prod (fun q hq => by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero)]
    apply Real.log_le_log (Finset.prod_pos fun q hq => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos)
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.prod_primeFactors_dvd d)
  have hS0 : 0 ≤ ∑ q ∈ d.primeFactors, Real.log q := Finset.sum_nonneg hnn
  calc ∑ q ∈ d.primeFactors, Real.log q ^ 2
      ≤ ∑ q ∈ d.primeFactors, Real.log q * ∑ q ∈ d.primeFactors, Real.log q := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hnn hq) (hnn q hq)
    _ = (∑ q ∈ d.primeFactors, Real.log q) ^ 2 := by rw [← Finset.sum_mul, sq]
    _ ≤ Real.log d ^ 2 := pow_le_pow_left₀ hS0 hsum 2

theorem dtau_two_eq (K : ℕ) : BHB.Arith.dtau 2 K = (K.divisors.card : ℝ) := by
  rw [show BHB.Arith.dtau 2 K = ∑ d ∈ K.divisors, BHB.Arith.dtau 1 d from rfl,
    Finset.sum_congr rfl fun d hd => BHB.Arith.dtau_one (Nat.pos_of_mem_divisors hd).ne']
  simp

theorem prod3_le {x y z X Y Z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hX : x ≤ X) (hY : y ≤ Y)
    (hZ : z ≤ Z) : x * y * z ≤ X * Y * Z := by
  have hX0 : 0 ≤ X := le_trans hx hX
  have hY0 : 0 ≤ Y := le_trans hy hY
  exact mul_le_mul (mul_le_mul hX hY hy hX0) hZ hz (mul_nonneg hX0 hY0)

theorem poly_bound {a b z C1 Cv CL : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (h1 : 0 ≤ C1)
    (hv : 0 ≤ Cv) (hL : 0 ≤ CL) :
    a ^ 2 * (C1 + Cv * (1 + b)) + z * a * C1 + z * (CL * (1 + b)) ≤
      (2 * C1 + Cv + CL) * ((1 + z) * (1 + b) ^ 2 * (1 + a) ^ 2) := by
  have hA1 : (1:ℝ) ≤ (1 + a) ^ 2 := by nlinarith
  have hAa : a ≤ (1 + a) ^ 2 := by nlinarith
  have hAa2 : a ^ 2 ≤ (1 + a) ^ 2 := by nlinarith
  have hB1 : 1 + b ≤ (1 + b) ^ 2 := by nlinarith
  have hB1' : (1:ℝ) ≤ (1 + b) ^ 2 := by nlinarith
  have p1 : 1 * 1 * a ^ 2 ≤ (1 + z) * (1 + b) ^ 2 * (1 + a) ^ 2 :=
    prod3_le (by norm_num) (by norm_num) (sq_nonneg _) (by linarith) hB1' hAa2
  have p2 : 1 * (1 + b) * a ^ 2 ≤ (1 + z) * (1 + b) ^ 2 * (1 + a) ^ 2 :=
    prod3_le (by norm_num) (by linarith) (sq_nonneg _) (by linarith) hB1 hAa2
  have p3 : z * 1 * a ≤ (1 + z) * (1 + b) ^ 2 * (1 + a) ^ 2 :=
    prod3_le hz (by norm_num) ha (by linarith) hB1' hAa
  have p4 : z * (1 + b) * 1 ≤ (1 + z) * (1 + b) ^ 2 * (1 + a) ^ 2 :=
    prod3_le hz (by linarith) (by norm_num) (by linarith) hB1 hA1
  have q1 := mul_le_mul_of_nonneg_left p1 h1
  have q2 := mul_le_mul_of_nonneg_left p2 hv
  have q3 := mul_le_mul_of_nonneg_left p3 h1
  have q4 := mul_le_mul_of_nonneg_left p4 hL
  have e : a ^ 2 * (C1 + Cv * (1 + b)) + z * a * C1 + z * (CL * (1 + b)) =
      C1 * (1 * 1 * a ^ 2) + Cv * (1 * (1 + b) * a ^ 2) + C1 * (z * 1 * a) + CL * (z * (1 + b) * 1) := by
    ring
  rw [e]
  linarith

theorem sum_powerset_neg_one {s : Finset ℕ} (hs : s ≠ ∅) : ∑ t ∈ s.powerset, (-1:ℝ) ^ t.card = 0 := by
  have h := Finset.sum_powerset_neg_one_pow_card (x := s)
  rw [if_neg hs] at h
  exact_mod_cast h

theorem hasSum_d (w : Weight) {d : ℕ} (hd : Squarefree d) (hd0 : 0 < d) {Y : ℝ} (hY : 0 < Y) (c : ℝ)
    (hH0 : BHB.MT.Hsym w.h 0 = 0) {Sk S1 SL : ℝ} {Sv : ℕ → ℝ}
    (hk : HasSum (fun j : ℕ => BHB.MT.kap2 j * BHB.MT.Hsym w.h (j / (Y / d))) Sk)
    (h1 : HasSum (fun j : ℕ => BHB.MT.Hsym w.h (j / (Y / d))) S1)
    (hL : HasSum (fun j : ℕ => Real.log j * BHB.MT.Hsym w.h (j / (Y / d))) SL)
    (hv : ∀ q ∈ d.primeFactors,
      HasSum (fun j : ℕ => (padicValNat q j : ℝ) * BHB.MT.Hsym w.h (j / (Y / d))) (Sv q)) :
    HasSum (fun M : ℕ => if d ∣ M then (BHB.MT.kap2 M + c * Real.log M) * BHB.MT.Hsym w.h (M / Y) else 0)
      (Sk + ∑ q ∈ d.primeFactors, Real.log q ^ 2 * (S1 + Sv q) + c * Real.log d * S1 + c * SL) := by
  have hinj : Function.Injective (fun j : ℕ => d * j) := fun a b hab => Nat.eq_of_mul_eq_mul_left hd0 hab
  refine (hinj.hasSum_iff ?_).1 ?_
  · intro M hM
    exact if_neg (fun ⟨j, hj⟩ => hM ⟨j, hj.symm⟩)
  have hB : HasSum (fun j : ℕ => ∑ q ∈ d.primeFactors, Real.log q ^ 2 *
      (BHB.MT.Hsym w.h (j / (Y / d)) + (padicValNat q j : ℝ) * BHB.MT.Hsym w.h (j / (Y / d))))
      (∑ q ∈ d.primeFactors, Real.log q ^ 2 * (S1 + Sv q)) :=
    hasSum_sum fun q hq => (h1.add (hv q hq)).mul_left _
  have hC := h1.mul_left (c * Real.log d)
  have hD := hL.mul_left c
  convert ((hk.add hB).add hC).add hD using 1
  funext j
  simp only [Function.comp, if_pos (dvd_mul_right d j)]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hH0]
  · have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
    have hjR : (j:ℝ) ≠ 0 := by exact_mod_cast hj.ne'
    have harg : ((d * j : ℕ) : ℝ) / Y = (j : ℝ) / (Y / d) := by
      push_cast
      field_simp
    have hlog : Real.log ((d * j : ℕ) : ℝ) = Real.log d + Real.log j := by
      push_cast
      exact Real.log_mul hdR hjR
    rw [kap2_mul_sqfree hd hj, harg, hlog]
    have hs : (∑ q ∈ d.primeFactors, Real.log q ^ 2 * (1 + (padicValNat q j : ℝ))) *
        BHB.MT.Hsym w.h (j / (Y / d)) = ∑ q ∈ d.primeFactors, Real.log q ^ 2 *
        (BHB.MT.Hsym w.h (j / (Y / d)) + (padicValNat q j : ℝ) * BHB.MT.Hsym w.h (j / (Y / d))) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by ring
    linear_combination hs

theorem err_d {κ β₀ β₁ βL Y c Cκ C1 CL Cv Sk S1 SL : ℝ} {K d : ℕ} {Sv : ℕ → ℝ}
    (hd0 : 0 < d) (hdK : d ≤ K) (hKY : (K:ℝ) ≤ Y)
    (ek : |Sk - κ * (Y / d) * Qpoly β₀ β₁ (Real.log (Y / d))| ≤ Cκ * (Y / d) ^ (1 - δ))
    (e1 : |S1 - κ * (Y / d)| ≤ C1)
    (eL : |SL - κ * (Y / d) * (Real.log (Y / d) + βL)| ≤ CL * (1 + Real.log (Y / d)))
    (ev : ∀ q ∈ d.primeFactors, |Sv q - κ * (Y / d) / ((q:ℝ) - 1)| ≤ Cv * (1 + Real.log (Y / d))) :
    (d:ℝ) * |(Sk + ∑ q ∈ d.primeFactors, Real.log q ^ 2 * (S1 + Sv q) + c * Real.log d * S1 + c * SL)
        - κ * (Y / d) * (Qpoly β₀ β₁ (Real.log Y - Real.log d) + Aadd d + c * (Real.log Y + βL))|
      ≤ |Cκ| * ((K:ℝ) ^ δ * Y ^ (1 - δ)) +
        (2 * |C1| + |Cv| + |CL|) * (K * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2) := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd0
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd0
  have hdK' : (d:ℝ) ≤ K := by exact_mod_cast hdK
  have hY1 : (1:ℝ) ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hYd1 : 1 ≤ Y / d := by rw [le_div_iff₀ hdpos]; linarith
  have hYdY : Y / d ≤ Y := div_le_self hY0.le hd1
  set Yd := Y / (d:ℝ) with hYd_def
  have hlogYd : Real.log Yd = Real.log Y - Real.log d := Real.log_div hY0.ne' hdpos.ne'
  have hlYd0 : 0 ≤ Real.log Yd := Real.log_nonneg hYd1
  have hlYdY : Real.log Yd ≤ Real.log Y := Real.log_le_log (by linarith) hYdY
  have hlY0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hld0 : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hldK : Real.log d ≤ Real.log K := Real.log_le_log hdpos hdK'
  have hlK0 : 0 ≤ Real.log K := le_trans hld0 hldK
  have hsqK : ∑ q ∈ d.primeFactors, Real.log q ^ 2 ≤ Real.log K ^ 2 :=
    le_trans (sum_log_sq_le hd0.ne') (pow_le_pow_left₀ hld0 hldK 2)

  have hAq : κ * Yd * Aadd d =
      ∑ q ∈ d.primeFactors, Real.log q ^ 2 * (κ * Yd + κ * Yd / ((q:ℝ) - 1)) := by
    unfold Aadd
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : (q:ℝ) - 1 ≠ 0 := by
      have h := (Nat.prime_of_mem_primeFactors hq).one_lt
      have : (1:ℝ) < q := by exact_mod_cast h
      linarith
    field_simp
    ring
  have hsplit : ∑ q ∈ d.primeFactors, Real.log q ^ 2 * ((S1 - κ * Yd) + (Sv q - κ * Yd / ((q:ℝ) - 1)))
      = ∑ q ∈ d.primeFactors, Real.log q ^ 2 * (S1 + Sv q) -
        ∑ q ∈ d.primeFactors, Real.log q ^ 2 * (κ * Yd + κ * Yd / ((q:ℝ) - 1)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hdec : (Sk + ∑ q ∈ d.primeFactors, Real.log q ^ 2 * (S1 + Sv q) + c * Real.log d * S1 + c * SL)
        - κ * Yd * (Qpoly β₀ β₁ (Real.log Y - Real.log d) + Aadd d + c * (Real.log Y + βL))
      = (Sk - κ * Yd * Qpoly β₀ β₁ (Real.log Yd))
        + ∑ q ∈ d.primeFactors, Real.log q ^ 2 * ((S1 - κ * Yd) + (Sv q - κ * Yd / ((q:ℝ) - 1)))
        + c * Real.log d * (S1 - κ * Yd) + c * (SL - κ * Yd * (Real.log Yd + βL)) := by
    rw [hsplit, hlogYd]
    linear_combination (-1:ℝ) * hAq
  rw [hdec]

  have hT1 : |Sk - κ * Yd * Qpoly β₀ β₁ (Real.log Yd)| ≤ |Cκ| * Yd ^ (1 - δ) :=
    le_trans ek (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _))
  have hC1 : |S1 - κ * Yd| ≤ |C1| := le_trans e1 (le_abs_self _)
  have hlin : ∀ C : ℝ, C * (1 + Real.log Yd) ≤ |C| * (1 + Real.log Y) := fun C =>
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
  have hTL : |SL - κ * Yd * (Real.log Yd + βL)| ≤ |CL| * (1 + Real.log Y) := le_trans eL (hlin CL)
  have hTq : ∀ q ∈ d.primeFactors, |Sv q - κ * Yd / ((q:ℝ) - 1)| ≤ |Cv| * (1 + Real.log Y) :=
    fun q hq => le_trans (ev q hq) (hlin Cv)
  have hT2 : |∑ q ∈ d.primeFactors, Real.log q ^ 2 * ((S1 - κ * Yd) + (Sv q - κ * Yd / ((q:ℝ) - 1)))|
      ≤ Real.log K ^ 2 * (|C1| + |Cv| * (1 + Real.log Y)) := by
    calc _ ≤ ∑ q ∈ d.primeFactors,
          |Real.log q ^ 2 * ((S1 - κ * Yd) + (Sv q - κ * Yd / ((q:ℝ) - 1)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ d.primeFactors, Real.log q ^ 2 * (|C1| + |Cv| * (1 + Real.log Y)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (le_trans (abs_add_le _ _) (add_le_add hC1 (hTq q hq)))
            (sq_nonneg _)
      _ = (∑ q ∈ d.primeFactors, Real.log q ^ 2) * (|C1| + |Cv| * (1 + Real.log Y)) := by
          rw [Finset.sum_mul]
      _ ≤ Real.log K ^ 2 * (|C1| + |Cv| * (1 + Real.log Y)) :=
          mul_le_mul_of_nonneg_right hsqK (by positivity)
  have hT3 : |c * Real.log d * (S1 - κ * Yd)| ≤ |c| * Real.log K * |C1| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hld0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hldK (abs_nonneg _)) hC1 (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) hlK0)
  have hT4 : |c * (SL - κ * Yd * (Real.log Yd + βL))| ≤ |c| * (|CL| * (1 + Real.log Y)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hTL (abs_nonneg _)
  have key : ∀ a b e f : ℝ, |a + b + e + f| ≤ |a| + |b| + |e| + |f| := fun a b e f => by
    have := abs_add_le (a + b + e) f
    have := abs_add_three a b e
    linarith
  set R := Real.log K ^ 2 * (|C1| + |Cv| * (1 + Real.log Y)) + |c| * Real.log K * |C1| +
    |c| * (|CL| * (1 + Real.log Y)) with hR
  have htot := le_trans (key _ _ _ _) (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4)
  have hR0 : 0 ≤ R := by positivity

  have hpow : (d:ℝ) * Yd ^ (1 - δ) = (d:ℝ) ^ δ * Y ^ (1 - δ) := by
    have h2 : (d:ℝ) ^ δ * (d:ℝ) ^ (1 - δ) = d := by
      rw [← Real.rpow_add hdpos, show δ + (1 - δ) = (1:ℝ) by ring, Real.rpow_one]
    have hne : (d:ℝ) ^ (1 - δ) ≠ 0 := (Real.rpow_pos_of_pos hdpos _).ne'
    rw [hYd_def, Real.div_rpow hY0.le hdpos.le, mul_div_assoc', div_eq_iff hne]
    linear_combination (-(Y ^ (1 - δ))) * h2
  have hdpowK : (d:ℝ) ^ δ ≤ (K:ℝ) ^ δ := Real.rpow_le_rpow hdpos.le hdK' (by norm_num)

  have hRb : R ≤ (2 * |C1| + |Cv| + |CL|) * ((1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2) :=
    poly_bound hlK0 hlY0 (abs_nonneg c) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
  calc (d:ℝ) * |(Sk - κ * Yd * Qpoly β₀ β₁ (Real.log Yd))
        + ∑ q ∈ d.primeFactors, Real.log q ^ 2 * ((S1 - κ * Yd) + (Sv q - κ * Yd / ((q:ℝ) - 1)))
        + c * Real.log d * (S1 - κ * Yd) + c * (SL - κ * Yd * (Real.log Yd + βL))|
      ≤ (d:ℝ) * (|Cκ| * Yd ^ (1 - δ) + R) := by
        refine mul_le_mul_of_nonneg_left ?_ hdpos.le
        rw [hR]
        linarith
    _ = |Cκ| * ((d:ℝ) ^ δ * Y ^ (1 - δ)) + d * R := by rw [mul_add, ← hpow]; ring
    _ ≤ |Cκ| * ((K:ℝ) ^ δ * Y ^ (1 - δ)) + K * R := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hdK' hR0)
        exact mul_le_mul_of_nonneg_right hdpowK (Real.rpow_nonneg hY0.le _)
    _ ≤ |Cκ| * ((K:ℝ) ^ δ * Y ^ (1 - δ)) +
        K * ((2 * |C1| + |Cv| + |CL|) * ((1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hRb (by linarith))
    _ = _ := by ring

end PerKAux

theorem Iper_approx (w : Weight) (β : Betas) (hβ : SmoothSums w β) : ∃ C : ℝ, ∀ K : ℕ, Squarefree K →
    ∀ Y c : ℝ, (K : ℝ) ≤ Y → |Iper w K Y c - w.kap1 * Y / Nat.totient K * Gdiv β K Y c| ≤
      C * (BHB.Arith.dtau 2 K / Nat.totient K) *
        ((K:ℝ) ^ δ * Y ^ (1 - δ) + K * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2) := by
  obtain ⟨Cκ, hκ⟩ := hβ.kap2
  obtain ⟨C1, h1⟩ := hβ.one
  obtain ⟨CL, hL⟩ := hβ.log
  obtain ⟨Cv, hv⟩ := hβ.val
  obtain ⟨CH, hCH⟩ := BHB.MT.tameBy_Hsym w
  have hH0 : BHB.MT.Hsym w.h 0 = 0 := hCH.zero
  refine ⟨|Cκ| + (2 * |C1| + |Cv| + |CL|), fun K hK Y c hKY => ?_⟩
  have hK0 : K ≠ 0 := hK.ne_zero
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hK0
  have hY0 : 0 < Y := by linarith
  have hφ0 : (0:ℝ) < Nat.totient K := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hK0)
  have hdiv : ∀ d ∈ K.divisors, 0 < d ∧ d ≤ K ∧ Squarefree d ∧ 1 ≤ Y / d := by
    intro d hd
    have hd0 := Nat.pos_of_mem_divisors hd
    have hdK := Nat.divisor_le hd
    refine ⟨hd0, hdK, hK.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd), ?_⟩
    rw [le_div_iff₀ (by exact_mod_cast hd0)]
    have : (d:ℝ) ≤ K := by exact_mod_cast hdK
    linarith

  let V : ℕ → ℝ := fun d =>
    (∑' j : ℕ, BHB.MT.kap2 j * BHB.MT.Hsym w.h (j / (Y / d)))
    + ∑ q ∈ d.primeFactors, Real.log q ^ 2 * ((∑' j : ℕ, BHB.MT.Hsym w.h (j / (Y / d)))
        + ∑' j : ℕ, (padicValNat q j : ℝ) * BHB.MT.Hsym w.h (j / (Y / d)))
    + c * Real.log d * (∑' j : ℕ, BHB.MT.Hsym w.h (j / (Y / d)))
    + c * (∑' j : ℕ, Real.log j * BHB.MT.Hsym w.h (j / (Y / d)))
  let coef : ℕ → ℝ := fun d => (d:ℝ) * (ArithmeticFunction.moebius (K / d) : ℝ) / Nat.totient K
  let Gd : ℕ → ℝ := fun d =>
    Qpoly β.β₀ β.β₁ (Real.log Y - Real.log d) + Aadd d + c * (Real.log Y + β.βL)
  have hsum_d : ∀ d ∈ K.divisors, HasSum (fun M : ℕ =>
      if d ∣ M then (BHB.MT.kap2 M + c * Real.log M) * BHB.MT.Hsym w.h (M / Y) else 0) (V d) := by
    intro d hd
    obtain ⟨hd0, -, hdsq, hYd⟩ := hdiv d hd
    exact PerKAux.hasSum_d w hdsq hd0 hY0 c hH0 (hκ _ hYd).1.hasSum (h1 _ hYd).1.hasSum
      (hL _ hYd).1.hasSum (fun q hq => (hv _ hYd q (Nat.prime_of_mem_primeFactors hq)).1.hasSum)
  have hI : Iper w K Y c = ∑ d ∈ K.divisors, coef d * V d := by
    have hall := hasSum_sum (fun d hd => (hsum_d d hd).mul_left (coef d))
    rw [← hall.tsum_eq, Iper]
    refine tsum_congr fun M => ?_
    rw [rmean_ramanujan hK M, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp only [coef] <;> ring
  have hG : w.kap1 * Y / Nat.totient K * Gdiv β K Y c =
      ∑ d ∈ K.divisors, coef d * (w.kap1 * (Y / d) * Gd d) := by
    unfold Gdiv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    simp only [coef, Gd]
    field_simp
  set B := |Cκ| * ((K:ℝ) ^ δ * Y ^ (1 - δ)) +
    (2 * |C1| + |Cv| + |CL|) * (K * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2) with hB
  have hE : ∀ d ∈ K.divisors, (d:ℝ) * |V d - w.kap1 * (Y / d) * Gd d| ≤ B := by
    intro d hd
    obtain ⟨hd0, hdK, -, hYd⟩ := hdiv d hd
    exact PerKAux.err_d hd0 hdK hKY (hκ _ hYd).2 (h1 _ hYd).2 (hL _ hYd).2
      (fun q hq => (hv _ hYd q (Nat.prime_of_mem_primeFactors hq)).2)
  have hX1 : 0 ≤ (K:ℝ) ^ δ * Y ^ (1 - δ) := by positivity
  have hX2 : 0 ≤ (K:ℝ) * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2 := by
    have : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log K := Real.log_nonneg hK1
    positivity
  have hBle : B ≤ (|Cκ| + (2 * |C1| + |Cv| + |CL|)) *
      ((K:ℝ) ^ δ * Y ^ (1 - δ) + K * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2) := by
    have h3 : 0 ≤ 2 * |C1| + |Cv| + |CL| := by positivity
    have := mul_nonneg (abs_nonneg Cκ) hX2
    have := mul_nonneg h3 hX1
    rw [hB]
    nlinarith
  rw [hI, hG, ← Finset.sum_sub_distrib, PerKAux.dtau_two_eq]
  calc |∑ d ∈ K.divisors, (coef d * V d - coef d * (w.kap1 * (Y / d) * Gd d))|
      ≤ ∑ d ∈ K.divisors, |coef d * V d - coef d * (w.kap1 * (Y / d) * Gd d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ K.divisors, B / Nat.totient K := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [← mul_sub, abs_mul]
        have hμ : |(ArithmeticFunction.moebius (K / d) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have hcoef : |coef d| ≤ (d:ℝ) / Nat.totient K := by
          simp only [coef]
          rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos hφ0]
          exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) hμ) hφ0.le
        calc |coef d| * |V d - w.kap1 * (Y / d) * Gd d|
            ≤ (d:ℝ) / Nat.totient K * |V d - w.kap1 * (Y / d) * Gd d| :=
              mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
          _ = ((d:ℝ) * |V d - w.kap1 * (Y / d) * Gd d|) / Nat.totient K := by ring
          _ ≤ B / Nat.totient K := div_le_div_of_nonneg_right (hE d hd) hφ0.le
    _ = ((K.divisors.card : ℝ) / Nat.totient K) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ((K.divisors.card : ℝ) / Nat.totient K) * ((|Cκ| + (2 * |C1| + |Cv| + |CL|)) *
          ((K:ℝ) ^ δ * Y ^ (1 - δ) + K * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2)) :=
        mul_le_mul_of_nonneg_left hBle (by positivity)
    _ = _ := by ring

namespace PerKAux

def aterm (q : ℕ) : ℝ := Real.log q ^ 2 * ((q : ℝ) / ((q : ℝ) - 1))

theorem sum_divisors_sqfree {K : ℕ} (hK : Squarefree K) (F : ℕ → ℝ) :
    ∑ d ∈ K.divisors, F d = ∑ t ∈ K.primeFactors.powerset, F (∏ p ∈ t, p) := by
  rw [← Nat.divisors_filter_squarefree_of_squarefree hK, Nat.sum_divisors_filter_squarefree hK.ne_zero,
    Nat.factors_eq]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_val]
  rfl

theorem moebius_prod {K : ℕ} {t : Finset ℕ} (ht : t ⊆ K.primeFactors) :
    (ArithmeticFunction.moebius (∏ p ∈ t, p) : ℝ) = (-1) ^ t.card := by
  rw [ArithmeticFunction.isMultiplicative_moebius.map_prod_of_subset_primeFactors K t ht,
    Finset.prod_congr rfl fun p hp =>
      ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors (ht hp))]
  simp

theorem log_prod_primes {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    Real.log ((∏ p ∈ t, p : ℕ) : ℝ) = ∑ p ∈ t, Real.log p := by
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (ht p hp).ne_zero

theorem Aadd_prod {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) : Aadd (∏ p ∈ t, p) = ∑ q ∈ t, aterm q := by
  rw [Aadd, Nat.primeFactors_prod ht]
  rfl

theorem moebius_div {K d : ℕ} (hK : Squarefree K) (hd : d ∣ K) :
    (ArithmeticFunction.moebius (K / d) : ℝ) =
      (ArithmeticFunction.moebius K : ℝ) * (ArithmeticFunction.moebius d : ℝ) := by
  have hKd : K = d * (K / d) := (Nat.mul_div_cancel' hd).symm
  have hsq : Squarefree (d * (K / d)) := by rw [← hKd]; exact hK
  have hcop := (Nat.squarefree_mul_iff.1 hsq).1
  have h1 : ArithmeticFunction.moebius K =
      ArithmeticFunction.moebius d * ArithmeticFunction.moebius (K / d) := by
    conv_lhs => rw [hKd]
    exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  have h2 := ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hK.squarefree_of_dvd hd)
  have h3 : ArithmeticFunction.moebius (K / d) =
      ArithmeticFunction.moebius K * ArithmeticFunction.moebius d := by
    rw [h1]
    linear_combination (-(ArithmeticFunction.moebius (K / d))) * h2
  exact_mod_cast h3

theorem dd_linear (w : ℕ → ℝ) (s : Finset ℕ) (x : ℝ) :
    HighPrime.divisorDifference w s (fun v => v) x =
      HighPrime.divisorDifference w s (fun v => v ^ 2 / 2 + 1 * v + 0) x -
        HighPrime.divisorDifference w s (fun v => v ^ 2 / 2 + 0 * v + 0) x := by
  unfold HighPrime.divisorDifference
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem Qpoly_fun (β₀ β₁ : ℝ) : Qpoly β₀ β₁ = fun v => v ^ 2 / 2 + β₁ * v + β₀ := rfl

theorem Gdiv_eq_dd (β : Betas) {K : ℕ} (hK : Squarefree K) (Y c : ℝ) :
    Gdiv β K Y c = (ArithmeticFunction.moebius K : ℝ) *
      (HighPrime.divisorDifference (fun j => -Real.log j) K.primeFactors (Qpoly β.β₀ β.β₁) (Real.log Y)
       + HighPrime.divisorDifference aterm K.primeFactors (fun v => v) 0
       + c * (Real.log Y + β.βL) * ∑ t ∈ K.primeFactors.powerset, (-1:ℝ) ^ t.card) := by
  have step1 : Gdiv β K Y c = (ArithmeticFunction.moebius K : ℝ) * ∑ d ∈ K.divisors,
      (ArithmeticFunction.moebius d : ℝ) *
        (Qpoly β.β₀ β.β₁ (Real.log Y - Real.log d) + Aadd d + c * (Real.log Y + β.βL)) := by
    unfold Gdiv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [moebius_div hK (Nat.dvd_of_mem_divisors hd)]
    ring
  rw [step1, sum_divisors_sqfree hK]
  congr 1
  unfold HighPrime.divisorDifference
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htK : t ⊆ K.primeFactors := Finset.mem_powerset.1 ht
  have hpr : ∀ p ∈ t, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (htK hp)
  rw [moebius_prod htK, log_prod_primes hpr, Aadd_prod hpr]
  simp only [Qpoly, Finset.sum_neg_distrib]
  ring

end PerKAux

theorem Gdiv_one (β : Betas) (Y c : ℝ) : Gdiv β 1 Y c = Qpoly β.β₀ β.β₁ (Real.log Y) + c * (Real.log Y + β.βL) := by
  simp [Gdiv, Aadd]

theorem Gdiv_prime (β : Betas) {q : ℕ} (hq : q.Prime) (Y c : ℝ) : Gdiv β q Y c =
    -Real.log q * Real.log Y + Real.log q ^ 2 / 2 - β.β₁ * Real.log q
      + Real.log q ^ 2 * ((q:ℝ) / ((q:ℝ) - 1)) := by
  have h1q : (1:ℕ) ≠ q := hq.one_lt.ne
  rw [Gdiv, hq.divisors, Finset.sum_pair h1q, Nat.div_one, Nat.div_self hq.pos,
    ArithmeticFunction.moebius_apply_prime hq, ArithmeticFunction.moebius_apply_one]
  simp only [Aadd, Nat.primeFactors_one, hq.primeFactors, Finset.sum_empty, Finset.sum_singleton, Qpoly,
    Nat.cast_one, Real.log_one]
  push_cast
  ring

theorem Gdiv_two (β : Betas) {q₁ q₂ : ℕ} (h₁ : q₁.Prime) (h₂ : q₂.Prime) (hne : q₁ ≠ q₂) (Y c : ℝ) :
    Gdiv β (q₁ * q₂) Y c = Real.log q₁ * Real.log q₂ := by
  have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes h₁ h₂).2 hne
  have hsq : Squarefree (q₁ * q₂) :=
    Nat.squarefree_mul_iff.2 ⟨hcop, h₁.prime.squarefree, h₂.prime.squarefree⟩
  have hs : (q₁ * q₂).primeFactors = {q₁, q₂} := by
    rw [Nat.primeFactors_mul h₁.ne_zero h₂.ne_zero, h₁.primeFactors, h₂.primeFactors,
      Finset.insert_eq]
  have hμ : (ArithmeticFunction.moebius (q₁ * q₂) : ℝ) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime h₁, ArithmeticFunction.moebius_apply_prime h₂]
    norm_num
  have hne' : ({q₁, q₂} : Finset ℕ) ≠ ∅ := Finset.ne_empty_of_mem (Finset.mem_insert_self _ _)
  rw [PerKAux.Gdiv_eq_dd β hsq, hs, hμ, PerKAux.sum_powerset_neg_one hne',
    PerKAux.dd_linear, HighPrime.class_two_primes hne, HighPrime.class_two_primes hne,
    PerKAux.Qpoly_fun, HighPrime.class_two_primes hne]
  ring

theorem Gdiv_three (β : Betas) {K : ℕ} (hK : Squarefree K) (h3 : 3 ≤ K.primeFactors.card) (Y c : ℝ) :
    Gdiv β K Y c = 0 := by
  rw [PerKAux.Gdiv_eq_dd β hK]
  obtain ⟨a, ha, b, hb, e, he, hab, hae, hbe⟩ := Finset.two_lt_card.1 (by omega : 2 < K.primeFactors.card)
  set s := K.primeFactors with hs
  have hne : s ≠ ∅ := Finset.ne_empty_of_mem ha
  rw [PerKAux.sum_powerset_neg_one hne]
  have hb' : b ∈ s.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have he' : e ∈ (s.erase a).erase b := Finset.mem_erase.2 ⟨hbe.symm, Finset.mem_erase.2 ⟨hae.symm, he⟩⟩
  set r := ((s.erase a).erase b).erase e with hr
  have e1 : insert e r = (s.erase a).erase b := Finset.insert_erase he'
  have e2 : insert b ((s.erase a).erase b) = s.erase a := Finset.insert_erase hb'
  have e3 : insert a (s.erase a) = s := Finset.insert_erase ha
  have hs' : s = insert a (insert b (insert e r)) := by rw [e1, e2, e3]
  have n1 : a ∉ insert b (insert e r) := by rw [e1, e2]; exact Finset.notMem_erase a s
  have n2 : b ∉ insert e r := by rw [e1]; exact Finset.notMem_erase b _
  have n3 : e ∉ r := Finset.notMem_erase e _
  rw [hs', PerKAux.dd_linear, PerKAux.Qpoly_fun, HighPrime.class_three_primes _ n1 n2 n3,
    HighPrime.class_three_primes _ n1 n2 n3, HighPrime.class_three_primes _ n1 n2 n3]
  ring

end LowBand
end
end Src_LowBand_PerK

section Src_LowBand_SumK

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

namespace SumKAux

theorem eventually_rpow_log_le {a c : ℝ} (hac : a < c) (b : ℕ) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, T ^ a * Real.log T ^ b ≤ T ^ c := by
  obtain ⟨T₀, h⟩ := BHB.Red.eventually_power_le (a := 1 + a - c) (by linarith) b 1 (δ := 1) one_pos
  refine ⟨max T₀ 1, fun T hT => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  have h1 := h T (le_trans (le_max_left _ _) hT)
  have hTc : 0 < T ^ (c - 1) := Real.rpow_pos_of_pos hT0 _
  have h2 := mul_le_mul_of_nonneg_right h1 hTc.le
  have e1 : T ^ (1 + a - c) * T ^ (c - 1) = T ^ a := by
    rw [← Real.rpow_add hT0]; congr 1; ring
  have e2 : T ^ (1:ℝ) * T ^ (c - 1) = T ^ c := by
    rw [← Real.rpow_add hT0]; congr 1; ring
  rw [Real.rpow_one] at e2
  calc T ^ a * Real.log T ^ b = (1 * T ^ (1 + a - c) * Real.log T ^ b) * T ^ (c - 1) := by
        rw [← e1]; ring
    _ ≤ (1 * T) * T ^ (c - 1) := h2
    _ = T ^ c := by rw [one_mul, e2]

theorem kred_bounds {k p : ℕ} (hk : 1 ≤ k) : 1 ≤ kred k p ∧ kred k p ≤ k := by
  unfold kred
  exact ⟨Nat.div_pos (Nat.gcd_le_left p hk) (Nat.gcd_pos_of_pos_left p hk), Nat.div_le_self _ _⟩

theorem kred_dvd (k p : ℕ) : kred k p ∣ k := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k p)

theorem eq_of_kred_eq {k p K : ℕ} (hp : p.Prime) (h : kred k p = K) : k = K ∨ k = p * K := by
  unfold kred at h
  have hk : k = k / Nat.gcd k p * Nat.gcd k p := (Nat.div_mul_cancel (Nat.gcd_dvd_left k p)).symm
  rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right k p) with h1 | h1
  · left
    calc k = k / Nat.gcd k p * Nat.gcd k p := hk
      _ = K := by rw [h, h1, mul_one]
  · right
    calc k = k / Nat.gcd k p * Nat.gcd k p := hk
      _ = p * K := by rw [h, h1, mul_comm]

theorem sum_comp_kred_le {p : ℕ} (hp : p.Prime) (N : ℕ) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    ∑ k ∈ Finset.Icc 1 N, g (kred k p) ≤ 2 * ∑ K ∈ Finset.Icc 1 N, g K := by
  have hmaps : ∀ k ∈ Finset.Icc 1 N, kred k p ∈ Finset.Icc 1 N := by
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    obtain ⟨h1, h2⟩ := kred_bounds (p := p) hk.1
    exact ⟨h1, h2.trans hk.2⟩
  calc ∑ k ∈ Finset.Icc 1 N, g (kred k p)
      = ∑ K ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N with kred k p = K, g (kred k p) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ K ∈ Finset.Icc 1 N, 2 * g K := by
        refine Finset.sum_le_sum fun K _ => ?_
        calc ∑ k ∈ Finset.Icc 1 N with kred k p = K, g (kred k p)
            = ∑ k ∈ Finset.Icc 1 N with kred k p = K, g K :=
              Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
          _ ≤ ∑ k ∈ ({K, p * K} : Finset ℕ), g K := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hg K
              intro k hk
              rcases eq_of_kred_eq hp (Finset.mem_filter.mp hk).2 with h | h
              · rw [h]; exact Finset.mem_insert_self _ _
              · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          _ = (({K, p * K} : Finset ℕ).card : ℝ) * g K := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * g K := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_two) (hg K)
    _ = 2 * ∑ K ∈ Finset.Icc 1 N, g K := by rw [Finset.mul_sum]

theorem dtau_div_totient_le {K : ℕ} (hK : 1 ≤ K) :
    BHB.Arith.dtau 2 K / (Nat.totient K : ℝ) ≤ BHB.Arith.dtau 2 K ^ 2 / K := by
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  have hφ : (0:ℝ) < Nat.totient K := by exact_mod_cast Nat.totient_pos.mpr hK
  have h1 := BHB.Arith.div_totient_le hK
  have hd := BHB.Arith.dtau_nonneg 2 K
  calc BHB.Arith.dtau 2 K / (Nat.totient K : ℝ)
      = (BHB.Arith.dtau 2 K / K) * ((K : ℝ) / Nat.totient K) := by
        field_simp
    _ ≤ (BHB.Arith.dtau 2 K / K) * BHB.Arith.dtau 2 K :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg hd hK0.le)
    _ = BHB.Arith.dtau 2 K ^ 2 / K := by ring

theorem natFloor_le_self {a T : ℝ} (_ha : 0 ≤ a) (ha1 : a ≤ 1) (hT : 1 ≤ T) : (⌊T ^ a⌋₊ : ℝ) ≤ T := by
  have h1 : (⌊T ^ a⌋₊ : ℝ) ≤ T ^ a := Nat.floor_le (Real.rpow_nonneg (by linarith) a)
  have h2 : T ^ a ≤ T ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hT ha1
  rw [Real.rpow_one] at h2
  linarith

theorem log_natFloor_le {a T : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hT : 1 ≤ T) :
    Real.log (⌊T ^ a⌋₊ : ℝ) ≤ Real.log T := by
  rcases Nat.eq_zero_or_pos ⌊T ^ a⌋₊ with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]; exact Real.log_nonneg hT
  · exact Real.log_le_log (by exact_mod_cast h) (natFloor_le_self ha ha1 hT)

theorem add_four_le {A X : ℝ} (hA : 1 ≤ A) (hX : 0 ≤ X) : X + 4 * A ≤ 4 * (A * (X + 1)) := by
  nlinarith

theorem term_le (w : Weight) (D : Data) (β : Betas) {C MP : ℝ}
    (hC : ∀ K : ℕ, Squarefree K → ∀ Y c : ℝ, (K : ℝ) ≤ Y →
      |Iper w K Y c - w.kap1 * Y / Nat.totient K * Gdiv β K Y c| ≤
        C * (BHB.Arith.dtau 2 K / Nat.totient K) *
          ((K:ℝ) ^ δ * Y ^ (1 - δ) + K * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2))
    (hPb : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.P x| ≤ MP)
    {T : ℝ} (hT1 : 1 < T) {p k : ℕ} (hp1 : (1:ℝ) ≤ p) (h2πp : 2 * π * p ≤ T)
    (hlogp : Real.log p ≤ Real.log T) (hk : k ∈ Krange D.θ T) :
    |D.b T k / k * (Iper w (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k)
        - w.kap1 * (k * T / (2 * π * p)) / (Nat.totient (kred k p) : ℝ) *
          Gdiv β (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k))|
      ≤ 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / p) ^ (1 - δ) + 1)) *
        (BHB.Arith.dtau 2 (kred k p) / (Nat.totient (kred k p) : ℝ)) := by
  have hθ := D.hθ
  have hθ' := D.hθ'
  have hδ0 : (0:ℝ) < δ := by norm_num
  have hδ1 : δ < 1 := by norm_num
  have hT0 : (0:ℝ) < T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  have hp0 : (0:ℝ) < p := by linarith
  have hMP0 : 0 ≤ MP := (abs_nonneg _).trans (hPb 0 ⟨le_refl _, zero_le_one⟩)
  have hgnn : 0 ≤ BHB.Arith.dtau 2 (kred k p) / (Nat.totient (kred k p) : ℝ) :=
    div_nonneg (BHB.Arith.dtau_nonneg _ _) (Nat.cast_nonneg _)
  have hTpnn : 0 ≤ (T / p) ^ (1 - δ) := Real.rpow_nonneg (div_nonneg hT0.le hp0.le) _
  have hA1 : 1 ≤ (1 + Real.log T) ^ 5 := one_le_pow₀ (by linarith)
  have hEnn : 0 ≤ (1 + Real.log T) ^ 5 * ((T / p) ^ (1 - δ) + 1) :=
    mul_nonneg (by linarith) (by linarith)
  by_cases hsf : Squarefree k
  swap
  · rw [b_eq_zero_of_not_squarefree D hsf, zero_div, zero_mul, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMP0) (abs_nonneg C)) hEnn) hgnn
  have hk' := Finset.mem_Icc.mp hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk'.1
  have hk0 : (0:ℝ) < k := by linarith
  have hkT : (k:ℝ) ≤ T :=
    (Nat.cast_le.mpr hk'.2).trans (natFloor_le_self hθ.le (by linarith) hT1.le)
  have hπ3 := Real.pi_gt_three
  have h2π : (1:ℝ) ≤ 2 * π := by linarith
  have h1_2πp : (1:ℝ) ≤ 2 * π * p := one_le_mul_of_one_le_of_one_le h2π hp1
  have hq1 : 1 ≤ T / (2 * π * p) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hb : |D.b T k| ≤ MP := abs_b_le D hPb hT1 hk
  have hKb : 1 ≤ kred k p ∧ kred k p ≤ k := kred_bounds hk'.1
  have hKsf : Squarefree (kred k p) := Squarefree.squarefree_of_dvd (kred_dvd k p) hsf
  set K := kred k p with hKdef
  set Y : ℝ := (k:ℝ) * T / (2 * π * p) with hY
  set c : ℝ := Real.log p - Real.log k with hc
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast hKb.1
  have hKk : (K:ℝ) ≤ k := by exact_mod_cast hKb.2
  have hYeq : Y = k * (T / (2 * π * p)) := by rw [hY]; ring
  have hkY : (k:ℝ) ≤ Y := by rw [hYeq]; exact le_mul_of_one_le_right hk0.le hq1
  have hYkT : Y ≤ k * T := by rw [hY]; exact div_le_self (by positivity) h1_2πp
  have hKY : (K:ℝ) ≤ Y := hKk.trans hkY
  have hY1 : 1 ≤ Y := hk1.trans hkY
  have hY0 : 0 < Y := by linarith
  have hI := hC K hKsf Y c hKY
  have hlogk : Real.log k ≤ Real.log T := Real.log_le_log hk0 hkT
  have hlogk0 : 0 ≤ Real.log k := Real.log_nonneg hk1
  have hlogK : Real.log K ≤ Real.log T := (Real.log_le_log (by linarith) hKk).trans hlogk
  have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlogY0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hlogY : Real.log Y ≤ 2 * Real.log T := by
    have := Real.log_le_log hY0 hYkT
    rw [Real.log_mul hk0.ne' hT0.ne'] at this
    linarith
  have hlogp0 : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hc' : |c| ≤ Real.log T := by rw [abs_le]; constructor <;> linarith
  have hbr1 : (K:ℝ) ^ δ * Y ^ (1 - δ) ≤ k * (T / p) ^ (1 - δ) := by
    have hq0 : 0 ≤ T / (2 * π * p) := by linarith
    have e1 : Y ^ (1 - δ) = (k:ℝ) ^ (1 - δ) * (T / (2 * π * p)) ^ (1 - δ) := by
      rw [hYeq, Real.mul_rpow hk0.le hq0]
    have e2 : (k:ℝ) ^ δ * (k:ℝ) ^ (1 - δ) = k := by
      rw [← Real.rpow_add hk0]; norm_num
    have h3 : (K:ℝ) ^ δ ≤ (k:ℝ) ^ δ := Real.rpow_le_rpow (by linarith) hKk hδ0.le
    have h4 : (T / (2 * π * p)) ^ (1 - δ) ≤ (T / p) ^ (1 - δ) := by
      refine Real.rpow_le_rpow hq0 ?_ (by linarith)
      exact div_le_div_of_nonneg_left hT0.le hp0 (le_mul_of_one_le_left hp0.le h2π)
    calc (K:ℝ) ^ δ * Y ^ (1 - δ) ≤ (k:ℝ) ^ δ * Y ^ (1 - δ) :=
          mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hY0.le _)
      _ = k * (T / (2 * π * p)) ^ (1 - δ) := by rw [e1, ← mul_assoc, e2]
      _ ≤ k * (T / p) ^ (1 - δ) := mul_le_mul_of_nonneg_left h4 hk0.le
  have hbr2 : (K:ℝ) * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2
      ≤ k * (4 * (1 + Real.log T) ^ 5) := by
    have a1 : 1 + |c| ≤ 1 + Real.log T := by linarith
    have a2 : (1 + Real.log Y) ^ 2 ≤ (2 * (1 + Real.log T)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have a3 : (1 + Real.log K) ^ 2 ≤ (1 + Real.log T) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have b1 : (K:ℝ) * (1 + |c|) ≤ k * (1 + Real.log T) :=
      mul_le_mul hKk a1 (by linarith [abs_nonneg c]) hk0.le
    have b2 : (K:ℝ) * (1 + |c|) * (1 + Real.log Y) ^ 2
        ≤ k * (1 + Real.log T) * (2 * (1 + Real.log T)) ^ 2 :=
      mul_le_mul b1 a2 (sq_nonneg _) (mul_nonneg hk0.le (by linarith))
    have b3 : (K:ℝ) * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2
        ≤ k * (1 + Real.log T) * (2 * (1 + Real.log T)) ^ 2 * (1 + Real.log T) ^ 2 :=
      mul_le_mul b2 a3 (sq_nonneg _) (mul_nonneg (mul_nonneg hk0.le (by linarith)) (sq_nonneg _))
    calc (K:ℝ) * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2
        ≤ k * (1 + Real.log T) * (2 * (1 + Real.log T)) ^ 2 * (1 + Real.log T) ^ 2 := b3
      _ = k * (4 * (1 + Real.log T) ^ 5) := by ring
  have hbrnn : 0 ≤ (K:ℝ) ^ δ * Y ^ (1 - δ) + K * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2 :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) δ) (Real.rpow_nonneg hY0.le _))
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith [abs_nonneg c])) (sq_nonneg _))
        (sq_nonneg _))
  have hbr : (K:ℝ) ^ δ * Y ^ (1 - δ) + K * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2
      ≤ k * (4 * ((1 + Real.log T) ^ 5 * ((T / p) ^ (1 - δ) + 1))) := by
    calc (K:ℝ) ^ δ * Y ^ (1 - δ) + K * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2
        ≤ k * (T / p) ^ (1 - δ) + k * (4 * (1 + Real.log T) ^ 5) := add_le_add hbr1 hbr2
      _ = k * ((T / p) ^ (1 - δ) + 4 * (1 + Real.log T) ^ 5) := by ring
      _ ≤ k * (4 * ((1 + Real.log T) ^ 5 * ((T / p) ^ (1 - δ) + 1))) :=
          mul_le_mul_of_nonneg_left (add_four_le hA1 hTpnn) hk0.le
  set g := BHB.Arith.dtau 2 K / (Nat.totient K : ℝ) with hg
  set E := (1 + Real.log T) ^ 5 * ((T / p) ^ (1 - δ) + 1) with hE
  set Br := (K:ℝ) ^ δ * Y ^ (1 - δ) + K * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2
    with hBr
  have hkne : (k:ℝ) ≠ 0 := hk0.ne'
  calc |D.b T k / k * (Iper w K Y c - w.kap1 * Y / (Nat.totient K : ℝ) * Gdiv β K Y c)|
      = |D.b T k| / k * |Iper w K Y c - w.kap1 * Y / (Nat.totient K : ℝ) * Gdiv β K Y c| := by
        rw [abs_mul, abs_div, Nat.abs_cast]
    _ ≤ MP / k * (|C| * g * (k * (4 * E))) := by
        refine mul_le_mul (div_le_div_of_nonneg_right hb hk0.le) ?_ (abs_nonneg _)
          (div_nonneg hMP0 hk0.le)
        calc |Iper w K Y c - w.kap1 * Y / (Nat.totient K : ℝ) * Gdiv β K Y c| ≤ C * g * Br := hI
          _ ≤ |C| * g * Br :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hgnn) hbrnn
          _ ≤ |C| * g * (k * (4 * E)) :=
              mul_le_mul_of_nonneg_left hbr (mul_nonneg (abs_nonneg C) hgnn)
    _ = 4 * MP * |C| * E * g := by
        rw [div_mul_eq_mul_div, div_eq_iff hkne]
        ring

end SumKAux

theorem sum_kred_le (D : Data) : ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∀ p : ℕ, p.Prime →
    ∑ k ∈ Krange D.θ T, BHB.Arith.dtau 2 (kred k p) / (Nat.totient (kred k p) : ℝ) ≤ C * (1 + Real.log T) ^ 4 := by
  refine ⟨2, 1, fun T hT p hp => ?_⟩
  have hθ := D.hθ
  have hθ' := D.hθ'
  have hKr : Krange D.θ T = Finset.Icc 1 ⌊T ^ D.θ⌋₊ := rfl
  rw [hKr]
  have hg : ∀ n : ℕ, 0 ≤ BHB.Arith.dtau 2 n / (Nat.totient n : ℝ) := fun n =>
    div_nonneg (BHB.Arith.dtau_nonneg 2 n) (Nat.cast_nonneg _)
  have hlog : Real.log (⌊T ^ D.θ⌋₊ : ℝ) ≤ Real.log T :=
    SumKAux.log_natFloor_le hθ.le (by linarith) hT
  have hlogN : 0 ≤ Real.log (⌊T ^ D.θ⌋₊ : ℝ) := Real.log_natCast_nonneg _
  have hS := BHB.Arith.sum_dtau_pow_div_le 2 2 ⌊T ^ D.θ⌋₊
  rw [show (2:ℕ) ^ 2 = 4 by norm_num] at hS
  calc ∑ k ∈ Finset.Icc 1 ⌊T ^ D.θ⌋₊, BHB.Arith.dtau 2 (kred k p) / (Nat.totient (kred k p) : ℝ)
      ≤ 2 * ∑ K ∈ Finset.Icc 1 ⌊T ^ D.θ⌋₊, BHB.Arith.dtau 2 K / (Nat.totient K : ℝ) :=
        SumKAux.sum_comp_kred_le hp _ (fun n => BHB.Arith.dtau 2 n / (Nat.totient n : ℝ)) hg
    _ ≤ 2 * ∑ K ∈ Finset.Icc 1 ⌊T ^ D.θ⌋₊, BHB.Arith.dtau 2 K ^ 2 / K :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun K hK =>
          SumKAux.dtau_div_totient_le (Finset.mem_Icc.mp hK).1) (by norm_num)
    _ ≤ 2 * (1 + Real.log (⌊T ^ D.θ⌋₊ : ℝ)) ^ 4 := mul_le_mul_of_nonneg_left hS (by norm_num)
    _ ≤ 2 * (1 + Real.log T) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 4) (by norm_num)

theorem per_p_le (w : Weight) (D : Data) (β : Betas) (hβ : SmoothSums w β) : ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∀ p ∈ D.S T,
    |∑ k ∈ Krange D.θ T, D.b T k / k * Iper w (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k)
      - w.kap1 * (T / (2 * π)) / p * Phi D β T p| ≤ C * (1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1) := by
  obtain ⟨MP, hMP1, hMP⟩ := D.exists_MP
  have hPb : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.P x| ≤ MP := fun x hx => (hMP x hx).1
  obtain ⟨C, hC⟩ := Iper_approx w β hβ
  obtain ⟨C₁, T₁, h₁⟩ := sum_kred_le D
  have hs := D.hs
  have hs' := D.hs'
  refine ⟨4 * MP * |C| * |C₁|, max T₁ 64, fun T hT p hp => ?_⟩
  have hT64 : (64:ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : (1:ℝ) < T := by linarith
  have hT0 : (0:ℝ) < T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  have hp' : p ∈ (Krange D.s₀ T).filter Nat.Prime := hp
  obtain ⟨hpK, hpprime⟩ := Finset.mem_filter.mp hp'
  have hpK' := Finset.mem_Icc.mp hpK
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hpK'.1
  have hp0 : (0:ℝ) < p := by linarith
  have hpT : (p:ℝ) ≤ T ^ D.s₀ :=
    (Nat.cast_le.mpr hpK'.2).trans (Nat.floor_le (Real.rpow_nonneg hT0.le _))
  have hss : T ^ (1/2:ℝ) * T ^ (1/2:ℝ) = T := by
    rw [← Real.rpow_add hT0]; norm_num
  have hsnn : 0 ≤ T ^ (1/2:ℝ) := Real.rpow_nonneg hT0.le _
  have hs8 : (8:ℝ) ≤ T ^ (1/2:ℝ) := by nlinarith
  have hps : (p:ℝ) ≤ T ^ (1/2:ℝ) :=
    hpT.trans (Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith))
  have h2πp : 2 * π * p ≤ T := by
    have hπ := Real.pi_le_four
    calc 2 * π * p ≤ 8 * p := by nlinarith
      _ ≤ 8 * T ^ (1/2:ℝ) := by linarith
      _ ≤ T ^ (1/2:ℝ) * T ^ (1/2:ℝ) := mul_le_mul_of_nonneg_right hs8 hsnn
      _ = T := hss
  have hpT' : (p:ℝ) ≤ T := by nlinarith
  have hlogp : Real.log p ≤ Real.log T := Real.log_le_log hp0 hpT'
  have hdiff : (∑ k ∈ Krange D.θ T, D.b T k / k * Iper w (kred k p) (k * T / (2 * π * p))
        (Real.log p - Real.log k)) - w.kap1 * (T / (2 * π)) / p * Phi D β T p
      = ∑ k ∈ Krange D.θ T, D.b T k / k * (Iper w (kred k p) (k * T / (2 * π * p))
          (Real.log p - Real.log k) - w.kap1 * (k * T / (2 * π * p)) / (Nat.totient (kred k p) : ℝ) *
            Gdiv β (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k)) := by
    unfold Phi
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hk0 : (k:ℝ) ≠ 0 := (show (0:ℝ) < k by linarith).ne'
    have hp0' : (p:ℝ) ≠ 0 := hp0.ne'
    rw [mul_sub]
    congr 1
    field_simp
  rw [hdiff]
  have hsumg := h₁ T (le_trans (le_max_left _ _) hT) p hpprime
  have hTpnn : 0 ≤ (T / p) ^ (1 - δ) := Real.rpow_nonneg (div_nonneg hT0.le hp0.le) _
  have hMP0 : 0 ≤ MP := by linarith
  have hE0 : 0 ≤ 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / p) ^ (1 - δ) + 1)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMP0) (abs_nonneg C))
      (mul_nonneg (pow_nonneg (by linarith) 5) (by linarith))
  calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Krange D.θ T, 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / p) ^ (1 - δ) + 1)) *
          (BHB.Arith.dtau 2 (kred k p) / (Nat.totient (kred k p) : ℝ)) :=
        Finset.sum_le_sum fun k hk => SumKAux.term_le w D β hC hPb hT1 hp1 h2πp hlogp hk
    _ = 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / p) ^ (1 - δ) + 1)) *
          ∑ k ∈ Krange D.θ T, BHB.Arith.dtau 2 (kred k p) / (Nat.totient (kred k p) : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / p) ^ (1 - δ) + 1)) *
          (|C₁| * (1 + Real.log T) ^ 4) :=
        mul_le_mul_of_nonneg_left (hsumg.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
          (pow_nonneg (by linarith) 4))) hE0
    _ = 4 * MP * |C| * |C₁| * (1 + Real.log T) ^ 9 * ((T / p) ^ (1 - δ) + 1) := by ring
    _ ≤ 4 * MP * |C| * |C₁| * (1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1) := by
        have h910 : (1 + Real.log T) ^ 9 ≤ (1 + Real.log T) ^ 10 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        have hc0 : 0 ≤ 4 * MP * |C| * |C₁| :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMP0) (abs_nonneg C)) (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h910 hc0) (by linarith)

theorem sum_p_le (D : Data) : ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀,
    ∑ p ∈ D.S T, |D.v T p| * ((1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1)) ≤ C * T ^ (1 - η) := by
  obtain ⟨M, hM1, hM⟩ := D.exists_Mf
  have hMf : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.f x| ≤ M := fun x hx => (hM x hx).1
  have hs := D.hs
  have hs' := D.hs'
  have hδ0 : (0:ℝ) < δ := by norm_num
  have hδ1 : δ ≤ 1 := by norm_num
  have hq : 0 < δ * (1 - D.s₀) := mul_pos hδ0 (by linarith)
  have hac : 1 - δ * (1 - D.s₀) < 1 - δ * (1 - D.s₀) / 2 := by linarith
  have hsa : D.s₀ ≤ 1 - δ * (1 - D.s₀) := by
    have : δ * (1 - D.s₀) ≤ 1 * (1 - D.s₀) := mul_le_mul_of_nonneg_right hδ1 (by linarith)
    linarith
  obtain ⟨U, hU⟩ := SumKAux.eventually_rpow_log_le hac 11
  refine ⟨2 * M * 2 ^ 11, δ * (1 - D.s₀) / 2, max U 3, by linarith, fun T hT => ?_⟩
  have hTU : T ≥ U := le_trans (le_max_left _ _) hT
  have hT3 : (3:ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : (1:ℝ) < T := by linarith
  have hT0 : (0:ℝ) < T := by linarith
  have hL1 : 1 ≤ Real.log T := by
    have he : Real.exp 1 ≤ T := by
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hNT : (⌊T ^ D.s₀⌋₊ : ℝ) ≤ T ^ D.s₀ := Nat.floor_le (Real.rpow_nonneg hT0.le _)
  have hlogN : Real.log (⌊T ^ D.s₀⌋₊ : ℝ) ≤ Real.log T :=
    SumKAux.log_natFloor_le hs.le (by linarith) hT1.le
  have hSsub : D.S T ⊆ Finset.Icc 1 ⌊T ^ D.s₀⌋₊ := Finset.filter_subset _ _
  have hXnn : ∀ n : ℕ, 0 ≤ (1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1) := by
    intro n
    have := Real.rpow_nonneg (div_nonneg hT0.le (Nat.cast_nonneg n)) (1 - δ)
    exact mul_nonneg (pow_nonneg (by linarith) 10) (by linarith)
  have step1 : ∑ p ∈ D.S T, |D.v T p| * ((1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1))
      ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊, M * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1)) := by
    calc ∑ p ∈ D.S T, |D.v T p| * ((1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1))
        ≤ ∑ p ∈ D.S T, M * ((1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1)) :=
          Finset.sum_le_sum fun p _ =>
            mul_le_mul_of_nonneg_right ((abs_v_le D hMf hT1 p).2) (hXnn p)
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊, M * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub fun n _ _ =>
            mul_nonneg (by linarith) (hXnn n)
  have hpt : ∀ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊,
      (T / n) ^ (1 - δ) ≤ T ^ (1 - δ * (1 - D.s₀)) * (1 / (n:ℝ)) := by
    intro n hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnN : (n:ℝ) ≤ ⌊T ^ D.s₀⌋₊ := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hn0 : (0:ℝ) < n := by linarith
    have e1 : (T / n) ^ (1 - δ) = T ^ (1 - δ) * (n:ℝ) ^ δ * (1 / n) := by
      rw [Real.div_rpow hT0.le hn0.le, Real.rpow_sub hn0, Real.rpow_one]
      field_simp
    have h2 : (n:ℝ) ^ δ ≤ T ^ (D.s₀ * δ) := by
      rw [Real.rpow_mul hT0.le]
      exact Real.rpow_le_rpow hn0.le (hnN.trans hNT) hδ0.le
    have e3 : T ^ (1 - δ) * T ^ (D.s₀ * δ) = T ^ (1 - δ * (1 - D.s₀)) := by
      rw [← Real.rpow_add hT0]; congr 1; ring
    rw [e1, ← e3]
    have h4 : 0 ≤ T ^ (1 - δ) := Real.rpow_nonneg hT0.le _
    have h5 : 0 ≤ 1 / (n:ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h4) h5
  have hTa : 0 ≤ T ^ (1 - δ * (1 - D.s₀)) := Real.rpow_nonneg hT0.le _
  have step2 : ∑ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊, (T / n) ^ (1 - δ)
      ≤ T ^ (1 - δ * (1 - D.s₀)) * (1 + Real.log T) := by
    calc ∑ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊, (T / n) ^ (1 - δ)
        ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊, T ^ (1 - δ * (1 - D.s₀)) * (1 / (n:ℝ)) :=
          Finset.sum_le_sum hpt
      _ = T ^ (1 - δ * (1 - D.s₀)) * ∑ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊, 1 / (n:ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ T ^ (1 - δ * (1 - D.s₀)) * (1 + Real.log T) :=
          mul_le_mul_of_nonneg_left
            ((BHB.Arith.sum_Icc_one_div_le_one_add_log _).trans (by linarith)) hTa
  have step3 : ∑ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊, (1:ℝ) ≤ T ^ (1 - δ * (1 - D.s₀)) := by
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    exact hNT.trans (Real.rpow_le_rpow_of_exponent_le hT1.le hsa)
  have hlog11 := hU T hTU
  have hpow : (1 + Real.log T) ^ 11 ≤ 2 ^ 11 * Real.log T ^ 11 := by
    calc (1 + Real.log T) ^ 11 ≤ (2 * Real.log T) ^ 11 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 11
      _ = 2 ^ 11 * Real.log T ^ 11 := by ring
  have hM0 : 0 ≤ M := by linarith
  have hL10 : 0 ≤ (1 + Real.log T) ^ 10 := pow_nonneg (by linarith) 10
  calc ∑ p ∈ D.S T, |D.v T p| * ((1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1))
      ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊, M * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1)) := step1
    _ = M * (1 + Real.log T) ^ 10 * (∑ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊, (T / n) ^ (1 - δ)
          + ∑ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊, (1:ℝ)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
    _ ≤ M * (1 + Real.log T) ^ 10 * (T ^ (1 - δ * (1 - D.s₀)) * (1 + Real.log T)
          + T ^ (1 - δ * (1 - D.s₀))) :=
        mul_le_mul_of_nonneg_left (add_le_add step2 step3) (mul_nonneg hM0 hL10)
    _ = 2 * M * ((1 + Real.log T) ^ 10 * (1 + Real.log T) * T ^ (1 - δ * (1 - D.s₀)))
          - M * (1 + Real.log T) ^ 10 * T ^ (1 - δ * (1 - D.s₀)) * Real.log T := by ring
    _ ≤ 2 * M * ((1 + Real.log T) ^ 11 * T ^ (1 - δ * (1 - D.s₀))) := by
        have : 0 ≤ M * (1 + Real.log T) ^ 10 * T ^ (1 - δ * (1 - D.s₀)) * Real.log T :=
          mul_nonneg (mul_nonneg (mul_nonneg hM0 hL10) hTa) (by linarith)
        have e : (1 + Real.log T) ^ 10 * (1 + Real.log T) = (1 + Real.log T) ^ 11 := by ring
        rw [e]
        linarith
    _ ≤ 2 * M * (2 ^ 11 * Real.log T ^ 11 * T ^ (1 - δ * (1 - D.s₀))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hTa) (by linarith)
    _ = 2 * M * 2 ^ 11 * (T ^ (1 - δ * (1 - D.s₀)) * Real.log T ^ 11) := by ring
    _ ≤ 2 * M * 2 ^ 11 * T ^ (1 - δ * (1 - D.s₀) / 2) :=
        mul_le_mul_of_nonneg_left hlog11 (by positivity)

theorem MainV_approx_Phi (w : Weight) (D : Data) (β : Betas) (hβ : SmoothSums w β) : ∃ C η T₀ : ℝ, 0 < η ∧
    ∀ T ≥ T₀, ‖MainV w D T - ((w.kap1 * (T / (2 * π)) * ∑ p ∈ D.S T, D.v T p / p * Phi D β T p : ℝ) : ℂ)‖
      ≤ C * T ^ (1 - η) := by
  obtain ⟨T₁, h₁⟩ := MainV_eq_Iper w D
  obtain ⟨C₂, T₂, h₂⟩ := per_p_le w D β hβ
  obtain ⟨C₃, η, T₃, hη, h₃⟩ := sum_p_le D
  refine ⟨|C₂| * C₃, η, max T₁ (max T₂ (max T₃ 1)), hη, fun T hT => ?_⟩
  have hT₁ : T ≥ T₁ := le_trans (le_max_left _ _) hT
  have hT₂ : T ≥ T₂ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT₃ : T ≥ T₃ :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hT
  have hT1 : (1:ℝ) ≤ T :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hT
  rw [h₁ T hT₁, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hsplit : (∑ p ∈ D.S T, D.v T p * ∑ k ∈ Krange D.θ T, D.b T k / k *
        Iper w (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k))
      - w.kap1 * (T / (2 * π)) * ∑ p ∈ D.S T, D.v T p / p * Phi D β T p
      = ∑ p ∈ D.S T, D.v T p * ((∑ k ∈ Krange D.θ T, D.b T k / k *
        Iper w (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k))
          - w.kap1 * (T / (2 * π)) / p * Phi D β T p) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hsplit]
  have hC₂ : ∀ p ∈ D.S T, |D.v T p * ((∑ k ∈ Krange D.θ T, D.b T k / k *
        Iper w (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k))
          - w.kap1 * (T / (2 * π)) / p * Phi D β T p)| ≤
      |C₂| * (|D.v T p| * ((1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1))) := by
    intro p hp
    rw [abs_mul]
    have hX : 0 ≤ (1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1) := by
      have hL : 0 ≤ 1 + Real.log T := by linarith [Real.log_nonneg hT1]
      have hTp : 0 ≤ T / p := div_nonneg (by linarith) (Nat.cast_nonneg p)
      have := Real.rpow_nonneg hTp (1 - δ)
      positivity
    calc |D.v T p| * |(∑ k ∈ Krange D.θ T, D.b T k / k *
          Iper w (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k))
            - w.kap1 * (T / (2 * π)) / p * Phi D β T p|
        ≤ |D.v T p| * (C₂ * (1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1)) :=
          mul_le_mul_of_nonneg_left (h₂ T hT₂ p hp) (abs_nonneg _)
      _ ≤ |D.v T p| * (|C₂| * ((1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1))) := by
          rw [mul_assoc C₂]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) hX) (abs_nonneg _)
      _ = _ := by ring
  calc |∑ p ∈ D.S T, D.v T p * ((∑ k ∈ Krange D.θ T, D.b T k / k *
        Iper w (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k))
          - w.kap1 * (T / (2 * π)) / p * Phi D β T p)|
      ≤ ∑ p ∈ D.S T, |D.v T p * ((∑ k ∈ Krange D.θ T, D.b T k / k *
        Iper w (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k))
          - w.kap1 * (T / (2 * π)) / p * Phi D β T p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ D.S T, |C₂| * (|D.v T p| * ((1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1))) :=
        Finset.sum_le_sum hC₂
    _ = |C₂| * ∑ p ∈ D.S T, |D.v T p| * ((1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1)) := by
        rw [Finset.mul_sum]
    _ ≤ |C₂| * (C₃ * T ^ (1 - η)) := mul_le_mul_of_nonneg_left (h₃ T hT₃) (abs_nonneg _)
    _ = |C₂| * C₃ * T ^ (1 - η) := by ring

end LowBand
end
end Src_LowBand_SumK

section Src_LowBand_MertensAux1

noncomputable section
open scoped BigOperators

namespace LowBand.MertensAux

def PU (z : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime

theorem mem_PU {z : ℝ} (hz : 0 ≤ z) {q : ℕ} : q ∈ PU z ↔ q.Prime ∧ (q:ℝ) ≤ z := by
  simp only [PU, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff hz]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩; exact ⟨hp, h⟩
  · rintro ⟨hp, h⟩; exact ⟨⟨hp.one_le, h⟩, hp⟩

def KM : ℝ := Real.log 4 + 4 + 2 * 1537

theorem KM_pos : 0 < KM := by
  have : 0 < Real.log 4 := Real.log_pos (by norm_num)
  unfold KM; linarith

theorem vonMangoldt_inv_le (n : ℕ) : |(ArithmeticFunction.vonMangoldt n)⁻¹| ≤ 2 := by
  by_cases h : ArithmeticFunction.vonMangoldt n = 0
  · rw [h]; simp
  obtain ⟨p, k, hp, hk, rfl⟩ :=
    (isPrimePow_nat_iff _).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h)
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  have h2 : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have := Real.log_two_gt_d9
  have hpos : 0 < Real.log p := by linarith
  rw [abs_of_pos (inv_pos.mpr hpos), inv_le_comm₀ hpos (by norm_num)]
  norm_num
  linarith

theorem mertens_prime_aux {z : ℝ} (hz : 1 ≤ z) :
    |∑ q ∈ PU z, Real.log q / q - Real.log z| ≤ KM := by
  have h1 := BHB.MT.mertens_Icc hz
  have h2 := PrimeVariance.proper_power_error z (fun n => (ArithmeticFunction.vonMangoldt n)⁻¹) (M := 2)
    (by norm_num) (fun n _ => vonMangoldt_inv_le n)
  have e1 : ∑ n ∈ FejerPrimeMoments.indices z,
      ArithmeticFunction.vonMangoldt n ^ 2 / n * (ArithmeticFunction.vonMangoldt n)⁻¹
      = ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, ArithmeticFunction.vonMangoldt n / n := by
    rw [FejerPrimeMoments.indices]
    have hpt : ∀ n ∈ Finset.Icc 2 ⌊z⌋₊,
        ArithmeticFunction.vonMangoldt n ^ 2 / n * (ArithmeticFunction.vonMangoldt n)⁻¹
          = ArithmeticFunction.vonMangoldt n / n := by
      intro n _
      rcases eq_or_ne (ArithmeticFunction.vonMangoldt n) 0 with h | h
      · simp [h]
      · rw [div_mul_eq_mul_div, pow_two, mul_assoc, mul_inv_cancel₀ h, mul_one]
    rw [Finset.sum_congr rfl hpt]
    apply Finset.sum_subset
    · intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      omega
    · intro n hn hn'
      simp only [Finset.mem_Icc] at hn hn'
      have : n = 1 := by omega
      subst this
      simp
  have e2 : ∑ n ∈ (FejerPrimeMoments.indices z).filter Nat.Prime,
      ArithmeticFunction.vonMangoldt n ^ 2 / n * (ArithmeticFunction.vonMangoldt n)⁻¹
      = ∑ q ∈ PU z, Real.log q / q := by
    have hs : (FejerPrimeMoments.indices z).filter Nat.Prime = PU z := by
      ext n
      simp only [FejerPrimeMoments.indices, PU, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨_, h⟩, hp⟩; exact ⟨⟨hp.one_le, h⟩, hp⟩
      · rintro ⟨⟨_, h⟩, hp⟩; exact ⟨⟨hp.two_le, h⟩, hp⟩
    rw [hs]
    apply Finset.sum_congr rfl
    intro n hn
    have hp : n.Prime := (Finset.mem_filter.mp hn).2
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hp.one_lt)
    rw [div_mul_eq_mul_div, pow_two, mul_assoc, mul_inv_cancel₀ hl.ne', mul_one]
  rw [e1, e2] at h2
  unfold KM
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

def u (n : ℕ) : ℝ := Real.log n ^ 2 / ((n:ℝ) - 1) ^ 2

theorem u_nonneg (n : ℕ) : 0 ≤ u n := div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem u_le (n : ℕ) : u n ≤ 64 * (n:ℝ) ^ (-3/2 : ℝ) := by
  rcases lt_or_ge n 2 with hn | hn
  · have : u n = 0 := by interval_cases n <;> simp [u]
    rw [this]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0:ℝ) < n := by linarith
    have hlog : Real.log n ≤ 4 * (n:ℝ) ^ (1/4 : ℝ) := by
      have := Real.log_le_rpow_div (x := n) hpos.le (ε := 1/4) (by norm_num)
      calc Real.log n ≤ _ := this
        _ = 4 * (n:ℝ) ^ (1/4 : ℝ) := by ring
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    have h4 : ((n:ℝ) ^ (1/4:ℝ)) ^ 2 = (n:ℝ) ^ (1/2:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
    have hsq : Real.log n ^ 2 ≤ 16 * (n:ℝ) ^ (1/2:ℝ) := by
      have := pow_le_pow_left₀ hlog0 hlog 2
      rw [mul_pow, h4] at this
      linarith
    have hr : (n:ℝ) ^ (-3/2:ℝ) * (n:ℝ) ^ 2 = (n:ℝ) ^ (1/2:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hpos]; norm_num
    unfold u
    rw [div_le_iff₀ (by nlinarith)]
    have hq : (n:ℝ) ^ 2 ≤ 4 * ((n:ℝ) - 1) ^ 2 := by nlinarith
    have hp : 0 ≤ (n:ℝ) ^ (-3/2:ℝ) := Real.rpow_nonneg hpos.le _
    nlinarith [mul_le_mul_of_nonneg_left hq hp]

theorem summable_u : Summable u :=
  Summable.of_nonneg_of_le u_nonneg u_le ((Real.summable_nat_rpow.mpr (by norm_num)).mul_left 64)

def KU : ℝ := ∑' n, u n

theorem KU_nonneg : 0 ≤ KU := tsum_nonneg u_nonneg

theorem sum_u_le (s : Finset ℕ) : ∑ n ∈ s, u n ≤ KU :=
  summable_u.sum_le_tsum s (fun i _ => u_nonneg i)

theorem prime_aux_le {q : ℕ} (hq : q.Prime) : Real.log q / ((q:ℝ) * ((q:ℝ) - 1)) ≤ 2 * u q := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hl : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) h2
  have := Real.log_two_gt_d9
  have hlpos : 0 < Real.log q := by linarith
  have hq1 : 0 < (q:ℝ) - 1 := by linarith
  calc Real.log q / ((q:ℝ) * ((q:ℝ) - 1)) ≤ (2 * Real.log q ^ 2) / ((q:ℝ) * ((q:ℝ) - 1)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith
    _ ≤ (2 * Real.log q ^ 2) / (((q:ℝ) - 1) ^ 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        nlinarith
    _ = 2 * u q := by unfold u; ring

theorem prime_w_nonneg (q : ℕ) : 0 ≤ Real.log q / ((q:ℝ) - 1) := by
  rcases Nat.lt_or_ge q 1 with h | h
  · interval_cases q; simp
  · have : (1:ℝ) ≤ q := by exact_mod_cast h
    exact div_nonneg (Real.log_nonneg this) (by linarith)

theorem prime_w_le_one {q : ℕ} (hq : q.Prime) : Real.log q / ((q:ℝ) - 1) ≤ 1 := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  rw [div_le_one (by linarith)]
  exact Real.log_le_sub_one_of_pos (by linarith)

theorem prime_w_eq {q : ℕ} (hq : q.Prime) :
    Real.log q / ((q:ℝ) - 1) = Real.log q / q + Real.log q / ((q:ℝ) * ((q:ℝ) - 1)) := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have h0 : (q:ℝ) ≠ 0 := by positivity
  have h1 : (q:ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

theorem sum_prime_aux_le (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) :
    ∑ q ∈ s, Real.log q / ((q:ℝ) * ((q:ℝ) - 1)) ≤ 2 * KU := by
  calc ∑ q ∈ s, Real.log q / ((q:ℝ) * ((q:ℝ) - 1)) ≤ ∑ q ∈ s, 2 * u q :=
        Finset.sum_le_sum (fun q hq => prime_aux_le (hs q hq))
    _ = 2 * ∑ q ∈ s, u q := by rw [Finset.mul_sum]
    _ ≤ 2 * KU := by linarith [sum_u_le s]

theorem sum_w_sq_le (s : Finset ℕ) :
    ∑ q ∈ s, (Real.log q / ((q:ℝ) - 1)) ^ 2 ≤ KU := by
  calc ∑ q ∈ s, (Real.log q / ((q:ℝ) - 1)) ^ 2 = ∑ q ∈ s, u q :=
        Finset.sum_congr rfl (fun q _ => by unfold u; rw [div_pow])
    _ ≤ KU := sum_u_le s

theorem prime_aux_nonneg (q : ℕ) : 0 ≤ Real.log q / ((q:ℝ) * ((q:ℝ) - 1)) := by
  rcases Nat.lt_or_ge q 1 with h | h
  · interval_cases q; simp
  · have : (1:ℝ) ≤ q := by exact_mod_cast h
    exact div_nonneg (Real.log_nonneg this) (mul_nonneg (by linarith) (by linarith))

theorem sum_w_le {z : ℝ} (hz : 1 ≤ z) :
    ∑ q ∈ PU z, Real.log q / ((q:ℝ) - 1) ≤ Real.log z + KM + 2 * KU := by
  have hP : ∀ q ∈ PU z, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  rw [Finset.sum_congr rfl (fun q hq => prime_w_eq (hP q hq)), Finset.sum_add_distrib]
  have h1 := (abs_le.mp (mertens_prime_aux hz)).2
  have h2 := sum_prime_aux_le (PU z) hP
  linarith

theorem sum_erase_eq (s : Finset ℕ) (f : ℕ → ℝ) (e : ℕ) :
    ∑ q ∈ s.erase e, f q = ∑ q ∈ s, f q - if e ∈ s then f e else 0 := by
  by_cases h : e ∈ s
  · rw [Finset.sum_erase_eq_sub h, if_pos h]
  · rw [Finset.erase_eq_of_notMem h, if_neg h, sub_zero]

end LowBand.MertensAux
end
end Src_LowBand_MertensAux1

section Src_LowBand_MertensAux2

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace LowBand.MertensAux

def clamp (a t : ℝ) : ℝ := max 0 (min a t)

theorem continuous_clamp (a : ℝ) : Continuous (clamp a) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clamp_mem {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : clamp a t ∈ Set.Icc 0 a :=
  ⟨le_max_left _ _, max_le ha (min_le_left _ _)⟩

theorem clamp_of_mem {a t : ℝ} (ht : t ∈ Set.Icc 0 a) : clamp a t = t := by
  simp only [clamp, min_eq_right ht.2, max_eq_right ht.1]

theorem continuousOn_of_hasDerivAt {G G' : ℝ → ℝ} {s : Set ℝ} (hG : ∀ x ∈ s, HasDerivAt G (G' x) x) :
    ContinuousOn G s :=
  fun x hx => (hG x hx).continuousAt.continuousWithinAt

theorem continuous_clampExt {G : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hG : ContinuousOn G (Set.Icc 0 a)) :
    Continuous (fun t => G (clamp a t)) :=
  hG.comp_continuous (continuous_clamp a) (clamp_mem ha)

theorem Ioc_zero_eq_Icc_one (N : ℕ) : Finset.Ioc 0 N = Finset.Icc 1 N := by
  ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega

def fP (n : ℕ) : ℝ := if n.Prime then Real.log n / n else 0

theorem fP_nonneg (n : ℕ) : 0 ≤ fP n := by
  unfold fP
  split_ifs with h
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast h.one_le)) (Nat.cast_nonneg _)
  · exact le_rfl

theorem partialSum_fP (x : ℝ) :
    ReflectedPrincipal.partialSum fP x = ∑ q ∈ PU x, Real.log q / q := by
  rw [ReflectedPrincipal.partialSum, ReflectedPrincipal.below, Ioc_zero_eq_Icc_one, PU, Finset.sum_filter]
  rfl

theorem partialSum_fP_mono : Monotone (ReflectedPrincipal.partialSum fP) := by
  intro x y hxy
  unfold ReflectedPrincipal.partialSum ReflectedPrincipal.below
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy))
    (fun n _ _ => fP_nonneg n)

theorem weight_inv {T a : ℝ} (hT : 2 ≤ T) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {G G' : ℝ → ℝ} {A : ℝ}
    (hG : ∀ x ∈ Set.Icc 0 a, HasDerivAt G (G' x) x) (hG' : ContinuousOn G' (Set.Icc 0 a))
    (hb : ∀ x ∈ Set.Icc 0 a, |G x| ≤ A ∧ |G' x| ≤ A) :
    |∑ q ∈ PU (T ^ a), Real.log q / q * G (Real.log q / Real.log T)
      - Real.log T * ∫ x in (0:ℝ)..a, G x| ≤ 2 * KM * A := by
  set L := Real.log T with hLdef
  have hT0 : 0 < T := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hA : 0 ≤ A := (abs_nonneg _).trans (hb 0 ⟨le_rfl, ha0⟩).1
  set x := T ^ a with hxdef
  have hx1 : 1 ≤ x := Real.one_le_rpow (by linarith) ha0
  have hx0 : 0 < x := by linarith
  have hlogx : Real.log x = a * L := Real.log_rpow hT0 a
  set v : ℝ → ℝ := fun u => Real.log u / L with hvdef
  have hv : ∀ u ∈ Set.Icc 1 x, v u ∈ Set.Icc 0 a := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    refine ⟨div_nonneg (Real.log_nonneg hu.1) hL.le, ?_⟩
    rw [div_le_iff₀ hL, ← hlogx]
    exact Real.log_le_log hu0 hu.2
  have hvx : v x = a := by
    simp only [hvdef, hlogx]; field_simp
  have hv1 : v 1 = 0 := by simp [hvdef]
  have hvd : ∀ u, 0 < u → HasDerivAt v (u⁻¹ / L) u :=
    fun u hu => (Real.hasDerivAt_log hu.ne').div_const L
  set w : ℝ → ℝ := fun u => G (v u) with hwdef
  set w' : ℝ → ℝ := fun u => G' (v u) * (u⁻¹ / L) with hw'def
  have hw : ∀ u ∈ Set.Icc 1 x, HasDerivAt w (w' u) u :=
    fun u hu => (hG (v u) (hv u hu)).comp u (hvd u (by linarith [hu.1]))
  have hlogc : ContinuousOn Real.log (Set.Icc 1 x) :=
    Real.continuousOn_log.mono (fun u hu => by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hu.1])
  have hvc : ContinuousOn v (Set.Icc 1 x) := hlogc.div_const L
  have hinvc : ContinuousOn (fun u : ℝ => u⁻¹) (Set.Icc 1 x) :=
    continuousOn_inv₀.mono (fun u hu => by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hu.1])
  have hw' : ContinuousOn w' (Set.Icc 1 x) :=
    (hG'.comp hvc (fun u hu => hv u hu)).mul (hinvc.div_const L)
  have huI : Set.uIcc 1 x = Set.Icc 1 x := Set.uIcc_of_le hx1

  have ps := ReflectedPrincipal.partial_summation fP (by simp [fP, Nat.not_prime_zero]) hx1 hw hw'
  set R := ReflectedPrincipal.partialSum fP with hRdef
  have hS : ReflectedPrincipal.partialSum (fun n => w n * fP n) x
      = ∑ q ∈ PU x, Real.log q / q * G (Real.log q / L) := by
    rw [ReflectedPrincipal.partialSum, ReflectedPrincipal.below, Ioc_zero_eq_Icc_one, PU, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    simp only [hwdef, hvdef, fP]
    split_ifs <;> ring
  rw [hS] at ps

  set E : ℝ → ℝ := fun u => R u - Real.log u with hEdef
  have hE : ∀ u, 1 ≤ u → |E u| ≤ KM := by
    intro u hu
    simp only [hEdef, hRdef, partialSum_fP]
    exact mertens_prime_aux hu

  have hiR : IntervalIntegrable (fun u => w' u * R u) volume 1 x :=
    (partialSum_fP_mono.intervalIntegrable).continuousOn_mul (by rw [huI]; exact hw')
  have hiL : IntervalIntegrable (fun u => w' u * Real.log u) volume 1 x :=
    ContinuousOn.intervalIntegrable (by rw [huI]; exact hw'.mul hlogc)
  have hiE : IntervalIntegrable (fun u => w' u * E u) volume 1 x := by
    have := hiR.sub hiL
    refine this.congr (fun u _ => ?_)
    simp only [hEdef]; ring
  have hsplit : ∫ u in (1:ℝ)..x, w' u * R u
      = (∫ u in (1:ℝ)..x, w' u * Real.log u) + ∫ u in (1:ℝ)..x, w' u * E u := by
    rw [← intervalIntegral.integral_add hiL hiE]
    apply intervalIntegral.integral_congr
    intro u _
    simp only [hEdef]; ring

  set Gc : ℝ → ℝ := fun t => G (clamp a t) with hGcdef
  have hGcont : ContinuousOn G (Set.Icc 0 a) := continuousOn_of_hasDerivAt hG
  have hGc : Continuous Gc := continuous_clampExt ha0 hGcont
  have hGceq : ∀ s ∈ Set.Icc 0 a, Gc s = G s := fun s hs => by simp only [hGcdef, clamp_of_mem hs]
  set Γ : ℝ → ℝ := fun s => ∫ t in (0:ℝ)..s, Gc t with hΓdef
  have hΓ : ∀ s, HasDerivAt Γ (Gc s) s := fun s => (hGc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hΓc : Continuous Γ := continuous_iff_continuousAt.mpr fun s => (hΓ s).continuousAt
  have hΓa : Γ a = ∫ t in (0:ℝ)..a, G t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le ha0] at ht
    exact hGceq t ht
  set H : ℝ → ℝ := fun u => w u * Real.log u - L * Γ (v u) with hHdef
  have hmain : ∫ u in (1:ℝ)..x, w' u * Real.log u = H x - H 1 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx1
    · exact ((continuousOn_of_hasDerivAt hw).mul hlogc).sub
        (continuousOn_const.mul (hΓc.comp_continuousOn hvc))
    · intro u hu
      have hu' : u ∈ Set.Icc 1 x := Set.Ioo_subset_Icc_self hu
      have hu0 : 0 < u := by linarith [hu.1]
      have h1 : HasDerivAt H (w' u * Real.log u + w u * u⁻¹ - L * (Gc (v u) * (u⁻¹ / L))) u :=
        ((hw u hu').mul (Real.hasDerivAt_log hu0.ne')).sub
          (((hΓ (v u)).comp u (hvd u hu0)).const_mul L)
      refine h1.congr_deriv ?_
      rw [hGceq _ (hv u hu')]
      simp only [hwdef]
      field_simp
      ring
    · exact hiL
  have hH1 : H 1 = 0 := by
    simp only [hHdef, Real.log_one, mul_zero, hv1, zero_sub, hΓdef, intervalIntegral.integral_same, mul_zero,
      neg_zero]
  have hHx : H x = G a * (a * L) - L * ∫ t in (0:ℝ)..a, G t := by
    simp only [hHdef, hwdef, hvx, hlogx]
    rw [← hΓa]

  have hint : |∫ u in (1:ℝ)..x, w' u * E u| ≤ KM * A := by
    have hb' : ∫ u in (1:ℝ)..x, A * KM / L * u⁻¹ = A * KM * a := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos hx0, div_one, hlogx]
      field_simp
    have hbi : IntervalIntegrable (fun u : ℝ => A * KM / L * u⁻¹) volume 1 x :=
      ContinuousOn.intervalIntegrable (by rw [huI]; exact continuousOn_const.mul hinvc)
    have hpt : ∀ u ∈ Set.Ioc 1 x, ‖w' u * E u‖ ≤ A * KM / L * u⁻¹ := by
      intro u hu
      have hu' : u ∈ Set.Icc 1 x := Set.Ioc_subset_Icc_self hu
      have hu0 : 0 < u := by linarith [hu.1]
      have hp : 0 < u⁻¹ / L := div_pos (inv_pos.mpr hu0) hL
      rw [Real.norm_eq_abs]
      show |G' (v u) * (u⁻¹ / L) * E u| ≤ _
      rw [abs_mul, abs_mul, abs_of_pos hp]
      calc |G' (v u)| * (u⁻¹ / L) * |E u| ≤ A * (u⁻¹ / L) * KM :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hb _ (hv u hu')).2 hp.le) (hE u hu'.1)
              (abs_nonneg _) (mul_nonneg hA hp.le)
        _ = A * KM / L * u⁻¹ := by ring
    have := intervalIntegral.norm_integral_le_of_norm_le hx1 (ae_of_all _ hpt) hbi
    rw [Real.norm_eq_abs, hb'] at this
    have hKM := KM_pos
    nlinarith [mul_le_mul_of_nonneg_left ha1 (mul_nonneg hA hKM.le)]

  have hwx : w x = G a := by simp only [hwdef, hvx]
  have hRx : R x = a * L + E x := by simp only [hEdef, hlogx]; ring
  have hGa : |G a| ≤ A := (hb a ⟨ha0, le_rfl⟩).1
  have hEx := hE x hx1
  have key : ∑ q ∈ PU x, Real.log q / q * G (Real.log q / L) - L * ∫ t in (0:ℝ)..a, G t
      = G a * E x - ∫ u in (1:ℝ)..x, w' u * E u := by
    rw [ps, hsplit, hmain, hH1, hHx, hwx, hRx]
    ring
  rw [key]
  calc |G a * E x - ∫ u in (1:ℝ)..x, w' u * E u|
      ≤ |G a * E x| + |∫ u in (1:ℝ)..x, w' u * E u| := abs_sub _ _
    _ ≤ A * KM + KM * A := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul hGa hEx (abs_nonneg _) hA) hint
    _ = 2 * KM * A := by ring

theorem weight {T a : ℝ} (hT : 2 ≤ T) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {G G' : ℝ → ℝ} {A : ℝ}
    (hG : ∀ x ∈ Set.Icc 0 a, HasDerivAt G (G' x) x) (hG' : ContinuousOn G' (Set.Icc 0 a))
    (hb : ∀ x ∈ Set.Icc 0 a, |G x| ≤ A ∧ |G' x| ≤ A) (excl : ℕ) :
    |∑ q ∈ (PU (T ^ a)).erase excl, Real.log q / ((q:ℝ) - 1) * G (Real.log q / Real.log T)
      - Real.log T * ∫ x in (0:ℝ)..a, G x| ≤ (2 * KM + 2 * KU + 1) * A := by
  set L := Real.log T with hLdef
  have hT0 : 0 < T := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hA : 0 ≤ A := (abs_nonneg _).trans (hb 0 ⟨le_rfl, ha0⟩).1
  set x := T ^ a with hxdef
  have hx1 : 1 ≤ x := Real.one_le_rpow (by linarith) ha0
  have hlogx : Real.log x = a * L := Real.log_rpow hT0 a
  have hy : ∀ q ∈ PU x, Real.log q / L ∈ Set.Icc 0 a := by
    intro q hq
    obtain ⟨hp, hqx⟩ := (mem_PU (by linarith)).mp hq
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hp.one_le
    refine ⟨div_nonneg (Real.log_nonneg hq1) hL.le, ?_⟩
    rw [div_le_iff₀ hL, ← hlogx]
    exact Real.log_le_log (by linarith) hqx
  have hP : ∀ q ∈ PU x, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have h0 := weight_inv hT ha0 ha1 hG hG' hb
  rw [sum_erase_eq]
  have hsplit : ∑ q ∈ PU x, Real.log q / ((q:ℝ) - 1) * G (Real.log q / L)
      = ∑ q ∈ PU x, Real.log q / q * G (Real.log q / L)
        + ∑ q ∈ PU x, Real.log q / ((q:ℝ) * ((q:ℝ) - 1)) * G (Real.log q / L) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    rw [prime_w_eq (hP q hq)]; ring
  have h1 : |∑ q ∈ PU x, Real.log q / ((q:ℝ) * ((q:ℝ) - 1)) * G (Real.log q / L)| ≤ 2 * KU * A := by
    calc _ ≤ ∑ q ∈ PU x, |Real.log q / ((q:ℝ) * ((q:ℝ) - 1)) * G (Real.log q / L)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ PU x, Real.log q / ((q:ℝ) * ((q:ℝ) - 1)) * A := by
          apply Finset.sum_le_sum
          intro q hq
          rw [abs_mul, abs_of_nonneg (prime_aux_nonneg q)]
          exact mul_le_mul_of_nonneg_left (hb _ (hy q hq)).1 (prime_aux_nonneg q)
      _ = (∑ q ∈ PU x, Real.log q / ((q:ℝ) * ((q:ℝ) - 1))) * A := by rw [Finset.sum_mul]
      _ ≤ 2 * KU * A := mul_le_mul_of_nonneg_right (sum_prime_aux_le _ hP) hA
  have h2 : |if excl ∈ PU x then Real.log excl / ((excl:ℝ) - 1) * G (Real.log excl / L) else 0| ≤ A := by
    split_ifs with h
    · rw [abs_mul, abs_of_nonneg (prime_w_nonneg excl)]
      calc _ ≤ 1 * A := mul_le_mul (prime_w_le_one (hP _ h)) (hb _ (hy _ h)).1 (abs_nonneg _) zero_le_one
        _ = A := one_mul A
    · simpa using hA
  rw [hsplit]
  have e : ∑ q ∈ PU x, Real.log q / q * G (Real.log q / L)
        + ∑ q ∈ PU x, Real.log q / ((q:ℝ) * ((q:ℝ) - 1)) * G (Real.log q / L)
        - (if excl ∈ PU x then Real.log excl / ((excl:ℝ) - 1) * G (Real.log excl / L) else 0)
        - L * ∫ x in (0:ℝ)..a, G x
      = (∑ q ∈ PU x, Real.log q / q * G (Real.log q / L) - L * ∫ x in (0:ℝ)..a, G x)
        + ∑ q ∈ PU x, Real.log q / ((q:ℝ) * ((q:ℝ) - 1)) * G (Real.log q / L)
        - (if excl ∈ PU x then Real.log excl / ((excl:ℝ) - 1) * G (Real.log excl / L) else 0) := by ring
  rw [e]
  calc _ ≤ |(∑ q ∈ PU x, Real.log q / q * G (Real.log q / L) - L * ∫ x in (0:ℝ)..a, G x)
        + ∑ q ∈ PU x, Real.log q / ((q:ℝ) * ((q:ℝ) - 1)) * G (Real.log q / L)|
        + |if excl ∈ PU x then Real.log excl / ((excl:ℝ) - 1) * G (Real.log excl / L) else 0| :=
        abs_sub _ _
    _ ≤ (2 * KM * A + 2 * KU * A) + A := add_le_add ((abs_add_le _ _).trans (add_le_add h0 h1)) h2
    _ = (2 * KM + 2 * KU + 1) * A := by ring

end LowBand.MertensAux
end
end Src_LowBand_MertensAux2

section Src_LowBand_MertensAux3

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace LowBand.MertensAux

def CW : ℝ := 2 * KM + 2 * KU + 1

theorem CW_nonneg : 0 ≤ CW := by
  have := KM_pos; have := KU_nonneg; unfold CW; linarith

theorem rpow_log_div {T : ℝ} (hT : 1 < T) {q : ℝ} (hq : 0 < q) : T ^ (Real.log q / Real.log T) = q := by
  rw [Real.rpow_def_of_pos (by linarith)]
  have hL : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have : Real.log T * (Real.log q / Real.log T) = Real.log q := by field_simp
  rw [this, Real.exp_log hq]

theorem pairs {T a : ℝ} (hT : 2 ≤ T) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {g g' : ℝ → ℝ} {A : ℝ}
    (hg : ∀ x ∈ Set.Icc 0 a, HasDerivAt g (g' x) x) (hg' : ContinuousOn g' (Set.Icc 0 a))
    (hb : ∀ x ∈ Set.Icc 0 a, |g x| ≤ A ∧ |g' x| ≤ A) (excl : ℕ) :
    |∑ q₁ ∈ (PU (T ^ a)).erase excl, ∑ q₂ ∈ ((PU (T ^ a / q₁)).erase excl).erase q₁,
        Real.log q₁ * Real.log q₂ / (((q₁:ℝ) - 1) * ((q₂:ℝ) - 1)) * g ((Real.log q₁ + Real.log q₂) / Real.log T)
      - Real.log T ^ 2 * ∫ s in (0:ℝ)..a, s * g s|
      ≤ (2 * CW + 2 * CW * (KM + 2 * KU) + 2 * KU) * A * Real.log T := by
  set L := Real.log T with hLdef
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hL : 0 < L := Real.log_pos hT1
  have hL2 : 1 ≤ 2 * L := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hT
    linarith
  have hA : 0 ≤ A := (abs_nonneg _).trans (hb 0 ⟨le_rfl, ha0⟩).1
  set x := T ^ a with hxdef
  have hx1 : 1 ≤ x := Real.one_le_rpow (by linarith) ha0
  have hlogx : Real.log x = a * L := Real.log_rpow hT0 a

  have hgcont : ContinuousOn g (Set.Icc 0 a) := continuousOn_of_hasDerivAt hg
  set gc : ℝ → ℝ := fun t => g (clamp a t) with hgcdef
  have hgc : Continuous gc := continuous_clampExt ha0 hgcont
  have hgceq : ∀ s ∈ Set.Icc 0 a, gc s = g s := fun s hs => by simp only [hgcdef, clamp_of_mem hs]
  have hgcb : ∀ t, |gc t| ≤ A := fun t => (hb _ (clamp_mem ha0 t)).1
  set Ψ : ℝ → ℝ := fun y => ∫ t in y..a, gc t with hΨdef
  have hΨd : ∀ y, HasDerivAt Ψ (-gc y) y := by
    intro y
    have h := ((hgc.integral_hasStrictDerivAt a y).hasDerivAt).neg
    have e : Ψ = fun y => -∫ t in a..y, gc t := by
      funext y; simp only [hΨdef]; rw [intervalIntegral.integral_symm]
    rw [e]; exact h
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.mpr fun y => (hΨd y).continuousAt
  have hΨb : ∀ y ∈ Set.Icc 0 a, |Ψ y| ≤ A ∧ |(fun y => -gc y) y| ≤ A := by
    intro y hy
    refine ⟨?_, by simp only [abs_neg]; exact hgcb y⟩
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := a) (C := A) (f := gc)
      (fun t _ => by rw [Real.norm_eq_abs]; exact hgcb t)
    rw [Real.norm_eq_abs] at this
    calc |Ψ y| ≤ A * |a - y| := this
      _ ≤ A * 1 := by
          apply mul_le_mul_of_nonneg_left _ hA
          rw [abs_of_nonneg (by linarith [hy.2])]; linarith [hy.1]
      _ = A := mul_one A

  have hIBP : ∫ y in (0:ℝ)..a, Ψ y = ∫ s in (0:ℝ)..a, s * g s := by
    have hderiv : ∀ y ∈ Set.uIcc 0 a, HasDerivAt (fun y => y * Ψ y) (1 * Ψ y + y * (-gc y)) y :=
      fun y _ => (hasDerivAt_id' y).mul (hΨd y)
    have hcont : Continuous (fun y => 1 * Ψ y + y * (-gc y)) :=
      (continuous_const.mul hΨc).add (continuous_id.mul hgc.neg)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 a)
    have hΨa : Ψ a = 0 := intervalIntegral.integral_same
    simp only [hΨa, mul_zero, zero_mul, sub_zero] at h
    have h2 : ∫ y in (0:ℝ)..a, (1 * Ψ y + y * (-gc y))
        = (∫ y in (0:ℝ)..a, Ψ y) - ∫ y in (0:ℝ)..a, y * gc y := by
      have hc2 : Continuous (fun y => y * gc y) := continuous_id.mul hgc
      rw [← intervalIntegral.integral_sub (hΨc.intervalIntegrable 0 a) (hc2.intervalIntegrable 0 a)]
      apply intervalIntegral.integral_congr; intro y _; ring
    have h3 : ∫ y in (0:ℝ)..a, y * gc y = ∫ s in (0:ℝ)..a, s * g s := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le ha0] at hy
      simp only [hgceq y hy]
    linarith

  have hout := weight hT ha0 ha1 (G := Ψ) (G' := fun y => -gc y) (fun y _ => hΨd y)
    hgc.neg.continuousOn hΨb excl
  rw [← hLdef, ← hxdef] at hout

  have hinner : ∀ q₁ ∈ (PU x).erase excl,
      |∑ q₂ ∈ ((PU (x / q₁)).erase excl).erase q₁,
          Real.log q₂ / ((q₂:ℝ) - 1) * g (Real.log q₁ / L + Real.log q₂ / L)
        - L * Ψ (Real.log q₁ / L)| ≤ CW * A + Real.log q₁ / ((q₁:ℝ) - 1) * A := by
    intro q₁ hq₁
    have hq₁P := Finset.mem_of_mem_erase hq₁
    obtain ⟨hp₁, hq₁x⟩ := (mem_PU (by linarith)).mp hq₁P
    have hq₁pos : (0:ℝ) < q₁ := by exact_mod_cast hp₁.pos
    have hq₁1 : (1:ℝ) ≤ q₁ := by exact_mod_cast hp₁.one_le
    set y₁ := Real.log q₁ / L with hy₁def
    have hy₁0 : 0 ≤ y₁ := div_nonneg (Real.log_nonneg hq₁1) hL.le
    have hy₁a : y₁ ≤ a := by
      rw [hy₁def, div_le_iff₀ hL, ← hlogx]; exact Real.log_le_log hq₁pos hq₁x
    set a₁ := a - y₁ with ha₁def
    have ha₁0 : 0 ≤ a₁ := by linarith
    have ha₁1 : a₁ ≤ 1 := by linarith
    have hxa₁ : T ^ a₁ = x / q₁ := by
      rw [ha₁def, Real.rpow_sub hT0, hy₁def, hLdef, rpow_log_div hT1 hq₁pos]
    have hmap : ∀ t ∈ Set.Icc 0 a₁, y₁ + t ∈ Set.Icc 0 a :=
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h := weight hT ha₁0 ha₁1 (G := fun t => g (y₁ + t)) (G' := fun t => g' (y₁ + t))
      (fun t ht => HasDerivAt.comp_const_add y₁ t (hg _ (hmap t ht)))
      (hg'.comp (continuousOn_const.add continuousOn_id) hmap)
      (fun t ht => hb _ (hmap t ht)) excl
    rw [hxa₁, ← hLdef] at h
    have hint : ∫ t in (0:ℝ)..a₁, g (y₁ + t) = Ψ y₁ := by
      rw [intervalIntegral.integral_comp_add_left g y₁]
      have e2 : y₁ + a₁ = a := by rw [ha₁def]; ring
      rw [add_zero, e2]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hy₁a] at ht
      exact (hgceq t ⟨by linarith [ht.1], ht.2⟩).symm
    rw [hint] at h
    have hwA : 0 ≤ Real.log q₁ / ((q₁:ℝ) - 1) * A := mul_nonneg (prime_w_nonneg q₁) hA
    by_cases hmem : q₁ ∈ (PU (x / q₁)).erase excl
    · rw [Finset.sum_erase_eq_sub hmem]
      have hrem : |Real.log q₁ / ((q₁:ℝ) - 1) * g (y₁ + Real.log q₁ / L)|
          ≤ Real.log q₁ / ((q₁:ℝ) - 1) * A := by
        rw [abs_mul, abs_of_nonneg (prime_w_nonneg q₁)]
        apply mul_le_mul_of_nonneg_left _ (prime_w_nonneg q₁)
        have hq : (q₁:ℝ) ≤ x / q₁ :=
          ((mem_PU (div_nonneg (by linarith) hq₁pos.le)).mp (Finset.mem_of_mem_erase hmem)).2
        have hl : Real.log q₁ ≤ Real.log (T ^ a₁) := Real.log_le_log hq₁pos (by rw [hxa₁]; exact hq)
        rw [Real.log_rpow hT0, ← hLdef] at hl
        have hy₁a₁ : y₁ ≤ a₁ := by rw [hy₁def, div_le_iff₀ hL]; exact hl
        rw [← hy₁def]
        exact (hb _ ⟨by linarith, by linarith⟩).1
      have e : ∑ q₂ ∈ (PU (x / q₁)).erase excl, Real.log q₂ / ((q₂:ℝ) - 1) * g (y₁ + Real.log q₂ / L)
            - Real.log q₁ / ((q₁:ℝ) - 1) * g (y₁ + Real.log q₁ / L) - L * Ψ y₁
          = (∑ q₂ ∈ (PU (x / q₁)).erase excl, Real.log q₂ / ((q₂:ℝ) - 1) * g (y₁ + Real.log q₂ / L)
            - L * Ψ y₁) - Real.log q₁ / ((q₁:ℝ) - 1) * g (y₁ + Real.log q₁ / L) := by ring
      rw [e]
      exact (abs_sub _ _).trans (add_le_add h hrem)
    · rw [Finset.erase_eq_of_notMem hmem]
      exact h.trans (le_add_of_nonneg_right hwA)

  have hsum : (∑ q₁ ∈ (PU x).erase excl, ∑ q₂ ∈ ((PU (x / q₁)).erase excl).erase q₁,
        Real.log q₁ * Real.log q₂ / (((q₁:ℝ) - 1) * ((q₂:ℝ) - 1)) * g ((Real.log q₁ + Real.log q₂) / L))
      = ∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1) *
          (∑ q₂ ∈ ((PU (x / q₁)).erase excl).erase q₁,
            Real.log q₂ / ((q₂:ℝ) - 1) * g (Real.log q₁ / L + Real.log q₂ / L)) := by
    apply Finset.sum_congr rfl; intro q₁ _; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q₂ _; rw [add_div, ← div_mul_div_comm]; ring
  rw [hsum, ← hIBP]
  set I : ℕ → ℝ := fun q₁ => ∑ q₂ ∈ ((PU (x / q₁)).erase excl).erase q₁,
    Real.log q₂ / ((q₂:ℝ) - 1) * g (Real.log q₁ / L + Real.log q₂ / L) with hIdef
  have hd1 : ∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1) * I q₁
      = ∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1) * (I q₁ - L * Ψ (Real.log q₁ / L))
        + L * ∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1) * Ψ (Real.log q₁ / L) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro q _; ring
  have hdecomp : ∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1) * I q₁
        - L ^ 2 * ∫ y in (0:ℝ)..a, Ψ y
      = ∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1) * (I q₁ - L * Ψ (Real.log q₁ / L))
        + L * (∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1) * Ψ (Real.log q₁ / L)
          - L * ∫ y in (0:ℝ)..a, Ψ y) := by
    rw [hd1]; ring
  rw [hdecomp]
  have hB1 : |∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1) * (I q₁ - L * Ψ (Real.log q₁ / L))|
      ≤ CW * A * (L + KM + 2 * KU) + A * KU := by
    calc _ ≤ ∑ q₁ ∈ (PU x).erase excl, |Real.log q₁ / ((q₁:ℝ) - 1) * (I q₁ - L * Ψ (Real.log q₁ / L))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q₁ ∈ (PU x).erase excl,
            (CW * A * (Real.log q₁ / ((q₁:ℝ) - 1)) + A * (Real.log q₁ / ((q₁:ℝ) - 1)) ^ 2) := by
          apply Finset.sum_le_sum; intro q hq
          rw [abs_mul, abs_of_nonneg (prime_w_nonneg q)]
          calc Real.log q / ((q:ℝ) - 1) * |I q - L * Ψ (Real.log q / L)|
              ≤ Real.log q / ((q:ℝ) - 1) * (CW * A + Real.log q / ((q:ℝ) - 1) * A) :=
                mul_le_mul_of_nonneg_left (hinner q hq) (prime_w_nonneg q)
            _ = _ := by ring
      _ = CW * A * ∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1)
            + A * ∑ q₁ ∈ (PU x).erase excl, (Real.log q₁ / ((q₁:ℝ) - 1)) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ CW * A * (L + KM + 2 * KU) + A * KU := by
          have h1 : ∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1)
              ≤ ∑ q₁ ∈ PU x, Real.log q₁ / ((q₁:ℝ) - 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun q _ _ => prime_w_nonneg q)
          have h2 := sum_w_le hx1
          have h3 := sum_w_sq_le ((PU x).erase excl)
          have h4 : Real.log x ≤ L := by rw [hlogx]; nlinarith
          have hCWA : 0 ≤ CW * A := mul_nonneg CW_nonneg hA
          have h5 : ∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1) ≤ L + KM + 2 * KU := by linarith
          nlinarith [mul_le_mul_of_nonneg_left h5 hCWA, mul_le_mul_of_nonneg_left h3 hA]
  have hB2 : |L * (∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1) * Ψ (Real.log q₁ / L)
          - L * ∫ y in (0:ℝ)..a, Ψ y)| ≤ L * (CW * A) := by
    rw [abs_mul, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left hout hL.le
  have k1 := mul_le_mul_of_nonneg_left hL2
    (mul_nonneg (mul_nonneg CW_nonneg hA) (by linarith [KM_pos, KU_nonneg] : 0 ≤ KM + 2 * KU))
  have k2 := mul_le_mul_of_nonneg_left hL2 (mul_nonneg hA KU_nonneg)
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ (CW * A * (L + KM + 2 * KU) + A * KU) + L * (CW * A) := add_le_add hB1 hB2
    _ ≤ (2 * CW + 2 * CW * (KM + 2 * KU) + 2 * KU) * A * L := by linarith

end LowBand.MertensAux
end
end Src_LowBand_MertensAux3

section Src_LowBand_Mertens

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

def primesUpTo (z : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime

end LowBand
end
end Src_LowBand_Mertens

section Src_LowBand_ClassesAux1

noncomputable section
open scoped BigOperators

namespace LowBand.ClassesAux

open LowBand

end LowBand.ClassesAux
end
end Src_LowBand_ClassesAux1

section Src_LowBand_ClassesAux2

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand.ClassesAux

open LowBand

theorem log_Y {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {T : ℝ} (hT : 0 < T) :
    Real.log ((n : ℝ) * T / (2 * π * p)) = Real.log n + Real.log T - Real.log (2 * π) - Real.log p := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have h2 : (2 * π : ℝ) ≠ 0 := by positivity
  rw [Real.log_div (mul_ne_zero hn' hT.ne') (mul_ne_zero h2 hp'), Real.log_mul hn' hT.ne',
    Real.log_mul h2 hp']
  ring

end LowBand.ClassesAux
end
end Src_LowBand_ClassesAux2

section Src_LowBand_ClassesAux3

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand.ClassesAux

open LowBand

end LowBand.ClassesAux
end
end Src_LowBand_ClassesAux3

section Src_LowBand_Classes

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

end LowBand
end
end Src_LowBand_Classes

section Src_LowBand_Main

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

namespace MainAux

def gfun (P : ℝ → ℝ) (θ x : ℝ) : ℝ := ptaper P θ x / 2 + ∫ t in x..θ, ptaper P θ t

end MainAux

theorem one_le_log_of_three_le {T : ℝ} (hT : 3 ≤ T) : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hT

def taper78 (v : ℝ) : ℝ := 1.78 * v - 0.78 * v ^ 2

namespace MainAux

end MainAux

end LowBand
end
end Src_LowBand_Main

section Src_ReflectedInput

noncomputable section
open LowBand ShortProbe.RealResidual

namespace ReflectedInput

end ReflectedInput
end
end Src_ReflectedInput

section Src_ReflectedSmallGlobal

noncomputable section
open BHB BHB.Arith ReflectedSmall ReflectedConvolution PrincipalBand
open scoped BigOperators Real

namespace ReflectedSmallGlobal

def block (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r : ℕ)
    (D S : ℝ) (a b j : ℕ) : ℂ :=
  (rd BHB.MT.kap2 g r j:ℂ)*χ (j:ZMod q)*
    ∑ p ∈ Finset.Ioc a b, ((1-Real.log p/D)*H ((j:ℝ)/S*p)) • primeTwist χ p

lemma add_block (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r : ℕ)
    (D S : ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (j : ℕ) :
    block H χ g r D S a c j=block H χ g r D S a b j+block H χ g r D S b c j := by
  unfold block
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hab hbc,Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),mul_add]

lemma blocks (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r : ℕ)
    (D S : ℝ) {b U : ℕ} (hb : 0 < b) {E : ℝ} (hE : 0 ≤ E)
    (he : ∀ a u : ℕ, b ≤ a → a < u → u ≤ U → u ≤ 2*a →
      Summable (block H χ g r D S a u) ∧ ‖∑' j, block H χ g r D S a u j‖ ≤ E) :
    Summable (block H χ g r D S b U) ∧ ‖∑' j, block H χ g r D S b U j‖ ≤ (Nat.log 2 U+1:ℕ)*E := by
  have empty {x : ℕ} (hx : x ≤ b) : block H χ g r D S b x=0 := by
    funext j; simp [block,Finset.Ioc_eq_empty_of_le hx]
  have hi (n x : ℕ) (hx : x ≤ U) (hn : x ≤ 2^n*b) :
      Summable (block H χ g r D S b x) ∧ ‖∑' j, block H χ g r D S b x j‖ ≤ (n:ℝ)*E := by
    induction n generalizing x with
    | zero =>
      rw [empty (by simpa using hn)]
      exact ⟨summable_zero,by simp⟩
    | succ n ih =>
      let a := 2^n*b
      by_cases hh : x ≤ a
      · obtain ⟨hs,hh'⟩ := ih x hx hh
        exact ⟨hs,hh'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hE)⟩
      have hax := lt_of_not_ge hh
      have hba : b ≤ a := by
        dsimp [a]; exact Nat.le_mul_of_pos_left b (by positivity)
      have hxn : x ≤ 2*a := by simpa only [a,pow_succ,mul_assoc,mul_left_comm,mul_comm] using hn
      obtain ⟨ha,ha'⟩ := ih a (hax.le.trans hx) le_rfl
      obtain ⟨hc,hc'⟩ := he a x hba hax hx hxn
      have hf := (ha.hasSum.add hc.hasSum).congr_fun (fun j => add_block H χ g r D S hba hax.le j)
      exact ⟨hf.summable,hf.tsum_eq ▸ (norm_add_le ..).trans ((add_le_add ha' hc').trans_eq (by push_cast; ring))⟩
  exact hi (Nat.log 2 U+1) U le_rfl ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) U).le.trans
    (Nat.le_mul_of_pos_right _ hb))

theorem twisted_window {H : ℝ → ℝ} (hH : Adm H) {T h S : ℝ} (hT : 1 < T) (hh : 0 < h)
    (hS : 0 < S) {g r q : ℕ} (hg : 0 < g) (χ : DirichletCharacter ℂ q) :
    TW0 H (dconv (HighPrime.reflectedBand h T) (rd BHB.MT.kap2 g r)) (1/S) χ =
      ((1/(h*Real.log T):ℝ):ℂ)*
      ∑' j : ℕ, block H χ g r (h*Real.log T) S ⌊Real.sqrt T⌋₊ ⌊T^h⌋₊ j := by
  let a := rd BHB.MT.kap2 g r
  let z := HighPrime.reflectedBand h T
  let D := h*Real.log T
  let I := Finset.Ioc ⌊Real.sqrt T⌋₊ ⌊T^h⌋₊
  have hz := HighPrime.reflectedBand_DB hh hT
  have ha := HighPrime.reduced_kap2_DB hg r
  have hD := mul_pos hh (Real.log_pos hT)
  have hc : 0 < 1/S := by positivity
  rw [dconv_comm]
  obtain ⟨hs,he⟩ := TW0_dconv hH ha hz hc χ
  rw [he]
  let f := fun (v : ℕ × ℕ) => (a v.1:ℂ)*(z v.2:ℂ)*χ (v.1:ZMod q)*χ (v.2:ZMod q)*(H ((1/S)*v.1*v.2):ℂ)
  have hf : Summable f := by
    apply Summable.of_norm_bounded hs
    intro v
    simp only [f,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have h := mul_le_mul (χ.norm_le_one (v.1:ZMod q)) (χ.norm_le_one (v.2:ZMod q))
      (norm_nonneg _) zero_le_one
    calc
      _ = (|a v.1| *|z v.2| *|H ((1/S)*v.1*v.2)|)*(‖χ (v.1:ZMod q)‖*‖χ (v.2:ZMod q)‖) := by ring
      _ ≤ _ := by apply mul_le_of_le_one_right (by positivity); simpa using h
  change (∑' v, f v)=_
  rw [hf.tsum_prod,← tsum_mul_left]
  apply tsum_congr
  intro j
  have hi (p : ℕ) : p ∈ I ↔ Real.sqrt T < (p:ℝ) ∧ (p:ℝ) ≤ T^h := by
    simp only [I,Finset.mem_Ioc,lt_iff_not_ge,Nat.le_floor_iff (Real.sqrt_nonneg T),
      Nat.le_floor_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hT) h).le]
  have hzero (p : ℕ) (hp : p ∉ I) : f (j,p)=0 := by
    have hnp : ¬(p.Prime ∧ Real.sqrt T < (p:ℝ) ∧ (p:ℝ) ≤ T^h) := fun he => hp ((hi p).mpr he.2)
    simp [f,z,HighPrime.reflectedBand,hnp]
  rw [tsum_eq_sum hzero]
  unfold block
  rw [← mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hmem := (hi p).mp hp
  by_cases hpr : p.Prime
  · simp only [f,z,HighPrime.reflectedBand,if_pos (show p.Prime ∧ Real.sqrt T < (p:ℝ) ∧ (p:ℝ) ≤ T^h from ⟨hpr,hmem⟩),primeTwist,if_pos hpr,Complex.real_smul,
      Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,a]
    rw [show (1/S)*(j:ℝ)*p=(j:ℝ)/S*p by ring]; ring
  · simp [f,z,HighPrime.reflectedBand,primeTwist,hpr]

theorem small_conductors {y h : ℝ} (hy : y < 1/2) (hh : 0 < h) (hh₁ : h < 1)
    {H : ℝ → ℝ} (hH : Adm H) (A B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in Filter.atTop,
      SCU y H T A (dconv (HighPrime.reflectedBand h T) BHB.MT.kap2) (C/(Real.log T)^B) := by
  let P := A+B+8
  have hP : 0 < P := by dsimp [P]; omega
  obtain ⟨C,X₀,hC,hX₀,hdy⟩ := small_conductor_series P hP H hH
  let K := 324*4^P*C
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨3*K,by positivity,?_⟩
  filter_upwards [ReflectedLogBand.scales hh₁,Real.tendsto_log_atTop.eventually_ge_atTop (max (4^P) (1/h)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually_ge_atTop X₀] with T hsc hbig hx
  obtain ⟨hL,hX,hXT,hT₀⟩ := hsc
  let L := Real.log T
  let D := h*L
  let b := ⌊Real.sqrt T⌋₊
  let U := ⌊T^h⌋₊
  have hL₀ : 0 < L := by dsimp [L]; linarith
  have hT := (Real.log_nonneg_iff hT₀).mp hL₀.le
  have hT₁ : 1 < T := (Real.log_pos_iff hT₀.le).mp hL₀
  have h4L : (4:ℝ)^P ≤ L := (le_max_left ..).trans hbig
  have hD : 1 ≤ D := (div_le_iff₀ hh).mp ((le_max_right ..).trans hbig) |>.trans_eq (mul_comm ..)
  have hX' : T^h ≤ T/(2*Real.pi) := by simpa [heightScale,Real.exp_log hT₀] using hX
  have hU : (U:ℝ) ≤ T^h := Nat.floor_le (Real.rpow_pos_of_pos hT₀ _).le
  have hUT := hU.trans (hX.trans hXT)
  have hbs : T^(1/4:ℝ) ≤ (b:ℝ) := by
    have he : T^(1/4:ℝ)*T^(1/4:ℝ)=Real.sqrt T := by
      rw [← Real.rpow_add hT₀,Real.sqrt_eq_rpow]; norm_num
    have h₁ : 2 ≤ T^(1/4:ℝ) := by linarith
    have hf := Nat.lt_floor_add_one (Real.sqrt T)
    change T^(1/4:ℝ) ≤ (⌊Real.sqrt T⌋₊:ℝ)
    nlinarith only [he,h₁,hf,mul_nonneg (by linarith : 0 ≤ T^(1/4:ℝ)-1) (by linarith : 0 ≤ T^(1/4:ℝ)-2)]
  have hb : 0 < b := by exact_mod_cast (Real.rpow_pos_of_pos hT₀ (1/4:ℝ)).trans_le hbs
  have hJ : ((Nat.log 2 U+1:ℕ):ℝ) ≤ 3*L := by
    rcases Nat.eq_zero_or_pos U with hu|hu
    · rw [hu]; simp; dsimp [L]; linarith
    · have hv : (2:ℝ)^(Nat.log 2 U) ≤ T := (show (2:ℝ)^(Nat.log 2 U) ≤ U by exact_mod_cast Nat.pow_log_le_self 2 hu.ne').trans hUT
      have hl := Real.log_le_log (by positivity) hv
      rw [Real.log_pow] at hl
      have ht := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 U))
      push_cast; dsimp [L]; linarith
  intro g r q χ hg hr hq hqL hcap hχ
  have hR : ((g*r*q:ℕ):ℝ) ≤ T := hcap.trans ((Real.rpow_le_rpow_of_exponent_le hT (by linarith : y ≤ 1)).trans_eq (Real.rpow_one T))
  have hgr : ((g*r:ℕ):ℝ) ≤ Real.sqrt T := by
    apply (show ((g*r:ℕ):ℝ) ≤ (g*r*q:ℕ) by exact_mod_cast Nat.le_mul_of_pos_right (g*r) (by omega : 0 < q)).trans
    rw [Real.sqrt_eq_rpow]; exact hcap.trans (Real.rpow_le_rpow_of_exponent_le hT hy.le)
  have hgT : (g:ℝ) ≤ T := (show (g:ℝ) ≤ (g*r*q:ℕ) by exact_mod_cast
    ((Nat.le_mul_of_pos_right g hr).trans (Nat.le_mul_of_pos_right (g*r) (by omega : 0 < q)))).trans hR
  have hqr : (q:ℝ)*r ≤ T := by
    have hn : q*r ≤ g*r*q := by simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using Nat.le_mul_of_pos_left (q*r) hg
    exact (show (q:ℝ)*r ≤ (g*r*q:ℕ) by exact_mod_cast hn).trans hR
  let S := (q:ℝ)*r*T/(2*Real.pi)
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hr₀ : 0 < (r:ℝ) := by exact_mod_cast hr
  have hS : 0 < S := by dsimp [S]; positivity
  have hS₁ : S ≤ (q:ℝ)*r*T := div_le_self (by positivity) (by linarith [Real.pi_gt_three])
  have hS₂ : S ≤ T^2 := hS₁.trans (by nlinarith only [mul_le_mul_of_nonneg_right hqr hT₀.le])
  have hUS : (U:ℝ) ≤ S := by
    have hqr₁ : (1:ℝ) ≤ (q:ℝ)*r := by exact_mod_cast Nat.mul_pos (by omega : 0 < q) hr
    exact hU.trans (hX'.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left hT₀.le hqr₁) (by positivity)))
  let E := K*((q:ℝ)*r*T)/L^(B+1)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hlocal (a u : ℕ) (hba : b ≤ a) (hau : a < u) (hu : u ≤ U) (hua : u ≤ 2*a) :
      Summable (block H χ g r D S a u) ∧ ‖∑' j, block H χ g r D S a u j‖ ≤ E := by
    have hax : T^(1/4:ℝ) ≤ (a:ℝ) := hbs.trans (by exact_mod_cast hba)
    have ha₀ : (0:ℝ) < a := (Real.rpow_pos_of_pos hT₀ _).trans_le hax
    have ha₁ : (1:ℝ) ≤ a := by linarith
    have hla := Real.log_le_log (Real.rpow_pos_of_pos hT₀ _) hax
    rw [Real.log_rpow hT₀] at hla
    have hl : L ≤ 4*Real.log a := by dsimp [L]; linarith
    have hla₀ : 0 < Real.log a := by linarith
    have hq' : (q:ℝ) ≤ Real.log a^P := by
      rw [Real.rpow_natCast] at hqL
      have he : L^A*4^P ≤ L^P := (mul_le_mul_of_nonneg_left h4L (pow_nonneg hL₀.le A)).trans
        (by rw [← pow_succ]; exact pow_le_pow_right₀ hL (by dsimp [P]; omega))
      have hpow := pow_le_pow_left₀ hL₀.le hl P
      rw [mul_pow] at hpow
      apply hqL.trans
      exact (le_of_mul_le_mul_right (he.trans (hpow.trans_eq (mul_comm ..))) (by positivity : 0 < (4:ℝ)^P))
    have hYu : 1 ≤ S/a := (one_le_div ha₀).mpr ((show (a:ℝ) ≤ U by exact_mod_cast hau.le.trans hu).trans hUS)
    have hlogu : Real.log u ≤ D := by
      have hu' : (u:ℝ) ≤ T^h := (show (u:ℝ) ≤ U by exact_mod_cast hu).trans hU
      have hz := Real.log_le_log (by exact_mod_cast (hb.trans_le (hba.trans hau.le))) hu'
      simpa only [D,L,Real.log_rpow hT₀] using hz
    have hd := hdy a (hx.trans hax) q (by omega) hq' χ (SC9.primitive_ne_one hq hχ) g r a u D (S/a) hg
      le_rfl hau (by exact_mod_cast hua) hD hlogu hYu
    have hcancel : (a:ℝ)*(S/a)=S := by field_simp
    rw [hcancel] at hd
    refine ⟨hd.1,(norm_tsum_le_tsum_norm hd.1.norm).trans (hd.2.trans ?_)⟩
    have hglog : 1+Real.log g ≤ 2*L := by
      have := Real.log_le_log (by exact_mod_cast hg) hgT; dsimp [L]; linarith
    have hylog : 1+Real.log (S/a) ≤ 3*L := by
      have hz := Real.log_le_log (div_pos hS ha₀) ((div_le_self hS.le ha₁).trans hS₂)
      rw [Real.log_pow] at hz; dsimp [L]; push_cast at hz; linarith
    have hden : L^(B+7) ≤ (4:ℝ)^P * (Real.log a)^P := by
      rw [← mul_pow]
      exact (pow_le_pow_right₀ hL (by dsimp [P]; omega)).trans (pow_le_pow_left₀ hL₀.le hl P)
    have hratio : S/Real.log a^P ≤ (4:ℝ)^P*((q:ℝ)*r*T)/L^(B+7) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hh := mul_le_mul hS₁ hden (by positivity) (by positivity)
      nlinarith only [hh]
    calc
      _ ≤ C*(2*L)^2*((4:ℝ)^P*((q:ℝ)*r*T)/L^(B+7))*(3*L)^4 := by
        rw [mul_div_assoc]
        apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [Real.log_natCast_nonneg g]) hglog 2) hC.le)
          hratio (by positivity) (by positivity)) (pow_le_pow_left₀ (by positivity [Real.log_nonneg hYu]) hylog 4)
          (by positivity) (by positivity)
      _ = E := by dsimp only [E,K]; rw [pow_add,pow_succ]; field_simp; ring
  obtain ⟨_,hwin⟩ := blocks H χ g r D S hb hE hlocal
  rw [reduce_coeff T h hg hr hgr]
  have hsc : 2*Real.pi/((q:ℝ)*r*T)=1/S := by dsimp [S]; field_simp
  rw [hsc,twisted_window hH hT₁ hh hS hg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by dsimp [D] at hD; positivity)]
  have hw : 1 ≤ wt g r := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_dtau (by norm_num : 1 ≤ 2) (Nat.ne_of_gt hg))) (one_le_pow₀ (one_le_dtau (by norm_num : 1 ≤ 2) (Nat.ne_of_gt hr)))
  apply (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).mpr hD)).trans
  apply hwin.trans
  apply (mul_le_mul_of_nonneg_right hJ hE).trans
  calc
    _ = (3*K/L^B)*((q:ℝ)*r*T) := by dsimp [E]; rw [pow_succ]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hw) (by positivity)

end ReflectedSmallGlobal
end
end Src_ReflectedSmallGlobal

section Src_ReflectedHighBand

noncomputable section
open BHB BHB.Arith PrincipalBand ReflectedExplicit ReflectedArithmetic ReflectedConvolution
open scoped BigOperators Real

namespace ReflectedHighBand

lemma dev_bound (w : Weight) {y h : ℝ} (hy : 0 < y) (hy' : y < 1/2) (hh : 0 < h)
    (hh₁ : h < 1) (hband : h ≤ 1-3*eps y) {s : ℤ} (hs : s=1 ∨ s= -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in Filter.atTop,
      DevSum w.h y T (dconv (HighPrime.reflectedBand h T) BHB.MT.kap2) s ≤ C*T := by
  have hH := adm_hside w hs
  obtain ⟨M,T₀,j,hM,hdev⟩ := DevSum_le_of_SCU_LCU w hy hy' hs
  obtain ⟨V,c,hV,hlarge⟩ := large_conductors hy hy' hh hband hH
  let n := j+c+1
  let A := 2*n
  let B := 2*A+j
  obtain ⟨U,hU,hsmall⟩ := ReflectedSmallGlobal.small_conductors hy' hh hh₁ hH A B
  have hε : 0 < eps y := by unfold eps; linarith
  obtain ⟨T₁,_,hpow⟩ := eventually_rpow_neg_mul_log_pow_le hε n
  refine ⟨M*(U+2*V),by positivity,?_⟩
  filter_upwards [ReflectedLogBand.scales hh₁,Filter.eventually_ge_atTop T₀,Filter.eventually_ge_atTop T₁,
    hlarge,hsmall] with T hsc ht hT₁ hl hs'
  obtain ⟨hL,_,_,hT₀⟩ := hsc
  let L := Real.log T
  have hL₀ : 0 < L := by dsimp only [L]; linarith
  have ht' : 1 < T := (Real.log_pos_iff hT₀.le).mp hL₀
  have hG : DB 2 1 BHB.MT.kap2 := by
    have hr : rd BHB.MT.kap2 1 1=BHB.MT.kap2 := by funext m; simp [rd]
    simpa [hr] using HighPrime.reduced_kap2_DB (g:=1) (by decide) 1
  have hdb := (HighPrime.reflectedBand_DB hh ht').dconv hG (by norm_num) (by norm_num)
  have hA : 1 ≤ (A:ℝ) := by exact_mod_cast (show 1 ≤ A by dsimp [A,n]; omega)
  have he := hdev T ht _ _ _ A (U/L^B) (V*L^c) hdb hA (by positivity) (by positivity) hs' hl
  apply he.trans
  have hxp : L^(2*(A:ℝ))=L^(2*A) := by rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  have hxn : L^(-((A:ℝ)/2))=(L^n)⁻¹ := by
    rw [Real.rpow_neg hL₀.le,show (A:ℝ)/2=n by dsimp [A]; push_cast; ring,Real.rpow_natCast]
  have he₁ : L^j*(U/L^B*L^(2*A))=U := by dsimp only [B]; rw [pow_add]; field_simp
  have he₂ : L^j*(V*L^c*(L^n)⁻¹)=V/L := by dsimp only [n]; rw [pow_succ,pow_add]; field_simp
  have he₃ : L^j*(V*L^c*(T^(-eps y)*L))=V*(T^(-eps y)*L^n) := by dsimp only [n]; rw [pow_succ,pow_add]; ring
  change M*T*L^j*(U/L^B*L^(2*(A:ℝ))+V*L^c*(L^(-((A:ℝ)/2))+T^(-eps y)*L)) ≤ _
  rw [hxp,hxn]
  calc
    _ = M*T*(L^j*(U/L^B*L^(2*A))+L^j*(V*L^c*(L^n)⁻¹)+L^j*(V*L^c*(T^(-eps y)*L))) := by ring
    _ = M*T*(U+V/L+V*(T^(-eps y)*L^n)) := by rw [he₁,he₂,he₃]
    _ ≤ M*T*(U+V+V) := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (le_refl U) (div_le_self hV.le hL)) (mul_le_of_le_one_right hV.le (hpow T hT₁))) (by positivity)
    _ = _ := by ring

theorem nonprincipal_bound (w : Weight) (F : ℝ → ℝ) {y h : ℝ} (hy : 0 < y) (hy' : y < 1/2)
    (hh : 0 < h) (hh₁ : h < 1) (hband : h ≤ 1-3*eps y) (hFb : ∀ u ∈ Set.Icc 0 y, |F u| ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in Filter.atTop, ‖nonprincipal w F T y (1/2) h‖ ≤ C*T := by
  obtain ⟨A,hA,ha⟩ := dev_bound w hy hy' hh hh₁ hband (Or.inl rfl)
  obtain ⟨B,hB,hb⟩ := dev_bound w hy hy' hh hh₁ hband (Or.inr rfl)
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [ha,hb,Filter.eventually_gt_atTop (1:ℝ)] with T h₁ h₂ hT
  exact (norm_nonprincipal_le w F hT y h hFb).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end ReflectedHighBand
end
end Src_ReflectedHighBand

section Src_ReflectedCovered

noncomputable section
open LowBand ShortProbe.RealResidual PrincipalBand ReflectedExplicit ReflectedInput

namespace ReflectedCovered

end ReflectedCovered
end
end Src_ReflectedCovered

section Src_ReflectedDerivative

noncomputable section
open BHB BHB.Red PrincipalBand ReflectedExplicit
open scoped BigOperators

namespace ReflectedDerivative

theorem perturbation (hRH : RiemannHypothesis) (w : Weight) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T M : ℝ}, 2 ≤ T → 0 ≤ M → ∀ V : ℂ → ℂ,
      (∀ ρ : Zeta23.zetaZeroConfig.carrier, ‖V ρ‖ ≤ M) →
      ‖zsum w.h T (fun s => (deriv riemannZeta s+Dtr (Xtr T) s)*V s)‖ ≤ C*M := by
  obtain ⟨P,hP,hp⟩ := S2DAux.ptr_bounds
  obtain ⟨E,hE,he⟩ := S2DAux.Etr_bounds
  obtain ⟨Z,hz⟩ := S2DAux.zero_sum_Dfn w
  refine ⟨(P+E)*|Z|,by positivity,fun {T M} hT hM V hV => ?_⟩
  let K := (P+E)*M
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hT₀ : 0 < T := by linarith
  have hpoint (ρ : Zeta23.zetaZeroConfig.carrier) :
      ‖(deriv riemannZeta ρ+Dtr (Xtr T) ρ)*V ρ‖ ≤ K*S2DAux.Dfn T (ρ:ℂ).im := by
    let t := (ρ:ℂ).im
    have h₁ := (hp T hT t).1
    have h₂ := (he T hT t).1
    rw [show (1/2+(t:ℂ)*Complex.I)=(ρ:ℂ) from (zero_eq hRH ρ).symm] at h₁ h₂
    let A := T^2/(1+|t|)^4
    let B := (1+|t|)/T^3+(1+|t|)^4*(if T^(5/4:ℝ) < |t| then 1 else 0)
    have ha : 0 ≤ A := by dsimp [A]; positivity
    have hb : 0 ≤ B := by dsimp [B]; have := S2DAux.ind_nonneg T t; positivity
    have hu : 1 ≤ 1+|t| := le_add_of_nonneg_right (abs_nonneg _)
    have hv (q : ℂ) : ‖q‖ ≤ (1+|t|)*‖q‖ := le_mul_of_one_le_left (norm_nonneg _) hu
    rw [deriv_zeta_eq,show -Dtr (Xtr T) ρ+ptr (Xtr T) ρ+Etr (Xtr T) ρ+Dtr (Xtr T) ρ=
      ptr (Xtr T) ρ+Etr (Xtr T) ρ by ring,norm_mul]
    apply (mul_le_mul ((norm_add_le ..).trans (add_le_add ((hv _).trans h₁) ((hv _).trans h₂))) (hV ρ)
      (norm_nonneg _) (add_nonneg (mul_nonneg hP ha) (mul_nonneg hE hb))).trans
    have hmain : P*A+E*B ≤ (P+E)*(A+B) := by nlinarith only [mul_nonneg hE ha,mul_nonneg hP hb]
    have hid : S2DAux.Dfn T (ρ:ℂ).im=A+B := by dsimp [S2DAux.Dfn,A,B,t]; ring
    rw [hid]
    exact (mul_le_mul_of_nonneg_right hmain hM).trans_eq (by unfold K; ring)
  have hs := (hz T hT).1
  have hscale (ρ : Zeta23.zetaZeroConfig.carrier) : (Zeta23.zeroMult ρ:ℝ)*
      (K*S2DAux.Dfn T (ρ:ℂ).im)*w.h ((ρ:ℂ).im/T)=
      K*((Zeta23.zeroMult ρ:ℝ)*S2DAux.Dfn T (ρ:ℂ).im*w.h ((ρ:ℂ).im/T)) := by ring
  have hsum := (norm_zsum_le w (F:=fun s => (deriv riemannZeta s+Dtr (Xtr T) s)*V s)
    (g:=fun s => K*S2DAux.Dfn T s.im) hpoint ((hs.mul_left K).congr (fun ρ => (hscale ρ).symm))).2
  rw [tsum_congr hscale,tsum_mul_left] at hsum
  exact hsum.trans ((mul_le_mul_of_nonneg_left ((hz T hT).2.trans (le_abs_self _)) hK).trans_eq (by unfold K; ring))

def poly (r : Finset ℕ) (c : ℕ → ℝ) (s : ℂ) := ∑ n ∈ r, (c n:ℂ)*(n:ℂ)^(-s)
def twist (z T : ℝ) (s : ℂ) :=
  poly (Krange theta T) (mollifier (taper z) (Real.log T)) s*
    (starRingEnd ℂ) (poly (band (Real.log T) (1/2) topExponent) (label topExponent (Real.log T)) s)

def highPrimes (T : ℝ) := poly (band (Real.log T) (1/2) topExponent) (label topExponent (Real.log T))

end ReflectedDerivative
end
end Src_ReflectedDerivative

section Src_ReflectedStrip

noncomputable section
open LowBand ReflectedDerivative ReflectedCovered ShortProbe.RealResidual PrincipalBand

namespace ReflectedStrip

def profile (x : ℝ) := (1-x/0.999)/0.999

end ReflectedStrip
end
end Src_ReflectedStrip

section Src_ReflectedTail

noncomputable section
open Filter Topology Complex FejerPrimeMoments PrincipalBand ReflectedStrip
open scoped BigOperators ArithmeticFunction Real

namespace ReflectedTail

def primes (r T : ℝ) := (indices (T^r)).filter Nat.Prime
def powers (T : ℝ) := (indices (T^topExponent)).filter (fun n => ¬n.Prime)
def residualSet (r T : ℝ) := powers T ∪ (primes (1/2) T \ primes r T)

lemma sub_indices {a b T : ℝ} (hab : a ≤ b) (hT : 1 ≤ T) :
    indices (T^a) ⊆ indices (T^b) :=
  Finset.Icc_subset_Icc_right (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hT hab))

lemma support (r : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    residualSet r T ⊆ indices (T^topExponent) := by
  intro n hn
  rcases Finset.mem_union.mp hn with h|h
  · exact (Finset.mem_filter.mp h).1
  · exact sub_indices (by norm_num [topExponent] : (1/2:ℝ)≤topExponent) hT
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1

def mass (r T : ℝ) := (∑ n ∈ primes r T, Λ n^2/n)/Real.log T^2

open BHB LowBand ReflectedDerivative

def term (T : ℝ) (s : ℂ) (n : ℕ) :=
  ((Λ n/Real.log T*profile (Real.log n/Real.log T):ℝ):ℂ)*(n:ℂ)^(-s)

lemma primes_eq (r T : ℝ) : primeSet r T=primes r T := by
  ext n
  simp only [primeSet,primes,indices,Krange,ymol,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_,hn⟩,hp⟩; exact ⟨⟨hp.two_le,hn⟩,hp⟩
  · rintro ⟨⟨_,hn⟩,hp⟩; exact ⟨⟨hp.pos,hn⟩,hp⟩

lemma primeAt_eq {T : ℝ} (hT : 0 < T) (r : ℝ) :
    PrimeLabelPrefix.primesAt (Real.log T) r=primes r T := by
  rw [← primes_eq,PrimeLabelPrefix.primesAt,primeSet,ReflectedPrincipal.below,← Real.rpow_def_of_pos hT]
  exact congrArg (Finset.filter Nat.Prime) (Finset.Icc_succ_left_eq_Ioc ..).symm

end ReflectedTail
end
end Src_ReflectedTail

section Src_ReflectedPrimeSquare

noncomputable section
open Filter Topology MeasureTheory FejerPrimeMoments ShortProbe.RealResidual
open scoped BigOperators Real ArithmeticFunction

namespace ReflectedPrimeSquare

abbrev h : ℝ := PrincipalBand.topExponent

def pairing : ℝ :=
  let t := lengthExponent
  (t^2/2-t^3/15-9*t^4/80)/h-(t^3/3-t^4/20-9*t^5/100)/h^2

lemma subset {T : ℝ} (hT : 1 ≤ T) : shortSet T ⊆ indices (T^h) := by
  rw [short_indices]
  exact (Finset.filter_subset ..).trans (Finset.Icc_subset_Icc_right (Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hT (by norm_num [lengthExponent,h,PrincipalBand.topExponent]))))

end ReflectedPrimeSquare
end
end Src_ReflectedPrimeSquare

section Src_Kernel_PsiKernel

noncomputable section
open PrincipalBand

namespace Kernel

def psi (s : ℝ) : ℝ := 1 - 4/5*s^2

def Kpsi (y : ℝ) : ℝ := ∫ s in (y-1/2)..(1/2), psi s * psi (s-y)

def wpsi (x : ℝ) : ℝ :=
  40000/39837 - 40000000000/54443355561*x - 2000000000000000/2333263334033331*x^2 + 1000000000000000000000/1633268000979993466683*x^3
    - 400000000000000000000000000000/16332353357833006669116656866683*x^5

def wpsi' (x : ℝ) : ℝ :=
  -40000000000/54443355561 - 4000000000000000/2333263334033331*x + 1000000000000000000000/544422666993331155561*x^2
    - 2000000000000000000000000000000/16332353357833006669116656866683*x^4

theorem hasDerivAt_wpsi (x : ℝ) : HasDerivAt wpsi (wpsi' x) x := by
  have h := (((((hasDerivAt_const x (40000/39837:ℝ)).sub ((hasDerivAt_id x).const_mul (40000000000/54443355561:ℝ))).sub
    ((hasDerivAt_pow 2 x).const_mul (2000000000000000/2333263334033331:ℝ))).add
    ((hasDerivAt_pow 3 x).const_mul (1000000000000000000000/1633268000979993466683:ℝ))).sub
    ((hasDerivAt_pow 5 x).const_mul (400000000000000000000000000000/16332353357833006669116656866683:ℝ)))
  refine h.congr_deriv ?_
  unfold wpsi'
  simp only [Nat.cast_ofNat]
  ring

theorem abs_wpsi_le {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |wpsi x| ≤ 2 := by
  obtain ⟨h0, h1⟩ := hx
  have h2 : x^2 ≤ 1 := by nlinarith
  have h3 : x^3 ≤ 1 := by nlinarith [pow_nonneg h0 2]
  have h5 : x^5 ≤ 1 := by nlinarith [pow_nonneg h0 4, pow_le_one₀ h0 h1 (n := 4)]
  rw [abs_le]; unfold wpsi
  constructor <;> nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 5]

theorem abs_wpsi'_le {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |wpsi' x| ≤ 2 := by
  obtain ⟨h0, h1⟩ := hx
  have h2 : x^2 ≤ 1 := by nlinarith
  have h4 : x^4 ≤ 1 := pow_le_one₀ h0 h1
  rw [abs_le]; unfold wpsi'
  constructor <;> nlinarith [pow_nonneg h0 2, pow_nonneg h0 4, sq_nonneg (x - 1/2)]

theorem abs_mul_wpsi_le {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |x * wpsi x| ≤ 1 := by
  obtain ⟨h0, h1⟩ := hx
  have hw := abs_le.mp (abs_wpsi_le ⟨h0, h1⟩)
  have hup : wpsi x ≤ 40000/39837 - 40000000000/54443355561*x := by
    have h3 : x^3 ≤ x^2 := by nlinarith [pow_nonneg h0 2]
    unfold wpsi; nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 5]
  have hlo : -1 ≤ wpsi x := by
    have h2 : x^2 ≤ 1 := by nlinarith
    have h5 : x^5 ≤ 1 := pow_le_one₀ h0 h1
    unfold wpsi; nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 5]
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hlo h0]
  · nlinarith [sq_nonneg (x - 1/2)]

def probePsi (T : ℝ) (ρ : ℂ) : ℂ :=
  ∑ n ∈ BHB.Krange topExponent T,
    (((ArithmeticFunction.vonMangoldt n / Real.log T) * wpsi (Real.log n/Real.log T) : ℝ) : ℂ) * (n : ℂ)^(-ρ)

end Kernel
end
end Src_Kernel_PsiKernel

section Src_Kernel_PsiPrimeSquare

noncomputable section
open Filter Topology MeasureTheory FejerPrimeMoments ShortProbe.RealResidual PrincipalBand
open scoped BigOperators Real ArithmeticFunction

namespace Kernel

lemma subset {T : ℝ} (hT : 1 ≤ T) : shortSet T ⊆ indices (T^topExponent) := by
  rw [short_indices]
  exact (Finset.filter_subset ..).trans (Finset.Icc_subset_Icc_right (Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hT (by norm_num [lengthExponent,topExponent]))))

end Kernel
end
end Src_Kernel_PsiPrimeSquare

section Src_PairMoments_Short

noncomputable section
open Complex Real Filter Topology FejerPrimeMoments ShortProbe.RealResidual PrincipalBand
open scoped BigOperators ArithmeticFunction

namespace PairMoments

abbrev pairExp : ℝ := lengthExponent+lengthExponent

theorem pairExp_pos : 0 < pairExp := by norm_num [pairExp,lengthExponent]
theorem pairExp_lt : pairExp < 1 := by norm_num [pairExp,lengthExponent]

theorem short_mem {T : ℝ} (hT : 0 < T) {p : ℕ} (hp : p ∈ shortSet T) :
    p.Prime ∧ (p:ℝ) ≤ T^lengthExponent := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
  exact ⟨h₂,(Nat.le_floor_iff (Real.rpow_nonneg hT.le _)).mp (Finset.mem_Icc.mp h₁).2⟩

theorem pair_sub {T : ℝ} (hT : 0 < T) : pairSet (shortSet T) ⊆ BHB.Krange pairExp T := by
  intro n hn
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
  obtain ⟨hpp,hpl⟩ := short_mem hT hp
  obtain ⟨hqp,hql⟩ := short_mem hT hq
  apply Finset.mem_Icc.mpr
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hpp.ne_zero hqp.ne_zero),?_⟩
  apply (Nat.le_floor_iff (Real.rpow_nonneg hT.le _)).mpr
  rw [Nat.cast_mul,show T^pairExp=T^lengthExponent*T^lengthExponent from Real.rpow_add hT ..]
  exact mul_le_mul hpl hql (Nat.cast_nonneg _) (Real.rpow_nonneg hT.le _)

theorem log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2*Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

theorem lamCoeff_nonneg (n : ℕ) : 0 ≤ TMA.lamCoeff n :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)

theorem lamCoeff_le_log (n : ℕ) : TMA.lamCoeff n ≤ Real.log n/Real.sqrt n :=
  div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (Real.sqrt_nonneg _)

theorem lamCoeff_le_two (n : ℕ) : TMA.lamCoeff n ≤ 2 := by
  apply (lamCoeff_le_log n).trans
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [div_le_iff₀ hs]
  exact log_le_two_sqrt (Nat.cast_nonneg n)

theorem short_coeff_bound {T : ℝ} (hT : 1 < T) {p : ℕ} (hp : p ∈ shortSet T) :
    0 ≤ shortCoeff T p ∧ shortCoeff T p ≤ TMA.lamCoeff p/Real.log T := by
  have hT₀ : 0 < T := by linarith
  have hL := Real.log_pos hT
  obtain ⟨hpp,hpl⟩ := short_mem hT₀ hp
  have hp₁ : 1 ≤ (p:ℝ) := by exact_mod_cast hpp.one_le
  let x := Real.log p/Real.log T
  have hx₀ : 0 ≤ x := div_nonneg (Real.log_nonneg hp₁) hL.le
  have hxl : x ≤ lengthExponent := by
    have hh := Real.log_le_log (by linarith) hpl
    rw [Real.log_rpow hT₀] at hh
    exact (div_le_iff₀ hL).mpr hh
  have hf := profile_bounds ⟨hx₀,hxl⟩
  have he : shortCoeff T p = TMA.lamCoeff p*profile x/Real.log T := by
    simp only [shortCoeff,shortWeight,profile,TMA.lamCoeff,ArithmeticFunction.vonMangoldt_apply_prime hpp,x]
    ring
  rw [he]
  have hl := lamCoeff_nonneg p
  exact ⟨div_nonneg (mul_nonneg hl hf.1) hL.le,
    div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hf.2 hl).trans_eq (mul_one _)) hL.le⟩

theorem short_coeff_le {T : ℝ} (hT : 1 < T) {p : ℕ} (hp : p ∈ shortSet T) :
    |shortCoeff T p| ≤ 2/Real.log T := by
  obtain ⟨h₀,h₁⟩ := short_coeff_bound hT hp
  rw [abs_of_nonneg h₀]
  exact h₁.trans (div_le_div_of_nonneg_right (lamCoeff_le_two p) (Real.log_pos hT).le)

theorem energy_limit :
    Tendsto (fun T => ∑ p ∈ shortSet T, shortCoeff T p^2) atTop (𝓝 energyU) :=
  short_coeff_limits.2

theorem log_sq_le (n : ℕ) : Real.log n^2/(n:ℝ)^2 ≤ 16*((n:ℝ)^(3/2:ℝ))⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := Real.log_le_rpow_div hx.le (show (0:ℝ) < 1/4 by norm_num)
  have h0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hq : ((n:ℝ)^(1/4:ℝ))^2 = (n:ℝ)^(1/2:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx.le]; norm_num
  have h2 : Real.log n^2 ≤ 16*(n:ℝ)^(1/2:ℝ) := by
    have h1' : Real.log n ≤ 4*(n:ℝ)^(1/4:ℝ) := by linarith [show (n:ℝ)^(1/4:ℝ)/(1/4) = 4*(n:ℝ)^(1/4:ℝ) by ring]
    nlinarith [mul_self_le_mul_self h0 h1']
  have h3 : (n:ℝ)^(1/2:ℝ)*(n:ℝ)^(3/2:ℝ) = (n:ℝ)^2 := by
    rw [← Real.rpow_add hx,show (1/2:ℝ)+3/2 = (2:ℕ) by norm_num,Real.rpow_natCast]
  have h4 : 0 < (n:ℝ)^(3/2:ℝ) := Real.rpow_pos_of_pos hx _
  rw [div_le_iff₀ (by positivity),← h3]
  have h5 : 16*((n:ℝ)^(3/2:ℝ))⁻¹*((n:ℝ)^(1/2:ℝ)*(n:ℝ)^(3/2:ℝ)) = 16*(n:ℝ)^(1/2:ℝ) := by
    field_simp
  rw [h5]
  exact h2

theorem dsc_nonneg {T : ℝ} (hT : 1 < T) : 0 ≤ TMA.Dsc T :=
  div_nonneg (mul_nonneg (by linarith) (Real.log_pos hT).le) (by positivity)

theorem err_form {T : ℝ} (hT : 1 < T) (X Y : ℝ) :
    T*X + Y/Real.log T*TMA.Dsc T = (2*π*X + Y)/Real.log T*TMA.Dsc T := by
  have hL := (Real.log_pos hT).ne'
  unfold TMA.Dsc
  field_simp

theorem diag_weight {T : ℝ} (hT : 0 < T) (w : TMA.HeightWeight) :
    T*(w.kap1/(2*π))*Real.log (T/(2*π)) = w.kap1*TMA.Dsc T - w.kap1*Real.log (2*π)/(2*π)*T := by
  rw [Real.log_div hT.ne' (by positivity)]
  unfold TMA.Dsc
  ring

theorem assemble (w : TMA.HeightWeight) {F : ℝ → Zeta23.zetaZeroConfig.carrier → ℝ} {g : ℝ → ℝ}
    {c M : ℝ} (hg : Tendsto g atTop (𝓝 c))
    (h : ∀ᶠ T : ℝ in atTop, ∃ v : ℝ, HasSum (F T) v ∧
      |v - w.kap1*g T*TMA.Dsc T| ≤ M/Real.log T*TMA.Dsc T) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ v : ℝ, HasSum (F T) v ∧
      |v - w.kap1*c*TMA.Dsc T| ≤ ε*TMA.Dsc T := by
  intro ε hε
  have hk := TMA.T12.kap1_nonneg w
  have h₁ : Tendsto (fun T => M/Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h₂ := (Metric.tendsto_nhds.mp hg) (ε/(2*(w.kap1+1))) (by positivity)
  filter_upwards [h,h₁.eventually_le_const (show (0:ℝ) < ε/2 by positivity),h₂,
    eventually_gt_atTop (1:ℝ)] with T ⟨v,hv,hv'⟩ he hgT hT
  refine ⟨v,hv,?_⟩
  have hD := dsc_nonneg hT
  rw [Real.dist_eq] at hgT
  have hkg : w.kap1*|g T - c| ≤ ε/2 := by
    have h₃ : w.kap1*|g T - c| ≤ w.kap1*(ε/(2*(w.kap1+1))) := mul_le_mul_of_nonneg_left hgT.le hk
    have h₄ : w.kap1*(ε/(2*(w.kap1+1))) ≤ ε/2 := by
      rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hsplit : v - w.kap1*c*TMA.Dsc T = (v - w.kap1*g T*TMA.Dsc T) + w.kap1*(g T - c)*TMA.Dsc T := by ring
  rw [hsplit]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hk,abs_of_nonneg hD]
  have := mul_le_mul_of_nonneg_right he hD
  have := mul_le_mul_of_nonneg_right hkg hD
  nlinarith

end PairMoments
end
end Src_PairMoments_Short

section Src_PairMoments_Fourth

noncomputable section
open Complex Real Filter Topology FejerPrimeMoments ShortProbe.RealResidual PrincipalBand
open scoped BigOperators ArithmeticFunction

namespace PairMoments

theorem divisor_semi (K : ℕ) {p q r t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ht : t.Prime) :
    divisorMass K (p*q) (r*t) = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  have hk₂ := (Finset.mem_Icc.mp hk).1
  rw [if_neg (semi_ne_mul hp hq hr ht hk₂),if_neg (semi_ne_mul hr ht hp hq hk₂),add_zero,mul_zero]

theorem semi_row {S : Finset ℕ} (c : ℕ → ℝ) {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpS : p ∈ S) (hqS : q ∈ S) :
    ∑ t ∈ S, c t*(if p*q = r*t then (1:ℝ) else 0) = if r = p then c q else if r = q then c p else 0 := by
  by_cases hrp : r = p
  · subst hrp
    rw [if_pos rfl]
    have he (t : ℕ) : (r*q = r*t) ↔ t = q := ⟨fun h => (Nat.eq_of_mul_eq_mul_left hr.pos h).symm,fun h => h ▸ rfl⟩
    simp only [he,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq',if_pos hqS]
  · rw [if_neg hrp]
    by_cases hrq : r = q
    · subst hrq
      rw [if_pos rfl]
      have he (t : ℕ) : (p*r = r*t) ↔ t = p :=
        ⟨fun h => (Nat.eq_of_mul_eq_mul_left hr.pos (by rw [← h,mul_comm])).symm,fun h => h ▸ mul_comm _ _⟩
      simp only [he,mul_ite,mul_one,mul_zero]
      rw [Finset.sum_ite_eq',if_pos hpS]
    · rw [if_neg hrq]
      apply Finset.sum_eq_zero
      intro t _
      rw [if_neg,mul_zero]
      intro h
      rcases (semi_eq_iff hp hq hr).mp h with ⟨h₁,_⟩ | ⟨h₁,_⟩
      · exact hrp h₁
      · exact hrq h₁

theorem ite_row (S : Finset ℕ) (c : ℕ → ℝ) {p q : ℕ} (hpS : p ∈ S) (hqS : q ∈ S) (x y : ℝ) :
    ∑ m ∈ S, c m*(if m = p then x else if m = q then y else 0) =
      c p*x + c q*y - (if p = q then c q*y else 0) := by
  by_cases hpq : p = q
  · subst hpq
    have hs (m : ℕ) : c m*(if m = p then x else if m = p then y else 0) = if m = p then c m*x else 0 := by
      split_ifs <;> simp
    simp only [hs,if_true]
    rw [Finset.sum_ite_eq',if_pos hpS]
    ring
  · have hs (m : ℕ) : c m*(if m = p then x else if m = q then y else 0) =
        (if m = p then c m*x else 0) + (if m = q then c m*y else 0) := by
      by_cases h₁ : m = p
      · subst h₁; simp [hpq]
      · simp [h₁]
    simp only [hs,Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq',Finset.sum_ite_eq',if_pos hpS,if_pos hqS,if_neg hpq]
    ring

theorem double_aux (S : Finset ℕ) (f₁ g₁ f₂ g₂ h : ℕ → ℝ) :
    ∑ p ∈ S, ∑ q ∈ S, (f₁ p*g₁ q + f₂ p*g₂ q - if p = q then h p else 0) =
      (∑ p ∈ S, f₁ p)*(∑ q ∈ S, g₁ q) + (∑ p ∈ S, f₂ p)*(∑ q ∈ S, g₂ q) - ∑ p ∈ S, h p := by
  rw [Finset.sum_mul_sum,Finset.sum_mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hp]

theorem quad_diag {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (a : ℕ → ℝ) {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S) :
    ∑ r ∈ S, ∑ t ∈ S, a r*a t*(if p*q = r*t then (1:ℝ) else 0) =
      2*(a p*a q) - (if p = q then a q*a p else 0) := by
  have h₁ : ∀ r ∈ S, ∑ t ∈ S, a r*a t*(if p*q = r*t then (1:ℝ) else 0) =
      a r*(if r = p then a q else if r = q then a p else 0) := by
    intro r hr
    rw [← semi_row a (hS p hp) (hS q hq) (hS r hr) hp hq,Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [Finset.sum_congr rfl h₁,ite_row S a hp hq]
  ring

theorem pair_energy {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (a : ℕ → ℝ) :
    ∑ n ∈ pairSet S, pairCoeff S a n^2 = 2*(∑ p ∈ S, a p^2)^2 - ∑ p ∈ S, a p^4 := by
  have h₀ : ∑ n ∈ pairSet S, pairCoeff S a n^2 = ∑ n ∈ pairSet S, ∑ m ∈ pairSet S,
      pairCoeff S a n*pairCoeff S a m*(if n = m then (1:ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq,if_pos hn,sq]
  rw [h₀,pair_quad]
  have h₁ : ∀ p ∈ S, ∑ q ∈ S, a p*a q*∑ r ∈ S, ∑ t ∈ S, a r*a t*(if p*q = r*t then (1:ℝ) else 0) =
      ∑ q ∈ S, (a p^2*a q^2 + a p^2*a q^2 - if p = q then a p^4 else 0) := by
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    rw [quad_diag hS a hp hq]
    split_ifs with h
    · subst h; ring
    · ring
  rw [Finset.sum_congr rfl h₁,double_aux]
  ring

theorem pair_kzero (w : TMA.HeightWeight) (T : ℝ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (a : ℕ → ℝ) :
    ∑ n ∈ pairSet S, ∑ m ∈ pairSet S, pairCoeff S a n*pairCoeff S a m*kzero w T n m =
      T*(w.kap1/(2*π))*Real.log (T/(2*π))*∑ n ∈ pairSet S, pairCoeff S a n^2 := by
  have h₀ : ∑ n ∈ pairSet S, pairCoeff S a n^2 = ∑ n ∈ pairSet S, ∑ m ∈ pairSet S,
      pairCoeff S a n*pairCoeff S a m*(if n = m then (1:ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq,if_pos hn,sq]
  rw [h₀,pair_quad,pair_quad,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hin : ∑ r ∈ S, ∑ t ∈ S, a r*a t*kzero w T (p*q) (r*t) =
      T*(w.kap1/(2*π))*Real.log (T/(2*π))*∑ r ∈ S, ∑ t ∈ S, a r*a t*(if p*q = r*t then (1:ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [kzero,divisor_semi _ (hS p hp) (hS q hq) (hS r hr) (hS t ht)]
    split_ifs <;> ring
  rw [hin]
  ring

theorem fourth (hRH : RiemannHypothesis) (w : TMA.HeightWeight) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ v : ℝ,
      HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z*‖shortPrimes T z‖^4) v ∧
      |v - w.kap1*(2*energyU^2)*TMA.Dsc T| ≤ ε*TMA.Dsc T := by
  obtain ⟨D,hD,h⟩ := hermitian_two hRH w pairExp_pos pairExp_lt
  have hk := TMA.T12.kap1_nonneg w
  let ME := energyU+1
  apply assemble w (g := fun T => 2*(∑ p ∈ shortSet T, shortCoeff T p^2)^2)
    (M := 2*π*((2*D+w.kap1*Real.log (2*π)/(2*π))*(2*ME^2)) + w.kap1*(4*ME))
    ((energy_limit.pow 2).const_mul 2)
  filter_upwards [h,energy_limit.eventually_le_const (show energyU < ME by dsimp [ME]; linarith),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (1:ℝ)] with T h hEb hlog hT
  have hT₀ : 0 < T := by linarith
  have hL := Real.log_pos hT
  let S := shortSet T
  let a := shortCoeff T
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (short_mem hT₀ hp).1
  obtain ⟨v,hv,hv'⟩ := h (pairSet S) (pairSet S) (pair_sub hT₀) (pair_sub hT₀) (pairCoeff S a) (pairCoeff S a)
  refine ⟨v,hv.congr_fun (fun z => ?_),?_⟩
  · have hz := short_on_line hT (Zeta23.RH_implies_on_line hRH z.2)
    rw [pair_polynomial S (fun p hp => (hSp p hp).pos) a T z,← hz,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_re,norm_pow,Complex.norm_conj]
    ring
  · let E := ∑ p ∈ S, a p^2
    let F := ∑ p ∈ S, a p^4
    let B := ∑ n ∈ pairSet S, pairCoeff S a n^2
    have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hF0 : 0 ≤ F := Finset.sum_nonneg fun _ _ => by positivity
    have hB : B = 2*E^2 - F := pair_energy hSp a
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hF : F*Real.log T ≤ 4*E := by
      have hpt (p : ℕ) (hp : p ∈ S) : a p^4 ≤ 4/Real.log T^2*a p^2 := by
        have h₁ := short_coeff_le hT hp
        have h₂ : a p^2 ≤ (2/Real.log T)^2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
        have h₃ : a p^4 = a p^2*a p^2 := by ring
        rw [h₃,div_pow] at *
        nlinarith [sq_nonneg (a p)]
      have hs := Finset.sum_le_sum hpt
      rw [← Finset.mul_sum] at hs
      change F ≤ 4/Real.log T^2*E at hs
      have h₄ : 4/Real.log T^2*E*Real.log T = 4*E/Real.log T := by field_simp
      have h₅ : 4*E/Real.log T ≤ 4*E := div_le_self (by positivity) hlog
      have h₆ := mul_le_mul_of_nonneg_right hs hL.le
      linarith
    rw [pair_kzero w T hSp a] at hv'
    change |v - T*(w.kap1/(2*π))*Real.log (T/(2*π))*B| ≤ D*T*(B+B) at hv'
    rw [diag_weight hT₀] at hv'
    have hDs := dsc_nonneg hT
    have hmain : |v - w.kap1*(2*E^2)*TMA.Dsc T| ≤
        T*(2*D*B + w.kap1*Real.log (2*π)/(2*π)*B) + w.kap1*(F*Real.log T)/Real.log T*TMA.Dsc T := by
      have he : v - w.kap1*(2*E^2)*TMA.Dsc T =
          (v - (w.kap1*TMA.Dsc T - w.kap1*Real.log (2*π)/(2*π)*T)*B) -
          w.kap1*Real.log (2*π)/(2*π)*T*B - w.kap1*TMA.Dsc T*F := by rw [hB]; ring
      have hlp : 0 ≤ Real.log (2*π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
      have hc : 0 ≤ w.kap1*Real.log (2*π)/(2*π)*T*B := by positivity
      rw [he,show w.kap1*(F*Real.log T)/Real.log T = w.kap1*F by field_simp]
      have hF' : 0 ≤ w.kap1*TMA.Dsc T*F := by positivity
      obtain ⟨h₁,h₂⟩ := abs_le.mp hv'
      rw [abs_le]
      constructor <;> nlinarith
    apply hmain.trans
    rw [err_form hT]
    apply mul_le_mul_of_nonneg_right _ hDs
    apply div_le_div_of_nonneg_right _ hL.le
    have hBM : B ≤ 2*ME^2 := by
      rw [hB]; nlinarith
    have hlp : 0 ≤ Real.log (2*π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hX : 2*D*B + w.kap1*Real.log (2*π)/(2*π)*B ≤ (2*D+w.kap1*Real.log (2*π)/(2*π))*(2*ME^2) := by
      have : 0 ≤ 2*D+w.kap1*Real.log (2*π)/(2*π) := by positivity
      nlinarith
    have hY : w.kap1*(F*Real.log T) ≤ w.kap1*(4*ME) :=
      mul_le_mul_of_nonneg_left (hF.trans (by linarith)) hk
    nlinarith [Real.pi_pos]

end PairMoments
end
end Src_PairMoments_Fourth

section Src_PairMoments_Third

noncomputable section
open Complex Real Filter Topology FejerPrimeMoments ShortProbe.RealResidual PrincipalBand
open scoped BigOperators ArithmeticFunction

namespace PairMoments

end PairMoments
end
end Src_PairMoments_Third

section Src_PairMoments_Results

noncomputable section
open Filter ComplexConjugate

namespace PairMoments

theorem fourth_moment (hRH : RiemannHypothesis) (w : TMA.HeightWeight) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ v : ℝ,
      HasSum (fun z : Zeta23.zetaZeroConfig.carrier =>
        TMA.cw w.h T z*‖ShortProbe.RealResidual.shortPrimes T z‖^4) v ∧
      |v - w.kap1*(2*ShortProbe.RealResidual.energyU^2)*TMA.Dsc T| ≤ ε*TMA.Dsc T :=
  fourth hRH w

end PairMoments
end
end Src_PairMoments_Results

section Src_Distinct855_Hermitian

noncomputable section
open Complex Real Filter Topology FejerPrimeMoments ShortProbe.RealResidual PrincipalBand PairMoments
open scoped BigOperators ArithmeticFunction

namespace Distinct855

theorem one_sub_Krange {s T : ℝ} (hs : 0 ≤ s) (hT : 1 ≤ T) : ({1} : Finset ℕ) ⊆ BHB.Krange s T := by
  intro n hn
  rw [Finset.mem_singleton] at hn
  subst hn
  refine Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩
  apply (Nat.le_floor_iff (by unfold BHB.ymol; positivity)).mpr
  unfold BHB.ymol
  push_cast
  exact Real.one_le_rpow hT hs

theorem poly_one (T : ℝ) (z : ℂ) : polynomial {1} (fun _ => 1) T 1 z = 1 := by
  simp [polynomial, TMA.lamOf, TMA.Kernel.phase_zero]

theorem divisorMass_one_one (K : ℕ) : divisorMass K 1 1 = 0 := by
  unfold divisorMass
  apply Finset.sum_eq_zero
  intro k hk
  have h : ¬ (1 = 1*k) := by have := (Finset.mem_Icc.mp hk).1; omega
  rw [if_neg h]
  ring

theorem mass (hRH : RiemannHypothesis) (w : TMA.HeightWeight) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ v : ℝ,
      HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z) v ∧
      |v - w.kap1*1*TMA.Dsc T| ≤ ε*TMA.Dsc T := by
  obtain ⟨D,hD,h⟩ := hermitian_two hRH w pairExp_pos pairExp_lt
  apply assemble w (tendsto_const_nhds (x := (1:ℝ)))
    (M := 2*π*(2*D + w.kap1*Real.log (2*π)/(2*π)))
  filter_upwards [h, eventually_gt_atTop (1:ℝ)] with T h hT
  have hT₀ : 0 < T := by linarith
  have hS := one_sub_Krange pairExp_pos.le hT.le
  obtain ⟨v,hv,hv'⟩ := h {1} {1} hS hS (fun _ => 1) (fun _ => 1)
  refine ⟨v, hv.congr_fun (fun z => ?_), ?_⟩
  · simp [poly_one]
  · simp only [Finset.sum_singleton, kzero, if_true, divisorMass_one_one, mul_zero, sub_zero, one_mul,
      one_pow] at hv'
    rw [diag_weight hT₀ w] at hv'
    have hk := TMA.T12.kap1_nonneg w
    have hl : 0 ≤ Real.log (2*π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hb : |v - w.kap1*(fun _ : ℝ => (1:ℝ)) T*TMA.Dsc T| ≤
        T*(2*D + w.kap1*Real.log (2*π)/(2*π)) + 0/Real.log T*TMA.Dsc T := by
      have e : v - w.kap1*(fun _ : ℝ => (1:ℝ)) T*TMA.Dsc T =
          (v - (w.kap1*TMA.Dsc T - w.kap1*Real.log (2*π)/(2*π)*T)) - w.kap1*Real.log (2*π)/(2*π)*T := by
        simp only; ring
      rw [e]
      have h2 : 0 ≤ w.kap1*Real.log (2*π)/(2*π)*T := by positivity
      calc _ ≤ |v - (w.kap1*TMA.Dsc T - w.kap1*Real.log (2*π)/(2*π)*T)| +
            |w.kap1*Real.log (2*π)/(2*π)*T| := abs_sub _ _
        _ ≤ D*T*(1+1) + w.kap1*Real.log (2*π)/(2*π)*T := by
            rw [abs_of_nonneg h2]; linarith
        _ = _ := by ring
    rw [err_form hT] at hb
    simpa using hb

end Distinct855
end
end Src_Distinct855_Hermitian

section Src_RetaperProof

open Lean Elab Command
namespace MollifierTransport

def replaceConstants (rename : Name → Name) (env : Environment) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => if env.contains (rename n) then some (.const (rename n) ls) else none
    | _ => none

partial def transport (rename : Name → Name) (selected : NameSet) (n : Name) : CoreM Unit := do
  let name := rename n
  unless selected.contains n do return
  if (← getEnv).contains name then return
  let src ← getConstInfo n
  for k in src.getUsedConstantsAsSet do
    if k != n then transport rename selected k
  let env ← getEnv
  let subst := replaceConstants rename env
  let decl ← match src with
    | .thmInfo t => pure <| Declaration.thmDecl { t with name, type := subst t.type, value := subst t.value, all := [name] }
    | .defnInfo d =>
      if d.safety != .safe then throwError "expected a safe definition at {n}"
      pure <| Declaration.defnDecl { d with name, type := subst d.type, value := subst d.value, all := [name] }
    | _ => throwError "expected a definition or theorem at {n}"
  addDecl decl

def transportNames (rename : Name → Name) (ns : Array Name) : CommandElabM Unit := do
  let selected := ns.foldl (init:={}) (fun s n => s.insert n)
  liftCoreM <| ns.forM (transport rename selected)

elab "#retaper " ns:ident+ : command =>
  transportNames (fun n => `Taper78 ++ n) (ns.map Syntax.getId)

elab "#retaper_to " prefixName:ident ns:ident+ : command =>
  transportNames (fun n => prefixName.getId ++ n) (ns.map Syntax.getId)

def linearName (n : Name) : Name := Id.run do
  if (`Taper78).isPrefixOf n then return n.replacePrefix `Taper78 `LinearTaper
  if (`BHB.M2.Reflected78).isPrefixOf n then
    return n.replacePrefix `BHB.M2.Reflected78 `BHB.M2.LinearShape
  if n == `LowBand.taper78 then return `LinearTaper.taper
  return n

elab "#linear_from_quadratic " ns:ident+ : command =>
  transportNames linearName (ns.map Syntax.getId)

end MollifierTransport

end Src_RetaperProof

section Src_Taper78Reduction

noncomputable section
set_option Elab.async false

def Taper78.BHB.Ppoly := LowBand.taper78

theorem Taper78.BHB.Red.BD.Ppoly_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ Taper78.BHB.Ppoly x ∧ Taper78.BHB.Ppoly x ≤ 1 := by
  unfold Taper78.BHB.Ppoly LowBand.taper78
  constructor
  · nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1),h0]
  · nlinarith only [sq_nonneg (1-x),h1]

theorem Taper78.BHB.Arith.Asm.Ppoly_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ Taper78.BHB.Ppoly x ∧ Taper78.BHB.Ppoly x ≤ 1 :=
  Taper78.BHB.Red.BD.Ppoly_mem_Icc h0 h1

#retaper
  BHB.Arith.DB_bT
  BHB.Arith.DB_bTlog
  BHB.Arith.SuppLe_bT
  BHB.Arith.SuppLe_bTlog
  BHB.Arith.norm_Lin1_sub_Main1_le
  BHB.Arith.norm_PrimeLin_sub_MainP_le
  BHB.Arith.Asm.DB_bT_aux
  BHB.Arith.Asm.DB_bTlog_aux
  BHB.Arith.Asm.Ppoly_mem_Icc
  BHB.Arith.Asm.abs_bT_le_one
  BHB.Arith.Asm.abs_bcoef_div_le
  BHB.Arith.Asm.abs_bcoef_le_one
  BHB.Arith.Asm.bT_zero
  BHB.Arith.Asm.norm_inner_Lin1_le
  BHB.Arith.Asm.norm_inner_PrimeLin_le
  BHB.Arith.Asm.sum_Krange_shift
  BHB.Arith.Asm.sum_Krange_shift_log
  BHB.Arith.Asm.sum_Krange_shift_one
  BHB.Arith.bT
  BHB.Arith.bTlog
  BHB.Lin1_sub_Main1
  BHB.PrimeLin_sub_MainP
  BHB.Bmol
  BHB.Lin1
  BHB.M2inf
  BHB.Main1
  BHB.MainP
  BHB.Ppoly
  BHB.PrimeLin
  BHB.S1
  BHB.S2
  BHB.bcoef
  BHB.Red.Err1
  BHB.Red.G1
  BHB.Red.J01
  BHB.Red.J02
  BHB.Red.Jne1
  BHB.Red.Jne2
  BHB.Red.Lsum1
  BHB.Red.Lsum2
  BHB.Red.M2tr
  BHB.Red.P1
  BHB.Red.P2
  BHB.Red.S1D
  BHB.Red.S1main
  BHB.Red.S2D
  BHB.Red.S2main
  BHB.Red.Trunc1
  BHB.Red.Ztr
  BHB.Red.cco
  BHB.Red.BD.Ppoly_mem_Icc
  BHB.Red.abs_bcoef_le_one
  BHB.Red.norm_Bmol_le
  BHB.Red.sum_abs_bcoef_div_le
  BHB.Red.sum_abs_bcoef_div_sqrt_le
  BHB.Red.sum_abs_bcoef_le
  BHB.Red.Lin1_eq_Lsum1
  BHB.Red.norm_J01_le
  BHB.Red.norm_Jne1_sub_Lsum1_le
  BHB.Red.PrimeLin_eq
  BHB.Red.PrimeLin_re
  BHB.Red.norm_J02_le
  BHB.Red.norm_Jne2_sub_Lsum2_le
  BHB.Red.Lin2Aux.norm_ksum_le
  BHB.Red.S1_sub_Lin1_eq
  BHB.S1_reduction
  BHB.S2_reduction
  BHB.Red.S1main_eq
  BHB.Red.S2main_eq
  BHB.Red.S1Aux.Ztr_eq_sum
  BHB.Red.S1D_eq
  BHB.Red.S1D_eq_sum_Kx
  BHB.Red.S1_split
  BHB.Red.norm_Err1_le
  BHB.Red.norm_G1_le
  BHB.Red.norm_P1_le
  BHB.Red.norm_Trunc1_le
  BHB.Red.summable_S1_pieces
  BHB.Red.M2inf_sub_M2tr_le
  BHB.Red.S2D_eq
  BHB.Red.S2D_eq_qsum
  BHB.Red.S2_sub_S2D_le
  BHB.Red.continuous_Ztr_line
  BHB.Red.integrable_M2tr
  BHB.Red.norm_P2_le
  BHB.Red.qsum
  BHB.Red.qsum_Gam
  BHB.Red.qsum_Pside
  BHB.Red.qsum_add
  BHB.Red.qsum_congr_pos
  BHB.Red.qsum_pole
  BHB.Red.qsum_sub
  BHB.Red.S2DAux.Gam_sum
  BHB.Red.S2DAux.M2tr_integrand_eq
  BHB.Red.S2DAux.Pside_sum
  BHB.Red.S2DAux.S2D_eq_sum
  BHB.Red.S2DAux.S2main_eq_sum_S2term
  BHB.Red.S2DAux.S2term
  BHB.Red.S2DAux.Ztr_eq_sum
  BHB.Red.S2DAux.Ztr_one
  BHB.Red.S2DAux.Ztr_zero
  BHB.Red.S2DAux.conj_S2term
  BHB.Red.S2DAux.normSq_Ztr_eq
  BHB.Red.S2DAux.pole_sum
  BHB.Red.S2DAux.S2_sub_S2D_le'
  BHB.Red.S2DAux.continuous_Bmol_line
  BHB.Red.S2DAux.continuous_Ztr_line'
  BHB.Red.S2DAux.norm_Bmol_le_sum
  BHB.Red.S2DAux.norm_Ztr_le_const
  BHB.Red.S2DAux.summable_S2D'
  BHB.Red.S2DAux.M2inf_sub_M2tr_le'
  BHB.Red.S2DAux.integrable_M2inf'
  BHB.Red.S2DAux.integrable_M2tr'
  BHB.Red.S2DAux.norm_Bmol_one_le
  BHB.Red.S2DAux.norm_Bmol_zero_le
  BHB.Red.S2DAux.norm_P2_le'
end
end Src_Taper78Reduction

section Src_Taper78FirstBasic

noncomputable section
set_option Elab.async false

namespace Taper78.BHB
def c1 (θ : ℝ) : ℝ := 1/2+63*θ/100
namespace MT
def dPpoly (x : ℝ) : ℝ := 1.78-1.56*x
def PPpoly (x : ℝ) : ℝ := 0.89*x^2-0.26*x^3

theorem Ppoly_zero : Ppoly 0 = 0 := by norm_num [Ppoly,LowBand.taper78]
theorem Ppoly_one : Ppoly 1 = 1 := by norm_num [Ppoly,LowBand.taper78]
theorem PPpoly_zero : PPpoly 0 = 0 := by norm_num [PPpoly]
theorem PPpoly_one : PPpoly 1 = 63/100 := by norm_num [PPpoly]

theorem hasDerivAt_Ppoly (x : ℝ) : HasDerivAt Ppoly (dPpoly x) x := by
  have h := ((hasDerivAt_id' x).const_mul (1.78:ℝ)).sub ((hasDerivAt_pow 2 x).const_mul (0.78:ℝ))
  exact h.congr_deriv (by norm_num [dPpoly]; ring)

theorem hasDerivAt_dPpoly (x : ℝ) : HasDerivAt dPpoly (-1.56) x := by
  have h := (hasDerivAt_const x (1.78:ℝ)).sub ((hasDerivAt_id' x).const_mul (1.56:ℝ))
  exact h.congr_deriv (by norm_num)

theorem hasDerivAt_PPpoly (x : ℝ) : HasDerivAt PPpoly (Ppoly x) x := by
  have h := ((hasDerivAt_pow 2 x).const_mul (0.89:ℝ)).sub ((hasDerivAt_pow 3 x).const_mul (0.26:ℝ))
  exact h.congr_deriv (by norm_num [Ppoly,LowBand.taper78]; ring)

theorem deriv_Ppoly : deriv Ppoly = dPpoly := funext fun x => (hasDerivAt_Ppoly x).deriv
theorem deriv_dPpoly : deriv dPpoly = fun _ => (-1.56 : ℝ) := funext fun x => (hasDerivAt_dPpoly x).deriv
theorem contDiff_Ppoly : ContDiff ℝ 2 Ppoly := by unfold Ppoly LowBand.taper78; fun_prop

theorem Ppoly_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ Ppoly x ∧ Ppoly x ≤ 1 :=
  Red.BD.Ppoly_mem_Icc h0 h1
theorem dPpoly_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ dPpoly x ∧ dPpoly x ≤ 2 := by
  unfold dPpoly
  constructor <;> linarith
theorem PPpoly_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ PPpoly x ∧ PPpoly x ≤ 1 := by
  unfold PPpoly
  constructor <;> nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h1),
    mul_nonneg h0 (sub_nonneg.mpr h1),pow_nonneg h0 3,sq_nonneg x]

end MT
end Taper78.BHB

#retaper BHB.MT.Ik BHB.MT.T4 BHB.MT.Wmain BHB.MT.Wprim
  BHB.MT.Ik_eq BHB.MT.Main1_eq BHB.MT.Main1_eq_ofReal BHB.MT.sum_l_dvd_prime
end
end Src_Taper78FirstBasic

section Src_Taper78FirstPerK

noncomputable section
open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

namespace BHB.MT.PK
theorem _root_.Taper78.BHB.MT.PK.term2_alg {θ L ly X kR n N F s1 r ρ : ℝ} (W : Wt θ L ly X kR n N F s1 r ρ)
    {κ Hm Lam v dP P S1 LL0 LL1 C1 A A' : ℝ} (hC1 : 0 ≤ C1) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hLam : |Lam| ≤ 2 * L) (hv0 : 0 ≤ v) (hv1 : v ≤ ly)
    (hdP : |dP| ≤ 2) (hP : |P| ≤ 1)
    (h1 : |S1 - n * X * (κ * Lam + Hm)| ≤ C1 * kR)
    (h0 : |LL0 - N * dP / ly| ≤ A * F * (r / ly + 1 / ly ^ 2))
    (h0' : |LL1 + N * P| ≤ A * F * (r + 1 / ly))
    (hb0 : |LL0| ≤ A' * N * F / ly) (hb1 : |LL1| ≤ A' * N * F) :
    |S1 * (v * LL0 + LL1) - κ * X * (Lam * (v * dP / ly - P))|
      ≤ (2 * C1 * A' + 3 * |Hm| + 4 * A * (|κ| / θ + |Hm|)) * X * ρ := by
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

  have hm : |v * dP / ly - P| ≤ 3 := by
    have h3 : |v * dP / ly| ≤ 2 := by
      have e3 : v * dP / ly = (v / ly) * dP := by ring
      rw [e3, abs_mul, abs_of_nonneg hvly0]
      calc v / ly * |dP| ≤ 1 * (2) := mul_le_mul hvly hdP (abs_nonneg _) zero_le_one
        _ = 2 := one_mul _
    have := abs_sub (v * dP / ly) P
    linarith
  have p2 : |X * Hm * (v * dP / ly - P)| ≤ 3 * |Hm| * X * ρ := by
    have h3 : |X * Hm| ≤ X * |Hm| := by
      rw [abs_mul, abs_of_nonneg hX]
    calc |X * Hm * (v * dP / ly - P)| ≤ (X * |Hm|) * (3) := abs_mul_le_mul h3 hm
      _ = 3 * |Hm| * X * 1 := by ring
      _ ≤ 3 * |Hm| * X * ρ := mul_le_mul_of_nonneg_left hρ3 (by positivity)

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
    _ ≤ 2 * C1 * A' * X * ρ + 3 * |Hm| * X * ρ + 4 * A * (|κ| / θ + |Hm|) * X * ρ :=
        add_le_add (add_le_add p1 p2) p3
    _ = (2 * C1 * A' + 3 * |Hm| + 4 * A * (|κ| / θ + |Hm|)) * X * ρ := by ring
end BHB.MT.PK

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.LL_Ppoly {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ y : ℝ, 2 ≤ y → ∀ kk : ℝ,
    1 ≤ kk → kk ≤ y → ∀ d : ℕ, 1 ≤ d →
      |LLsum Taper78.BHB.Ppoly y kk d 0
          - (d : ℝ) / φ d * Taper78.BHB.MT.dPpoly (1 - Real.log kk / Real.log y) / Real.log y|
        ≤ A * mobiusF (1 / 32) d * ((kk / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2) ∧
      |LLsum Taper78.BHB.Ppoly y kk d 1 + (d : ℝ) / φ d * Taper78.BHB.Ppoly (1 - Real.log kk / Real.log y)|
        ≤ A * mobiusF (1 / 32) d * ((kk / y) ^ (1 / 32 : ℝ) + 1 / Real.log y) ∧
      |LLsum Taper78.BHB.Ppoly y kk d 2| ≤ A * mobiusF (1 / 32) d := by
  obtain ⟨A, hA⟩ := LLsum_asymp hM
  have hB : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |Taper78.BHB.Ppoly x| + |deriv Taper78.BHB.Ppoly x| + |deriv (deriv Taper78.BHB.Ppoly) x| ≤ 5 := by
    intro x hx
    rw [Taper78.BHB.MT.deriv_Ppoly, Taper78.BHB.MT.deriv_dPpoly]
    obtain ⟨h1, h2⟩ := Taper78.BHB.MT.Ppoly_mem hx.1 hx.2
    obtain ⟨h3, h4⟩ := Taper78.BHB.MT.dPpoly_mem hx.1 hx.2
    rw [abs_of_nonneg h1, abs_of_nonneg h3]
    norm_num
    linarith
  refine ⟨|A| * (5), by positivity, fun y hy kk hk1 hky d hd => ?_⟩
  obtain ⟨a0, a1, a2⟩ := hA Taper78.BHB.Ppoly (5) Taper78.BHB.MT.contDiff_Ppoly Taper78.BHB.MT.Ppoly_zero hB y hy kk hk1 hky d hd
  have hy0 : 0 < y := by linarith
  have hk0 : 0 < kk := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hx : Real.log (y / kk) / Real.log y = 1 - Real.log kk / Real.log y := by
    rw [Real.log_div hy0.ne' hk0.ne']
    field_simp
  rw [hx, Taper78.BHB.MT.deriv_Ppoly] at a0
  rw [hx] at a1
  have hF : 0 ≤ mobiusF (1 / 32) d := (mobiusF_pos (by norm_num) d).le
  have hr : 0 ≤ (kk / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hmono : ∀ t : ℝ, 0 ≤ t → A * (5) * mobiusF (1 / 32) d * t
      ≤ |A| * (5) * mobiusF (1 / 32) d * t := by
    intro t ht
    have : A ≤ |A| := le_abs_self A
    have h2 : 0 ≤ 5 * mobiusF (1 / 32) d * t := by positivity
    nlinarith
  refine ⟨le_trans a0 (hmono _ (by positivity)), le_trans a1 (hmono _ (by positivity)), ?_⟩
  have := hmono 1 zero_le_one
  simp only [mul_one] at this
  exact le_trans a2 this
end BHB.MT

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.LL_Ppoly_bound {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ y : ℝ, 2 ≤ y → ∀ kk : ℝ,
    1 ≤ kk → kk ≤ y → ∀ d : ℕ, 1 ≤ d →
      |LLsum Taper78.BHB.Ppoly y kk d 0| ≤ A * ((d : ℝ) / φ d) * mobiusF (1 / 32) d / Real.log y ∧
      |LLsum Taper78.BHB.Ppoly y kk d 1| ≤ A * ((d : ℝ) / φ d) * mobiusF (1 / 32) d ∧
      |LLsum Taper78.BHB.Ppoly y kk d 2| ≤ A * mobiusF (1 / 32) d := by
  obtain ⟨A, hA0, hA⟩ := Taper78.BHB.MT.LL_Ppoly hM
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / Real.log 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  refine ⟨2 + A * (1 + c), by positivity, fun y hy kk hk1 hky d hd => ?_⟩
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
  obtain ⟨hd0, hd1⟩ := Taper78.BHB.MT.dPpoly_mem hx0 hx1
  obtain ⟨hP0, hP1⟩ := Taper78.BHB.MT.Ppoly_mem hx0 hx1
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
  · have h1 : |LLsum Taper78.BHB.Ppoly y kk d 0| ≤ |LLsum Taper78.BHB.Ppoly y kk d 0 - N * Taper78.BHB.MT.dPpoly x / ly|
        + |N * Taper78.BHB.MT.dPpoly x / ly| := by
      have := abs_add_le (LLsum Taper78.BHB.Ppoly y kk d 0 - N * Taper78.BHB.MT.dPpoly x / ly) (N * Taper78.BHB.MT.dPpoly x / ly)
      rwa [sub_add_cancel] at this
    have h2 : |N * Taper78.BHB.MT.dPpoly x / ly| ≤ 2 * (N * F / ly) := by
      rw [abs_of_nonneg (by positivity)]
      have h4 : Taper78.BHB.MT.dPpoly x ≤ 2 * F := by nlinarith
      calc N * Taper78.BHB.MT.dPpoly x / ly = N / ly * Taper78.BHB.MT.dPpoly x := by ring
        _ ≤ N / ly * (2 * F) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 2 * (N * F / ly) := by ring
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
    calc |LLsum Taper78.BHB.Ppoly y kk d 0| ≤ A * F * (r / ly + 1 / ly ^ 2) + 2 * (N * F / ly) := by
          linarith
      _ ≤ A * (1 + c) * (N * F / ly) + 2 * (N * F / ly) := by linarith
      _ = (2 + A * (1 + c)) * N * F / ly := by ring
  · have h1 : |LLsum Taper78.BHB.Ppoly y kk d 1| ≤ |LLsum Taper78.BHB.Ppoly y kk d 1 + N * Taper78.BHB.Ppoly x|
        + |N * Taper78.BHB.Ppoly x| := by
      have := abs_sub (LLsum Taper78.BHB.Ppoly y kk d 1 + N * Taper78.BHB.Ppoly x) (N * Taper78.BHB.Ppoly x)
      rwa [add_sub_cancel_right] at this
    have h2 : |N * Taper78.BHB.Ppoly x| ≤ 2 * (N * F) := by
      rw [abs_of_nonneg (by positivity)]
      have h4 : Taper78.BHB.Ppoly x ≤ 2 * F := by nlinarith
      calc N * Taper78.BHB.Ppoly x ≤ N * (2 * F) := mul_le_mul_of_nonneg_left h4 hN0.le
        _ = 2 * (N * F) := by ring
    have h3 : A * F * (r + 1 / ly) ≤ A * (1 + c) * (N * F) := by
      calc A * F * (r + 1 / ly) ≤ A * F * (1 + c) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = A * (1 + c) * F := by ring
        _ ≤ A * (1 + c) * (N * F) := mul_le_mul_of_nonneg_left hNF hc1
    calc |LLsum Taper78.BHB.Ppoly y kk d 1| ≤ A * F * (r + 1 / ly) + 2 * (N * F) := by linarith
      _ ≤ A * (1 + c) * (N * F) + 2 * (N * F) := by linarith
      _ = (2 + A * (1 + c)) * N * F := by ring
  · refine le_trans a2 ?_
    have h5 : A * 1 ≤ A * (1 + c) := mul_le_mul_of_nonneg_left (by linarith) hA0
    have h6 : A * F ≤ (2 + A * (1 + c)) * F :=
      mul_le_mul_of_nonneg_right (by linarith) hF0.le
    exact h6
end BHB.MT

namespace BHB.MT.PK
theorem _root_.Taper78.BHB.MT.PK.abs_dPpoly_le {θ T : ℝ} {k : ℕ} (st : Setup θ T k) : |Taper78.BHB.MT.dPpoly (xk θ T k)| ≤ 2 := by
  obtain ⟨h0, h1⟩ := Taper78.BHB.MT.dPpoly_mem st.hx0 st.hx1
  rw [abs_of_nonneg h0]
  exact h1
end BHB.MT.PK

namespace BHB.MT.PK
theorem _root_.Taper78.BHB.MT.PK.abs_Ppoly_le {θ T : ℝ} {k : ℕ} (st : Setup θ T k) : |Taper78.BHB.Ppoly (xk θ T k)| ≤ 1 := by
  obtain ⟨h0, h1⟩ := Taper78.BHB.MT.Ppoly_mem st.hx0 st.hx1
  rw [abs_of_nonneg h0]
  exact h1
end BHB.MT.PK

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.term1 (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k ∈ Krange θ T,
      |S2 w T k * LLsum Taper78.BHB.Ppoly (ymol θ T) k k 0
          - w.kap1 * Xk T k
            * ((L0 T + Real.log k) ^ 2 / 2 * Taper78.BHB.MT.dPpoly (xk θ T k) / Real.log (ymol θ T))|
        ≤ C * Xk T k * rho θ T k := by
  obtain ⟨C₂, T₂, h2⟩ := S2_asymp w
  obtain ⟨A, hA0, hA⟩ := Taper78.BHB.MT.LL_Ppoly hM
  obtain ⟨A', hA'0, hA'⟩ := Taper78.BHB.MT.LL_Ppoly_bound hM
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
end BHB.MT

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.term2 (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k ∈ Krange θ T,
      |S1 w T k * (Real.log k * LLsum Taper78.BHB.Ppoly (ymol θ T) k k 0 + LLsum Taper78.BHB.Ppoly (ymol θ T) k k 1)
          - w.kap1 * Xk T k
            * ((L0 T + Real.log k)
                * (Real.log k * Taper78.BHB.MT.dPpoly (xk θ T k) / Real.log (ymol θ T) - Taper78.BHB.Ppoly (xk θ T k)))|
        ≤ C * Xk T k * rho θ T k := by
  obtain ⟨C₁, T₁, h1⟩ := S1_asymp w
  obtain ⟨A, hA0, hA⟩ := Taper78.BHB.MT.LL_Ppoly hM
  obtain ⟨A', hA'0, hA'⟩ := Taper78.BHB.MT.LL_Ppoly_bound hM
  refine ⟨2 * |C₁| * A' + 3 * |mom1 (Hsym w.h)|
      + 4 * A * (|w.kap1| / θ + |mom1 (Hsym w.h)|), max T₁ (PK.T0 θ), fun T hT k hk => ?_⟩
  have st := PK.setup hθ hθ1 (le_trans (le_max_right _ _) hT) hk
  have W := st.wt hθ hθ1
  have a1 := h1 T (le_trans (le_max_left _ _) hT) k st.hk1 st.hkT
  rw [log_Xk st.hT0 st.hk1] at a1
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast st.hk1
  obtain ⟨b0, b1, -⟩ := hA (ymol θ T) st.hy2 k hk1R st.hky k st.hk1
  obtain ⟨c0, Taper78.BHB.c1, -⟩ := hA' (ymol θ T) st.hy2 k hk1R st.hky k st.hk1
  have a1' : |S1 w T k - (φ k : ℝ) / k * Xk T k
        * (w.kap1 * (L0 T + Real.log k) + mom1 (Hsym w.h))| ≤ |C₁| * k :=
    le_trans a1 (PK.le_abs_mul C₁ (Nat.cast_nonneg k))
  exact Taper78.BHB.MT.PK.term2_alg W (abs_nonneg _) hA0 hA'0 (PK.abs_Lam_le st) st.hv0 st.hv1
    (Taper78.BHB.MT.PK.abs_dPpoly_le st) (Taper78.BHB.MT.PK.abs_Ppoly_le st) a1' b0 b1 c0 Taper78.BHB.c1
end BHB.MT

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.term3 (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k ∈ Krange θ T,
      |S0 w T k * (Real.log k * LLsum Taper78.BHB.Ppoly (ymol θ T) k k 1 + LLsum Taper78.BHB.Ppoly (ymol θ T) k k 2)
          + w.kap1 * Xk T k * (Real.log k * Taper78.BHB.Ppoly (xk θ T k))|
        ≤ C * Xk T k * rho θ T k := by
  obtain ⟨C₀', h0⟩ := S0_asymp w
  obtain ⟨A, hA0, hA⟩ := Taper78.BHB.MT.LL_Ppoly hM
  obtain ⟨A', hA'0, hA'⟩ := Taper78.BHB.MT.LL_Ppoly_bound hM
  refine ⟨7 * |C₀'| * (A' + A) + 2 * |w.kap1| * A, PK.T0 θ, fun T hT k hk => ?_⟩
  have st := PK.setup hθ hθ1 hT hk
  have W := st.wt hθ hθ1
  have a0 := h0 T st.hT0 k st.hk1
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast st.hk1
  obtain ⟨-, b1, b2⟩ := hA (ymol θ T) st.hy2 k hk1R st.hky k st.hk1
  obtain ⟨-, Taper78.BHB.c1, -⟩ := hA' (ymol θ T) st.hy2 k hk1R st.hky k st.hk1
  have a0' : |S0 w T k - (φ k : ℝ) / k * w.kap1 * Xk T k| ≤ |C₀'| * k :=
    le_trans a0 (PK.le_abs_mul C₀' (Nat.cast_nonneg k))
  exact PK.term3_alg W (abs_nonneg _) hA0 hA'0 st.hv0 st.hv1 a0' b1 b2 Taper78.BHB.c1
end BHB.MT

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.term4a (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k ∈ Krange θ T,
      |Taper78.BHB.MT.T4 w θ T k + w.kap1 * Xk T k / Real.log (ymol θ T)
          * ∑ p ∈ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ k),
              vp p * Taper78.BHB.MT.dPpoly (xk θ T k - Real.log p / Real.log (ymol θ T))|
        ≤ C * Xk T k * rho θ T k := by
  obtain ⟨C0, h0⟩ := S0_asymp w
  obtain ⟨Cp, hCp⟩ := Sp_asymp w
  obtain ⟨A, hA0, hA⟩ := Taper78.BHB.MT.LL_Ppoly hM
  obtain ⟨A', hA'0, hA'⟩ := Taper78.BHB.MT.LL_Ppoly_bound hM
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
          * (-(1 / (p : ℝ)) * LLsum Taper78.BHB.Ppoly (ymol θ T) ((k : ℝ) * p) (k * p) 0)
        + w.kap1 * Xk T k / Real.log (ymol θ T)
          * (vp p * Taper78.BHB.MT.dPpoly (xk θ T k - Real.log p / Real.log (ymol θ T)))|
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
    have b0' : |LLsum Taper78.BHB.Ppoly (ymol θ T) ((k : ℝ) * p) (k * p) 0
          - (k : ℝ) / φ k * ((p : ℝ) / ((p : ℝ) - 1))
            * Taper78.BHB.MT.dPpoly (xk θ T k - Real.log p / Real.log (ymol θ T)) / Real.log (ymol θ T)|
        ≤ A * (3 * mobiusF (1 / 32) k)
          * (((p : ℝ) / (ymol θ T / k)) ^ (1 / 32 : ℝ) / Real.log (ymol θ T)
            + 1 / Real.log (ymol θ T) ^ 2) := by
      refine le_trans b0 ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFp hA0) (by positivity)
    have c0' : |LLsum Taper78.BHB.Ppoly (ymol θ T) ((k : ℝ) * p) (k * p) 0|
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

  unfold Taper78.BHB.MT.T4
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
end BHB.MT

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.term4b {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k ∈ Krange θ T,
      |∑ p ∈ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ k),
            vp p * Taper78.BHB.MT.dPpoly (xk θ T k - Real.log p / Real.log (ymol θ T))
          - Real.log (ymol θ T) ^ 2 * Taper78.BHB.MT.PPpoly (xk θ T k)|
        ≤ C * Real.log (ymol θ T) := by
  obtain ⟨A, hA⟩ := sum_prime_weight
  refine ⟨6 * |A|, PK.T0 θ, fun T hT k hk => ?_⟩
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

  have hGc : ContDiff ℝ 1 (fun s : ℝ => Taper78.BHB.MT.dPpoly (x - s / ly)) := by
    unfold Taper78.BHB.MT.dPpoly
    fun_prop
  have hGd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Taper78.BHB.MT.dPpoly (x - s / ly)) (1.56 / ly) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => x - s / ly) (-(1 / ly)) s :=
      ((hasDerivAt_id' s).div_const ly).const_sub x
    have h2 := (Taper78.BHB.MT.hasDerivAt_dPpoly (x - s / ly)).comp s h1
    have h3 : HasDerivAt (Taper78.BHB.MT.dPpoly ∘ fun s : ℝ => x - s / ly) (1.56 / ly) s :=
      h2.congr_deriv (by ring)
    exact h3
  have hM : ∀ s ∈ Set.Icc 0 V, |Taper78.BHB.MT.dPpoly (x - s / ly)| ≤ 2 := by
    intro s hs
    have h1 : 0 ≤ x - s / ly := by
      rw [sub_nonneg, div_le_iff₀ hly0, ← hVx]
      exact hs.2
    have h2 : x - s / ly ≤ 1 := by
      have h3 : 0 ≤ s / ly := div_nonneg hs.1 hly0.le
      have h4 : x ≤ 1 := st.hx1
      linarith
    obtain ⟨h3, h4⟩ := Taper78.BHB.MT.dPpoly_mem h1 h2
    rw [abs_of_nonneg h3]
    exact h4
  have hM1 : ∀ s ∈ Set.Icc 0 V, |deriv (fun s : ℝ => Taper78.BHB.MT.dPpoly (x - s / ly)) s| ≤ 1.56 / ly := by
    intro s _
    rw [(hGd s).deriv, abs_of_nonneg (by positivity)]
  have h := hA k hk1 (fun s : ℝ => Taper78.BHB.MT.dPpoly (x - s / ly)) hGc V (2) (1.56 / ly) hV0 hM hM1
  rw [hexp] at h

  have hint : ∫ s in (0 : ℝ)..V, s * Taper78.BHB.MT.dPpoly (x - s / ly) = ly ^ 2 * Taper78.BHB.MT.PPpoly x := by
    have hΦ : ∀ s ∈ Set.uIcc 0 V,
        HasDerivAt (fun s : ℝ => (1.78 - 1.56*x) / 2 * s ^ 2 + s ^ 3 / (3 * ly / 1.56))
          (s * Taper78.BHB.MT.dPpoly (x - s / ly)) s := by
      intro s _
      have h1 := ((hasDerivAt_pow 2 s).const_mul ((1.78 - 1.56*x) / 2)).fun_add
        ((hasDerivAt_pow 3 s).div_const (3 * ly / 1.56))
      refine h1.congr_deriv ?_
      unfold Taper78.BHB.MT.dPpoly
      norm_num
      field_simp
      ring
    have hcont : Continuous (fun s : ℝ => s * Taper78.BHB.MT.dPpoly (x - s / ly)) := by
      unfold Taper78.BHB.MT.dPpoly
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ (hcont.intervalIntegrable _ _)]
    rw [hVx]
    unfold Taper78.BHB.MT.PPpoly
    field_simp
    ring
  rw [hint] at h
  have hbound : A * (2 * (1 + V + v) + 1.56 / ly * V ^ 2) ≤ 6 * |A| * ly := by
    have h2 : V ≤ ly := by
      rw [hVdef]
      linarith
    have h3 : 1.56 / ly * V ^ 2 ≤ 1.56*ly := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hly0]
      nlinarith
    have h4 : V + v = ly := by
      rw [hVdef]
      ring
    have h1 : 2 * (1 + V + v) + 1.56 / ly * V ^ 2 ≤ 6 * ly := by linarith
    have h0 : 0 ≤ 2 * (1 + V + v) + 1.56 / ly * V ^ 2 := by positivity
    calc A * (2 * (1 + V + v) + 1.56 / ly * V ^ 2)
        ≤ |A| * (2 * (1 + V + v) + 1.56 / ly * V ^ 2) := PK.le_abs_mul A h0
      _ ≤ |A| * (6 * ly) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = 6 * |A| * ly := by ring
  exact le_trans h hbound
end BHB.MT

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.term4 (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k ∈ Krange θ T,
      |Taper78.BHB.MT.T4 w θ T k + w.kap1 * Xk T k * (Real.log (ymol θ T) * Taper78.BHB.MT.PPpoly (xk θ T k))|
        ≤ C * Xk T k * rho θ T k := by
  obtain ⟨C₁, T₁, h1⟩ := Taper78.BHB.MT.term4a w hθ hθ1 hM
  obtain ⟨C₂, T₂, h2⟩ := Taper78.BHB.MT.term4b hθ hθ1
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
    vp p * Taper78.BHB.MT.dPpoly (xk θ T k - Real.log p / Real.log (ymol θ T)) with hSg
  set ly := Real.log (ymol θ T) with hlydef
  have e : Taper78.BHB.MT.T4 w θ T k + w.kap1 * Xk T k * (ly * Taper78.BHB.MT.PPpoly (xk θ T k))
      = (Taper78.BHB.MT.T4 w θ T k + w.kap1 * Xk T k / ly * Sg)
        - w.kap1 * Xk T k / ly * (Sg - ly ^ 2 * Taper78.BHB.MT.PPpoly (xk θ T k)) := by
    field_simp
    ring
  rw [e]
  have hb' : |w.kap1 * Xk T k / ly * (Sg - ly ^ 2 * Taper78.BHB.MT.PPpoly (xk θ T k))|
      ≤ |w.kap1| * |C₂| * Xk T k := by
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hX, abs_of_pos (by linarith : (0 : ℝ) < ly)]
    have hb2 : |Sg - ly ^ 2 * Taper78.BHB.MT.PPpoly (xk θ T k)| ≤ |C₂| * ly :=
      le_trans b (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    calc |w.kap1| * Xk T k / ly * |Sg - ly ^ 2 * Taper78.BHB.MT.PPpoly (xk θ T k)|
        ≤ |w.kap1| * Xk T k / ly * (|C₂| * ly) :=
          mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = |w.kap1| * |C₂| * Xk T k := by
          field_simp
  have hC₂ : 0 ≤ |w.kap1| * |C₂| * Xk T k := by positivity
  calc |(Taper78.BHB.MT.T4 w θ T k + w.kap1 * Xk T k / ly * Sg)
        - w.kap1 * Xk T k / ly * (Sg - ly ^ 2 * Taper78.BHB.MT.PPpoly (xk θ T k))|
      ≤ |Taper78.BHB.MT.T4 w θ T k + w.kap1 * Xk T k / ly * Sg|
        + |w.kap1 * Xk T k / ly * (Sg - ly ^ 2 * Taper78.BHB.MT.PPpoly (xk θ T k))| := abs_sub _ _
    _ ≤ C₁ * Xk T k * rho θ T k + |w.kap1| * |C₂| * Xk T k := add_le_add a hb'
    _ ≤ C₁ * Xk T k * rho θ T k + |w.kap1| * |C₂| * Xk T k * rho θ T k := by
        have := mul_le_mul_of_nonneg_left hρ hC₂
        rw [mul_one] at this
        linarith
    _ = (C₁ + |w.kap1| * |C₂|) * Xk T k * rho θ T k := by ring
end BHB.MT

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.Ik_asymp (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k ∈ Krange θ T,
      |Taper78.BHB.MT.Ik w θ T k
          - w.kap1 * Xk T k * Taper78.BHB.MT.Wmain (L0 T) (Real.log (ymol θ T)) (Real.log k)|
        ≤ C * Xk T k * rho θ T k := by
  obtain ⟨C₁, T₁, h1⟩ := Taper78.BHB.MT.term1 w hθ hθ1 hM
  obtain ⟨C₂, T₂, h2⟩ := Taper78.BHB.MT.term2 w hθ hθ1 hM
  obtain ⟨C₃, T₃, h3⟩ := Taper78.BHB.MT.term3 w hθ hθ1 hM
  obtain ⟨C₄, T₄, h4⟩ := Taper78.BHB.MT.term4 w hθ hθ1 hM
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
  rw [Taper78.BHB.MT.Ik_eq w θ hT0 hk1]
  set y := ymol θ T with hy
  set ly := Real.log y with hly
  set v := Real.log (k : ℝ) with hv
  set X := Xk T k with hXdef
  set κ := w.kap1 with hκ
  set t1 := S2 w T k * LLsum Taper78.BHB.Ppoly y k k 0 with ht1
  set t2 := S1 w T k * (v * LLsum Taper78.BHB.Ppoly y k k 0 + LLsum Taper78.BHB.Ppoly y k k 1) with ht2
  set t3 := S0 w T k * (v * LLsum Taper78.BHB.Ppoly y k k 1 + LLsum Taper78.BHB.Ppoly y k k 2) with ht3
  set t4 := Taper78.BHB.MT.T4 w θ T k with ht4
  have hx : xk θ T k = 1 - v / ly := rfl
  rw [hx] at a1 a2 a3 a4
  have e : t1 - t2 - t3 + t4 - κ * X * Taper78.BHB.MT.Wmain (L0 T) ly v
      = (t1 - κ * X * ((L0 T + v) ^ 2 / 2 * Taper78.BHB.MT.dPpoly (1 - v / ly) / ly))
        - (t2 - κ * X * ((L0 T + v) * (v * Taper78.BHB.MT.dPpoly (1 - v / ly) / ly - Taper78.BHB.Ppoly (1 - v / ly))))
        - (t3 + κ * X * (v * Taper78.BHB.Ppoly (1 - v / ly)))
        + (t4 + κ * X * (ly * Taper78.BHB.MT.PPpoly (1 - v / ly))) := by
    unfold Taper78.BHB.MT.Wmain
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
end Src_Taper78FirstPerK

section Src_Taper78FirstSumK

noncomputable section
open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

namespace BHB.MT.SK
def _root_.Taper78.BHB.MT.SK.Wder (L₀ ly v : ℝ) : ℝ :=
  -v * Taper78.BHB.MT.dPpoly (1 - v / ly) / ly + 1.56 * ((L₀ ^ 2 - v ^ 2) / 2 / ly ^ 2) + 3 * Taper78.BHB.Ppoly (1 - v / ly)
    - (L₀ + 2 * v) * Taper78.BHB.MT.dPpoly (1 - v / ly) / ly
end BHB.MT.SK

namespace BHB.MT.SK
theorem _root_.Taper78.BHB.MT.SK.hasDerivAt_Wmain (L₀ : ℝ) {ly : ℝ} (hly : ly ≠ 0) (v : ℝ) :
    HasDerivAt (Taper78.BHB.MT.Wmain L₀ ly) (Taper78.BHB.MT.SK.Wder L₀ ly v) v := by
  have hx : HasDerivAt (fun v : ℝ => 1 - v / ly) (-(1 / ly)) v := by
    have h := ((hasDerivAt_id' v).div_const ly).const_sub 1
    exact h.congr_deriv (by ring)
  have hdP : HasDerivAt (fun v : ℝ => Taper78.BHB.MT.dPpoly (1 - v / ly)) (-1.56 * -(1 / ly)) v := by
    have := (Taper78.BHB.MT.hasDerivAt_dPpoly (1 - v / ly)).comp v hx
    exact this
  have hP : HasDerivAt (fun v : ℝ => Taper78.BHB.Ppoly (1 - v / ly)) (Taper78.BHB.MT.dPpoly (1 - v / ly) * -(1 / ly)) v := by
    have := (Taper78.BHB.MT.hasDerivAt_Ppoly (1 - v / ly)).comp v hx
    exact this
  have hPP : HasDerivAt (fun v : ℝ => Taper78.BHB.MT.PPpoly (1 - v / ly)) (Taper78.BHB.Ppoly (1 - v / ly) * -(1 / ly)) v := by
    have := (Taper78.BHB.MT.hasDerivAt_PPpoly (1 - v / ly)).comp v hx
    exact this
  have hsq : HasDerivAt (fun v : ℝ => v ^ 2) ((2 : ℕ) * v ^ (2 - 1) * 1) v :=
    (hasDerivAt_id' v).pow 2
  have hA : HasDerivAt (fun v : ℝ => (1 / (2 * ly) : ℝ) * (L₀ ^ 2 - v ^ 2))
      ((1 / (2 * ly) : ℝ) * (0 - (2 : ℕ) * v ^ (2 - 1) * 1)) v :=
    ((hasDerivAt_const v (L₀ ^ 2)).fun_sub hsq).const_mul _
  have hB : HasDerivAt (fun v : ℝ => L₀ + 2 * v) (2 * 1) v :=
    ((hasDerivAt_id' v).const_mul 2).const_add L₀
  have h := ((hA.fun_mul hdP).fun_add (hB.fun_mul hP)).fun_sub (hPP.const_mul ly)
  have e : Taper78.BHB.MT.Wmain L₀ ly = fun v : ℝ =>
      (1 / (2 * ly) : ℝ) * (L₀ ^ 2 - v ^ 2) * Taper78.BHB.MT.dPpoly (1 - v / ly)
        + (L₀ + 2 * v) * Taper78.BHB.Ppoly (1 - v / ly) - ly * Taper78.BHB.MT.PPpoly (1 - v / ly) := by
    funext v
    unfold Taper78.BHB.MT.Wmain
    field_simp
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold Taper78.BHB.MT.SK.Wder
  field_simp
  ring
end BHB.MT.SK

namespace BHB.MT.SK
theorem _root_.Taper78.BHB.MT.SK.Wmain_Wder_abs_le {θ L L₀ v : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hL : 1 / θ ≤ L)
    (hL0 : 0 ≤ L₀) (hL0L : L₀ ≤ L) (hv0 : 0 ≤ v) (hv1 : v ≤ θ * L) :
    |Taper78.BHB.MT.Wmain L₀ (θ * L) v| ≤ (10 + 10 / θ + 1 / θ ^ 2) * L ∧
      |Taper78.BHB.MT.SK.Wder L₀ (θ * L) v| ≤ 10 + 10 / θ + 1 / θ ^ 2 := by
  have hr0 : 0 < 1 / θ := by positivity
  have hLpos : 0 < L := lt_of_lt_of_le hr0 hL
  obtain ⟨ly, hly⟩ : ∃ ly : ℝ, ly = θ * L := ⟨_, rfl⟩
  rw [← hly] at hv1 ⊢
  have hly0 : 0 < ly := by rw [hly]; positivity
  have hlyL : ly ≤ L := by rw [hly]; nlinarith
  have hvL : v ≤ L := le_trans hv1 hlyL

  have hq0 : 0 ≤ v / ly := div_nonneg hv0 hly0.le
  have hq1 : v / ly ≤ 1 := (div_le_one hly0).mpr hv1
  obtain ⟨hP0, hP1⟩ := Taper78.BHB.MT.Ppoly_mem (sub_nonneg.mpr hq1) (by linarith : 1 - v / ly ≤ 1)
  obtain ⟨hD0, hD1⟩ := Taper78.BHB.MT.dPpoly_mem (sub_nonneg.mpr hq1) (by linarith : 1 - v / ly ≤ 1)
  obtain ⟨hQ0, hQ1⟩ := Taper78.BHB.MT.PPpoly_mem (sub_nonneg.mpr hq1) (by linarith : 1 - v / ly ≤ 1)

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
  have hD : |Taper78.BHB.MT.dPpoly (1 - v / ly)| ≤ 2 := by
    rw [abs_of_nonneg hD0]
    exact hD1
  constructor
  ·
    have e : Taper78.BHB.MT.Wmain L₀ ly v = (L₀ ^ 2 - v ^ 2) / 2 * Taper78.BHB.MT.dPpoly (1 - v / ly) / ly
        + (L₀ + 2 * v) * Taper78.BHB.Ppoly (1 - v / ly) - ly * Taper78.BHB.MT.PPpoly (1 - v / ly) := by
      unfold Taper78.BHB.MT.Wmain
      ring
    have t1 : |(L₀ ^ 2 - v ^ 2) / 2 * Taper78.BHB.MT.dPpoly (1 - v / ly) / ly| ≤ 1 * (1 / θ) * L := by
      rw [abs_div, abs_mul, abs_of_pos hly0]
      calc |(L₀ ^ 2 - v ^ 2) / 2| * |Taper78.BHB.MT.dPpoly (1 - v / ly)| / ly
          ≤ L ^ 2 / 2 * (2) / ly := by
            apply div_le_div_of_nonneg_right _ hly0.le
            exact mul_le_mul ha hD (abs_nonneg _) (by positivity)
        _ = 1 * (L / ly) * L := by ring
        _ = 1 * (1 / θ) * L := by rw [hLly]
    have t2a : 0 ≤ (L₀ + 2 * v) * Taper78.BHB.Ppoly (1 - v / ly) := mul_nonneg (by linarith) hP0
    have t2b : (L₀ + 2 * v) * Taper78.BHB.Ppoly (1 - v / ly) ≤ 3 * L := by
      calc (L₀ + 2 * v) * Taper78.BHB.Ppoly (1 - v / ly) ≤ (3 * L) * 1 :=
            mul_le_mul (by linarith) hP1 hP0 (by linarith)
        _ = 3 * L := by ring
    have t3a : 0 ≤ ly * Taper78.BHB.MT.PPpoly (1 - v / ly) := mul_nonneg hly0.le hQ0
    have t3b : ly * Taper78.BHB.MT.PPpoly (1 - v / ly) ≤ L := by
      calc ly * Taper78.BHB.MT.PPpoly (1 - v / ly) ≤ L * 1 := mul_le_mul hlyL hQ1 hQ0 hLpos.le
        _ = L := by ring
    have hC : 1 * (1 / θ) * L + 3 * L + L ≤ (10 + 10 / θ + 1 / θ ^ 2) * L := by
      have h1 : 0 ≤ 1 / θ ^ 2 := by positivity
      have h2 : 1 * (1 / θ) + 3 + 1 ≤ 10 + 10 / θ + 1 / θ ^ 2 := by
        have : 10 / θ = 10 * (1 / θ) := by ring
        rw [this]
        linarith
      calc 1 * (1 / θ) * L + 3 * L + L = (1 * (1 / θ) + 3 + 1) * L := by ring
        _ ≤ (10 + 10 / θ + 1 / θ ^ 2) * L := mul_le_mul_of_nonneg_right h2 hLpos.le
    rw [e]
    have t1' := abs_le.mp t1
    rw [abs_le]
    constructor <;> linarith [t1'.1, t1'.2]
  ·
    have e : Taper78.BHB.MT.SK.Wder L₀ ly v = -(v / ly) * Taper78.BHB.MT.dPpoly (1 - v / ly) + 1.56 * ((L₀ ^ 2 - v ^ 2) / 2 / ly ^ 2)
        + 3 * Taper78.BHB.Ppoly (1 - v / ly) - (L₀ / ly + 2 * (v / ly)) * Taper78.BHB.MT.dPpoly (1 - v / ly) := by
      unfold Taper78.BHB.MT.SK.Wder
      ring
    have t1a : 0 ≤ v / ly * Taper78.BHB.MT.dPpoly (1 - v / ly) := mul_nonneg hq0 hD0
    have t1b : v / ly * Taper78.BHB.MT.dPpoly (1 - v / ly) ≤ 2 := by
      calc v / ly * Taper78.BHB.MT.dPpoly (1 - v / ly) ≤ 1 * (2) := mul_le_mul hq1 hD1 hD0 zero_le_one
        _ = 2 := by ring
    have t2 : |(L₀ ^ 2 - v ^ 2) / 2 / ly ^ 2| ≤ 1 / 2 * (1 / θ ^ 2) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ly ^ 2)]
      calc |(L₀ ^ 2 - v ^ 2) / 2| / ly ^ 2 ≤ L ^ 2 / 2 / ly ^ 2 :=
            div_le_div_of_nonneg_right ha (by positivity)
        _ = 1 / 2 * (L ^ 2 / ly ^ 2) := by ring
        _ = 1 / 2 * (1 / θ ^ 2) := by rw [hLly2]
    have t4a : 0 ≤ (L₀ / ly + 2 * (v / ly)) * Taper78.BHB.MT.dPpoly (1 - v / ly) :=
      mul_nonneg (by linarith) hD0
    have t4b : (L₀ / ly + 2 * (v / ly)) * Taper78.BHB.MT.dPpoly (1 - v / ly) ≤ (1 / θ + 2) * (2) :=
      mul_le_mul (by linarith) hD1 hD0 (by linarith)
    have h1 : 0 ≤ 1 / θ ^ 2 := by positivity
    have h10 : 10 / θ = 10 * (1 / θ) := by ring
    rw [e, h10]
    have t2' := abs_le.mp t2
    rw [abs_le]
    constructor <;> linarith [t2'.1, t2'.2]
end BHB.MT.SK

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.hasDerivAt_Wprim (L₀ : ℝ) {ly : ℝ} (hly : ly ≠ 0) (v : ℝ) :
    HasDerivAt (Taper78.BHB.MT.Wprim L₀ ly) (Taper78.BHB.MT.Wmain L₀ ly v) v := by
  have hx : HasDerivAt (fun v : ℝ => 1 - v / ly) (-(1 / ly)) v := by
    have h := ((hasDerivAt_id' v).div_const ly).const_sub 1
    exact h.congr_deriv (by ring)
  have hP : HasDerivAt (fun v : ℝ => Taper78.BHB.Ppoly (1 - v / ly)) (Taper78.BHB.MT.dPpoly (1 - v / ly) * -(1 / ly)) v := by
    have := (Taper78.BHB.MT.hasDerivAt_Ppoly (1 - v / ly)).comp v hx
    exact this
  have hPP : HasDerivAt (fun v : ℝ => Taper78.BHB.MT.PPpoly (1 - v / ly)) (Taper78.BHB.Ppoly (1 - v / ly) * -(1 / ly)) v := by
    have := (Taper78.BHB.MT.hasDerivAt_PPpoly (1 - v / ly)).comp v hx
    exact this
  have hsq : HasDerivAt (fun v : ℝ => v ^ 2) ((2 : ℕ) * v ^ (2 - 1) * 1) v :=
    (hasDerivAt_id' v).pow 2
  have hA : HasDerivAt (fun v : ℝ => (-(1 / 2 : ℝ)) * (L₀ ^ 2 - v ^ 2))
      ((-(1 / 2 : ℝ)) * (0 - (2 : ℕ) * v ^ (2 - 1) * 1)) v :=
    ((hasDerivAt_const v (L₀ ^ 2)).fun_sub hsq).const_mul _
  have hB : HasDerivAt (fun v : ℝ => ly * (L₀ + v)) (ly * 1) v :=
    ((hasDerivAt_id' v).const_add L₀).const_mul ly
  have h := (hA.fun_mul hP).fun_sub (hB.fun_mul hPP)
  have e : Taper78.BHB.MT.Wprim L₀ ly = fun v : ℝ =>
      (-(1 / 2 : ℝ)) * (L₀ ^ 2 - v ^ 2) * Taper78.BHB.Ppoly (1 - v / ly)
        - ly * (L₀ + v) * Taper78.BHB.MT.PPpoly (1 - v / ly) := by
    funext v
    unfold Taper78.BHB.MT.Wprim
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold Taper78.BHB.MT.Wmain
  field_simp
  ring
end BHB.MT

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.continuous_Wmain (L₀ ly : ℝ) : Continuous (Taper78.BHB.MT.Wmain L₀ ly) := by
  unfold Taper78.BHB.MT.Wmain Taper78.BHB.MT.dPpoly Taper78.BHB.Ppoly LowBand.taper78 Taper78.BHB.MT.PPpoly
  fun_prop
end BHB.MT

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.integral_Wmain (L₀ : ℝ) {ly : ℝ} (hly : ly ≠ 0) :
    ∫ v in (0 : ℝ)..ly, Taper78.BHB.MT.Wmain L₀ ly v = L₀ ^ 2 / 2 + ly * L₀ * (63 / 100) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => Taper78.BHB.MT.hasDerivAt_Wprim L₀ hly v)
    ((Taper78.BHB.MT.continuous_Wmain L₀ ly).intervalIntegrable _ _)]
  unfold Taper78.BHB.MT.Wprim
  rw [div_self hly, sub_self, zero_div, sub_zero, Taper78.BHB.MT.Ppoly_zero, Taper78.BHB.MT.PPpoly_zero, Taper78.BHB.MT.Ppoly_one, Taper78.BHB.MT.PPpoly_one]
  ring
end BHB.MT

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.contDiff_Wmain (L₀ ly : ℝ) : ContDiff ℝ 1 (Taper78.BHB.MT.Wmain L₀ ly) := by
  unfold Taper78.BHB.MT.Wmain Taper78.BHB.MT.dPpoly Taper78.BHB.Ppoly Taper78.BHB.MT.PPpoly LowBand.taper78
  fun_prop
end BHB.MT

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.Wmain_bound {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ∀ v ∈ Set.Icc 0 (Real.log (ymol θ T)),
      |Taper78.BHB.MT.Wmain (L0 T) (Real.log (ymol θ T)) v| ≤ C * Real.log T ∧
      |deriv (Taper78.BHB.MT.Wmain (L0 T) (Real.log (ymol θ T))) v| ≤ C := by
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
  rw [(Taper78.BHB.MT.SK.hasDerivAt_Wmain (L0 T) hne v).deriv]
  exact Taper78.BHB.MT.SK.Wmain_Wder_abs_le hθ hθ1 hL hL0 hL0L hv.1 hv.2
end BHB.MT

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.sum_Wmain {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Taper78.BHB.MT.Wmain (L0 T) (Real.log (ymol θ T)) (Real.log k)
        - (L0 T ^ 2 / 2 + Real.log (ymol θ T) * L0 T * (63 / 100))| ≤ C * Real.log T := by
  obtain ⟨A, hA0, hA⟩ := sum_sqfree_C1
  obtain ⟨C, T₁, hC⟩ := Taper78.BHB.MT.Wmain_bound hθ hθ1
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
  have key := hA (Taper78.BHB.MT.Wmain (L0 T) ly) (Taper78.BHB.MT.contDiff_Wmain _ _) ly (by linarith)
  rw [Taper78.BHB.MT.integral_Wmain (L0 T) (by linarith : ly ≠ 0)] at key
  rw [hK]
  refine le_trans key ?_
  have h1 : |Taper78.BHB.MT.Wmain (L0 T) ly ly| ≤ |C| * Real.log T :=
    le_trans (hb ly ⟨by linarith, le_rfl⟩).1
      (mul_le_mul_of_nonneg_right (le_abs_self C) hL0.le)
  have h2 : ∫ s in (0 : ℝ)..ly, |deriv (Taper78.BHB.MT.Wmain (L0 T) ly) s| ≤ |C| * Real.log T := by
    have hmono : ∫ s in (0 : ℝ)..ly, |deriv (Taper78.BHB.MT.Wmain (L0 T) ly) s| ≤ ∫ _s in (0 : ℝ)..ly, |C| := by
      apply intervalIntegral.integral_mono_on (by linarith)
      · exact (((Taper78.BHB.MT.contDiff_Wmain (L0 T) ly).continuous_deriv le_rfl).abs).intervalIntegrable _ _
      · exact intervalIntegrable_const
      · intro s hs
        exact le_trans (hb s hs).2 (le_abs_self C)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    calc ∫ s in (0 : ℝ)..ly, |deriv (Taper78.BHB.MT.Wmain (L0 T) ly) s| ≤ ly * |C| := hmono
      _ ≤ Real.log T * |C| := mul_le_mul_of_nonneg_right hlyL (abs_nonneg _)
      _ = |C| * Real.log T := mul_comm _ _
  calc A * (|Taper78.BHB.MT.Wmain (L0 T) ly ly| + ∫ s in (0 : ℝ)..ly, |deriv (Taper78.BHB.MT.Wmain (L0 T) ly) s|)
      ≤ A * (|C| * Real.log T + |C| * Real.log T) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hA0
    _ = A * (|C| + |C|) * Real.log T := by ring
end BHB.MT
end
end Src_Taper78FirstSumK

section Src_Taper78FirstMain

noncomputable section
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.lead_diff {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {T : ℝ} (hT : Real.exp 1 ≤ T) :
    |(L0 T ^ 2 / 2 + Real.log (ymol θ T) * L0 T * (63 / 100)) - Taper78.BHB.c1 θ * Real.log T ^ 2|
      ≤ 8 * Real.log T := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hT
  obtain ⟨hc0, hc2⟩ := log_two_pi_mem
  rw [log_ymol hT0, L0_eq hT0]
  set L := Real.log T with hLdef
  set c := Real.log (2 * π) with hcdef
  unfold Taper78.BHB.c1
  have e : (L - c) ^ 2 / 2 + θ * L * (L - c) * (63 / 100) - (1 / 2 + 63 * θ / 100) * L ^ 2
      = c ^ 2 / 2 - c * L * (1 + 63 * θ / 100) := by ring
  rw [e, abs_le]
  have h1 : 0 ≤ c * L := mul_nonneg hc0 (by linarith)
  have h2 : c * L ≤ 2 * L := mul_le_mul_of_nonneg_right hc2 (by linarith)
  have h3 : c ^ 2 ≤ 4 := by nlinarith
  have h4 : 0 ≤ c ^ 2 := sq_nonneg c
  have h5 : c * L * (1 + 63 * θ / 100) ≤ 2 * L * 2 := by
    apply mul_le_mul h2 (by linarith) (by positivity) (by linarith)
  have h6 : 0 ≤ c * L * (1 + 63 * θ / 100) := mul_nonneg h1 (by positivity)
  constructor <;> nlinarith
end BHB.MT

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.Main1_asymp_O (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ}
    (hM : MobiusHyp C₀) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ‖Taper78.BHB.Main1 w.h θ T - ((Taper78.BHB.c1 θ * w.kap1 * T * Real.log T ^ 2 / (2 * π) : ℝ) : ℂ)‖
        ≤ C * T * Real.log T := by
  obtain ⟨C₁, T₁, h1⟩ := Taper78.BHB.MT.Ik_asymp w hθ hθ1 hM
  obtain ⟨C₂, T₂, h2⟩ := sum_rho_le hθ hθ1
  obtain ⟨C₃, T₃, h3⟩ := Taper78.BHB.MT.sum_Wmain hθ hθ1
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
  rw [Taper78.BHB.MT.Main1_eq w θ hT0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  set κ := w.kap1 with hκ
  set ly := Real.log (ymol θ T) with hly
  set L := Real.log T with hLdef
  set I0 := L0 T ^ 2 / 2 + ly * L0 T * (63 / 100) with hI0

  have hA : ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Taper78.BHB.MT.Ik w θ T k
      = ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k))
        + κ * (T / (2 * π))
            * ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (mem_Krange.mp hk).1
    have hw := weight_mul_Xk T hk1
    have e1 : (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Taper78.BHB.MT.Ik w θ T k
        = (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k))
          + κ * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k) * ((μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Xk T k) := by
      ring
    rw [e1, hw]
    ring
  have hsplit : (∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Taper78.BHB.MT.Ik w θ T k)
        - Taper78.BHB.c1 θ * κ * T * L ^ 2 / (2 * π)
      = ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k))
        + κ * (T / (2 * π))
            * (∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k) - I0)
        + κ * (T / (2 * π)) * (I0 - Taper78.BHB.c1 θ * L ^ 2) := by
    rw [hA]
    ring
  rw [hsplit]

  have hB1 : |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
        * (Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k))|
      ≤ |C₁| * |C₂| * (T / (2 * π)) * L := by
    have hterm : ∀ k ∈ Krange θ T, |(μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
          * (Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k))|
        ≤ |C₁| * (T / (2 * π)) * ((μ k : ℝ) ^ 2 / φ k * rho θ T k) := by
      intro k hk
      have hk1 : 1 ≤ k := (mem_Krange.mp hk).1
      have hw := weight_mul_Xk T hk1
      have ha0 : 0 ≤ (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) := by positivity
      have hX : 0 ≤ Xk T k := (Xk_pos hT0 hk1).le
      have hρ : 0 ≤ rho θ T k := le_trans zero_le_one (one_le_rho hTone hk1)
      have hb := h1 T hT1 k hk
      have hb' : |Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k)|
          ≤ |C₁| * Xk T k * rho θ T k :=
        le_trans hb (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) hX) hρ)
      rw [abs_mul, abs_of_nonneg ha0]
      calc (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * |Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k)|
          ≤ (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * (|C₁| * Xk T k * rho θ T k) :=
            mul_le_mul_of_nonneg_left hb' ha0
        _ = |C₁| * rho θ T k * ((μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Xk T k) := by ring
        _ = |C₁| * (T / (2 * π)) * ((μ k : ℝ) ^ 2 / φ k * rho θ T k) := by
            rw [hw]
            ring
    have hsum := h2 T hT2
    have hC₁ : 0 ≤ |C₁| * (T / (2 * π)) := by positivity
    calc |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k))|
        ≤ ∑ k ∈ Krange θ T, |(μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k))| :=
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
        * (∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k) - I0)|
      ≤ |κ| * |C₃| * (T / (2 * π)) * L := by
    have hb := h3 T hT3
    have hb' : |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k) - I0|
        ≤ |C₃| * L := le_trans hb (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    rw [abs_mul, abs_mul, abs_of_nonneg hTπ]
    calc |κ| * (T / (2 * π))
          * |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k) - I0|
        ≤ |κ| * (T / (2 * π)) * (|C₃| * L) :=
          mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = |κ| * |C₃| * (T / (2 * π)) * L := by ring

  have hB3 : |κ * (T / (2 * π)) * (I0 - Taper78.BHB.c1 θ * L ^ 2)| ≤ |κ| * 8 * (T / (2 * π)) * L := by
    have hb := Taper78.BHB.MT.lead_diff hθ hθ1 hTe
    rw [abs_mul, abs_mul, abs_of_nonneg hTπ]
    calc |κ| * (T / (2 * π)) * |I0 - Taper78.BHB.c1 θ * L ^ 2|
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
#retaper BHB.Main1_asymp
end
end Src_Taper78FirstMain

section Src_ReflectedMoments

noncomputable section
open Filter ShortProbe ShortProbe.RealResidual ReflectedPrimeSquare

namespace ReflectedMoments

def shift : ℝ := 8*0.44238-centerU-0.59*centerY

theorem expand (a w u : ℂ) :
    MultiplicityProbe.sq (value a w+(u-(centerU:ℂ)-(0.59*centerY:ℝ))/8)=
      (1/64)*‖(106/25:ℂ)*w-u-(shift:ℂ)‖^2+0.398^2*‖a‖^2-
      (2*0.398*shift/8)*a.re+(2*0.398/8)*(a*(starRingEnd ℂ) ((106/25:ℂ)*w-u)).re := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp only [MultiplicityProbe.sq,value,shift,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
    Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.re_ofNat,Complex.im_ofNat,Complex.conj_re,
    Complex.conj_im,sub_zero]
  ring

end ReflectedMoments
end
end Src_ReflectedMoments

section Src_Taper78FirstMoment

noncomputable section
open Filter ShortProbe ShortProbe.RealResidual
#retaper BHB.Red.norm_deriv_mul_Bmol_le BHB.Red.summable_S1 BHB.Red.summable_S2

namespace ReflectedMoments

end ReflectedMoments
end
end Src_Taper78FirstMoment
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

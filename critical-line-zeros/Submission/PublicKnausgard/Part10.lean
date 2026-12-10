/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part9
import Lean
section Src_BHB_Arith_AssemblyAux2

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace BHB.Arith.Asm

theorem sum_geom_le_four {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 3 / 4) (J : ℕ) :
    ∑ j ∈ Finset.range J, x ^ j ≤ 4 := by
  have h1 := geom_sum_mul_neg x J
  have h2 : 0 ≤ ∑ j ∈ Finset.range J, x ^ j := Finset.sum_nonneg fun j _ => pow_nonneg hx0 j
  have h3 : 0 ≤ x ^ J := pow_nonneg hx0 J
  have h4 := mul_nonneg h2 (sub_nonneg.mpr hx)
  nlinarith

theorem inv_sqrt_mul_two_pow {Q₀ : ℝ} (hQ₀ : 0 ≤ Q₀) (j : ℕ) :
    1 / Real.sqrt (Q₀ * 2 ^ j) = 1 / Real.sqrt Q₀ * (1 / Real.sqrt 2) ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero, mul_one, mul_one]
  | succ j ih =>
    have e : Q₀ * 2 ^ (j + 1) = Q₀ * 2 ^ j * 2 := by ring
    rw [e, Real.sqrt_mul (by positivity), ← one_div_mul_one_div, ih, pow_succ]
    ring

theorem inv_sqrt_two_le : 1 / Real.sqrt 2 ≤ 3 / 4 := by
  have h : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem rpow_three_halves {x : ℝ} (hx : 0 < x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  have e : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [e, Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]

theorem rpow_neg_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 / 2 : ℝ)) = 1 / (x * Real.sqrt x) := by
  rw [Real.rpow_neg hx.le, rpow_three_halves hx, one_div]

theorem dyadic_sum_le (N : ℕ) {η M₁ M₂ δ : ℝ} (hη : 1 ≤ η) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hδ : 0 ≤ δ) (X : ℕ → ℝ) (hX : ∀ q, 0 ≤ X q)
    (hsmall : ∀ q : ℕ, 2 ≤ q → q ≤ N → (q : ℝ) ≤ η → X q ≤ M₁ * (q : ℝ) ^ 2)
    (hlarge : ∀ Q : ℕ, 1 ≤ Q → Q < N →
      ∑ q ∈ Finset.Ioc Q (2 * Q), X q ≤ M₂ * (Q + Q * Real.sqrt Q * δ)) :
    ∑ q ∈ Finset.Icc 2 N, X q / ((q : ℝ) * Real.sqrt q)
      ≤ M₁ * (η * Real.sqrt η)
        + M₂ * (6 / Real.sqrt η + ((Nat.log 2 N + 1 : ℕ) : ℝ) * δ) := by
  classical
  have hη0 : 0 ≤ η := by linarith
  have hsη : 0 < Real.sqrt η := Real.sqrt_pos.mpr (by linarith)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 N) (fun q : ℕ => (q : ℝ) ≤ η)]
  refine add_le_add ?_ ?_
  ·
    have hterm : ∀ q ∈ (Finset.Icc 2 N).filter (fun q : ℕ => (q : ℝ) ≤ η),
        X q / ((q : ℝ) * Real.sqrt q) ≤ M₁ * Real.sqrt η := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_Icc] at hq
      obtain ⟨⟨hq2, hqN⟩, hqη⟩ := hq
      have hq0 : (0 : ℝ) < q := by
        have : 0 < q := by omega
        exact_mod_cast this
      have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
      rw [div_le_iff₀ (mul_pos hq0 hsq)]
      have h1 := hsmall q hq2 hqN hqη
      have h2 : Real.sqrt q ≤ Real.sqrt η := Real.sqrt_le_sqrt hqη
      have h3 : (q : ℝ) ^ 2 = Real.sqrt q * ((q : ℝ) * Real.sqrt q) := by
        have h4 := Real.mul_self_sqrt hq0.le
        calc (q : ℝ) ^ 2 = (q : ℝ) * (Real.sqrt q * Real.sqrt q) := by rw [h4]; ring
          _ = Real.sqrt q * ((q : ℝ) * Real.sqrt q) := by ring
      calc X q ≤ M₁ * (q : ℝ) ^ 2 := h1
        _ = M₁ * Real.sqrt q * ((q : ℝ) * Real.sqrt q) := by rw [h3]; ring
        _ ≤ M₁ * Real.sqrt η * ((q : ℝ) * Real.sqrt q) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hM₁)
              (mul_nonneg hq0.le hsq.le)
    have hcard : (((Finset.Icc 2 N).filter (fun q : ℕ => (q : ℝ) ≤ η)).card : ℝ) ≤ η := by
      have hsub : (Finset.Icc 2 N).filter (fun q : ℕ => (q : ℝ) ≤ η) ⊆ Finset.Icc 1 ⌊η⌋₊ := by
        intro q hq
        rw [Finset.mem_filter, Finset.mem_Icc] at hq
        rw [Finset.mem_Icc]
        exact ⟨by omega, Nat.le_floor hq.2⟩
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      have h2 : ((⌊η⌋₊ : ℕ) : ℝ) ≤ η := Nat.floor_le hη0
      have h3 : ((Finset.Icc 2 N).filter (fun q : ℕ => (q : ℝ) ≤ η)).card ≤ ⌊η⌋₊ := by omega
      have h4 : (((Finset.Icc 2 N).filter (fun q : ℕ => (q : ℝ) ≤ η)).card : ℝ)
          ≤ (⌊η⌋₊ : ℝ) := by exact_mod_cast h3
      linarith
    calc ∑ q ∈ (Finset.Icc 2 N).filter (fun q : ℕ => (q : ℝ) ≤ η),
          X q / ((q : ℝ) * Real.sqrt q)
        ≤ ∑ _q ∈ (Finset.Icc 2 N).filter (fun q : ℕ => (q : ℝ) ≤ η), M₁ * Real.sqrt η :=
          Finset.sum_le_sum hterm
      _ = (((Finset.Icc 2 N).filter (fun q : ℕ => (q : ℝ) ≤ η)).card : ℝ)
            * (M₁ * Real.sqrt η) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ η * (M₁ * Real.sqrt η) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg hM₁ hsη.le)
      _ = M₁ * (η * Real.sqrt η) := by ring
  ·
    obtain ⟨Q₀, hQ₀def⟩ : ∃ Q₀ : ℕ, Q₀ = ⌊η⌋₊ := ⟨_, rfl⟩
    have hQ₀ : 1 ≤ Q₀ := by
      rw [hQ₀def]
      exact Nat.floor_pos.mpr hη
    have hQ₀r : (0 : ℝ) < Q₀ := by exact_mod_cast hQ₀
    have hηQ : η ≤ 2 * (Q₀ : ℝ) := by
      have h1 : η < (Q₀ : ℝ) + 1 := by
        rw [hQ₀def]
        exact Nat.lt_floor_add_one η
      have h2 : (1 : ℝ) ≤ Q₀ := by exact_mod_cast hQ₀
      linarith
    obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (Finset.Icc 2 N).filter (fun q : ℕ => ¬ (q : ℝ) ≤ η) :=
      ⟨_, rfl⟩
    rw [← hS]

    have hblock : ∀ q ∈ S, Q₀ * 2 ^ Nat.log 2 ((q - 1) / Q₀) < q
        ∧ q ≤ 2 * (Q₀ * 2 ^ Nat.log 2 ((q - 1) / Q₀)) ∧ q ≤ N := by
      intro q hq
      rw [hS, Finset.mem_filter, Finset.mem_Icc] at hq
      obtain ⟨⟨hq2, hqN⟩, hqη⟩ := hq
      have hlt : Q₀ < q := by
        rw [hQ₀def]
        exact (Nat.floor_lt hη0).mpr (not_le.mp hqη)
      obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (q - 1) / Q₀ := ⟨_, rfl⟩
      rw [← hm]
      have hm0 : m ≠ 0 := by
        rw [hm]
        exact (Nat.div_pos (by omega) hQ₀).ne'
      obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ Nat.log 2 m := ⟨_, rfl⟩
      rw [← hP]
      have h1 : P ≤ m := by
        rw [hP]
        exact Nat.pow_log_le_self 2 hm0
      have h2 : m < P * 2 := by
        rw [hP, ← pow_succ]
        exact Nat.lt_pow_succ_log_self (by norm_num) m
      have h3 : Q₀ * m ≤ q - 1 := by
        rw [hm]
        exact Nat.mul_div_le _ _
      have h4 : q - 1 < Q₀ * (m + 1) := by
        rw [hm]
        exact Nat.lt_mul_div_succ _ hQ₀
      have h5 : Q₀ * P ≤ Q₀ * m := Nat.mul_le_mul_left _ h1
      have h6 : Q₀ * (m + 1) ≤ Q₀ * (P * 2) := Nat.mul_le_mul_left _ (by omega)
      have h7 : Q₀ * (P * 2) = 2 * (Q₀ * P) := by ring
      refine ⟨by omega, by omega, hqN⟩
    have hmaps : ∀ q ∈ S, Nat.log 2 ((q - 1) / Q₀) ∈ Finset.range (Nat.log 2 N + 1) := by
      intro q hq
      have hqN := (hblock q hq).2.2
      rw [Finset.mem_range]
      have h1 : (q - 1) / Q₀ ≤ N := le_trans (Nat.div_le_self _ _) (by omega)
      exact Nat.lt_succ_of_le (Nat.log_mono_right h1)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ j ∈ Finset.range (Nat.log 2 N + 1),
        ∑ q ∈ S.filter (fun q => Nat.log 2 ((q - 1) / Q₀) = j), X q / ((q : ℝ) * Real.sqrt q)
          ≤ M₂ * (1 / Real.sqrt ((Q₀ : ℝ) * 2 ^ j) + δ) := by
      intro j _
      obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = Q₀ * 2 ^ j := ⟨_, rfl⟩
      have hQcast : (Q : ℝ) = (Q₀ : ℝ) * 2 ^ j := by
        rw [hQ]
        push_cast
        ring
      rw [← hQcast]
      have hQ1 : 1 ≤ Q := by
        rw [hQ]
        exact Nat.mul_pos hQ₀ (by positivity)
      have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ1
      have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQr
      have hbnn : 0 ≤ M₂ * (1 / Real.sqrt Q + δ) :=
        mul_nonneg hM₂ (add_nonneg (by positivity) hδ)
      rcases Finset.eq_empty_or_nonempty
        (S.filter (fun q => Nat.log 2 ((q - 1) / Q₀) = j)) with hemp | ⟨q₀, hq₀⟩
      · rw [hemp, Finset.sum_empty]
        exact hbnn
      · rw [Finset.mem_filter] at hq₀
        obtain ⟨hq₀S, hq₀j⟩ := hq₀
        have hb := hblock q₀ hq₀S
        rw [hq₀j, ← hQ] at hb
        have hQN : Q < N := lt_of_lt_of_le hb.1 hb.2.2
        have hL := hlarge Q hQ1 hQN
        have hsub : S.filter (fun q => Nat.log 2 ((q - 1) / Q₀) = j) ⊆ Finset.Ioc Q (2 * Q) := by
          intro q hq
          rw [Finset.mem_filter] at hq
          have hb' := hblock q hq.1
          rw [hq.2, ← hQ] at hb'
          exact Finset.mem_Ioc.mpr ⟨hb'.1, hb'.2.1⟩
        have hterm : ∀ q ∈ S.filter (fun q => Nat.log 2 ((q - 1) / Q₀) = j),
            X q / ((q : ℝ) * Real.sqrt q) ≤ X q / ((Q : ℝ) * Real.sqrt Q) := by
          intro q hq
          have hmem := Finset.mem_Ioc.mp (hsub hq)
          have hQq : (Q : ℝ) ≤ q := by exact_mod_cast hmem.1.le
          apply div_le_div_of_nonneg_left (hX q) (mul_pos hQr hsQ)
          exact mul_le_mul hQq (Real.sqrt_le_sqrt hQq) hsQ.le (le_trans hQr.le hQq)
        calc ∑ q ∈ S.filter (fun q => Nat.log 2 ((q - 1) / Q₀) = j),
              X q / ((q : ℝ) * Real.sqrt q)
            ≤ ∑ q ∈ S.filter (fun q => Nat.log 2 ((q - 1) / Q₀) = j),
                X q / ((Q : ℝ) * Real.sqrt Q) := Finset.sum_le_sum hterm
          _ ≤ ∑ q ∈ Finset.Ioc Q (2 * Q), X q / ((Q : ℝ) * Real.sqrt Q) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun q _ _ => div_nonneg (hX q) (mul_nonneg hQr.le hsQ.le))
          _ = (∑ q ∈ Finset.Ioc Q (2 * Q), X q) / ((Q : ℝ) * Real.sqrt Q) :=
              (Finset.sum_div _ _ _).symm
          _ ≤ M₂ * (Q + Q * Real.sqrt Q * δ) / ((Q : ℝ) * Real.sqrt Q) :=
              div_le_div_of_nonneg_right hL (mul_nonneg hQr.le hsQ.le)
          _ = M₂ * (1 / Real.sqrt Q + δ) := by
              field_simp
    have hgeom : ∑ j ∈ Finset.range (Nat.log 2 N + 1), 1 / Real.sqrt ((Q₀ : ℝ) * 2 ^ j)
        ≤ 6 / Real.sqrt η := by
      have hsQ₀ : 0 < Real.sqrt Q₀ := Real.sqrt_pos.mpr hQ₀r
      have h1 : ∑ j ∈ Finset.range (Nat.log 2 N + 1), 1 / Real.sqrt ((Q₀ : ℝ) * 2 ^ j)
          = 1 / Real.sqrt Q₀ * ∑ j ∈ Finset.range (Nat.log 2 N + 1), (1 / Real.sqrt 2) ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => inv_sqrt_mul_two_pow hQ₀r.le j
      have h2 := sum_geom_le_four (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) inv_sqrt_two_le
        (Nat.log 2 N + 1)
      have h3 : Real.sqrt η ≤ 3 / 2 * Real.sqrt Q₀ := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have h4 : (3 / 2 * Real.sqrt Q₀) ^ 2 = 9 / 4 * (Q₀ : ℝ) := by
          rw [mul_pow, Real.sq_sqrt hQ₀r.le]
          norm_num
        rw [h4]
        linarith
      have h5 : 1 / Real.sqrt Q₀ ≤ 3 / 2 / Real.sqrt η := by
        rw [div_le_div_iff₀ hsQ₀ hsη]
        linarith
      rw [h1]
      calc 1 / Real.sqrt Q₀ * ∑ j ∈ Finset.range (Nat.log 2 N + 1), (1 / Real.sqrt 2) ^ j
          ≤ 3 / 2 / Real.sqrt η * 4 :=
            mul_le_mul h5 h2 (Finset.sum_nonneg fun j _ => by positivity) (by positivity)
        _ = 6 / Real.sqrt η := by ring
    calc ∑ j ∈ Finset.range (Nat.log 2 N + 1),
          ∑ q ∈ S.filter (fun q => Nat.log 2 ((q - 1) / Q₀) = j), X q / ((q : ℝ) * Real.sqrt q)
        ≤ ∑ j ∈ Finset.range (Nat.log 2 N + 1),
            M₂ * (1 / Real.sqrt ((Q₀ : ℝ) * 2 ^ j) + δ) := Finset.sum_le_sum hfiber
      _ = M₂ * (∑ j ∈ Finset.range (Nat.log 2 N + 1), 1 / Real.sqrt ((Q₀ : ℝ) * 2 ^ j)
            + ((Nat.log 2 N + 1 : ℕ) : ℝ) * δ) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
      _ ≤ M₂ * (6 / Real.sqrt η + ((Nat.log 2 N + 1 : ℕ) : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left (by linarith) hM₂

open scoped Classical in

def Xq (H : ℝ → ℝ) (b : ℕ → ℝ) (r : ℕ) (T : ℝ) (q : ℕ) : ℝ :=
  ((q : ℝ) / (Nat.totient q : ℝ)) *
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
      ‖TW0 H b (2 * π / (q * r * T)) ψ‖

theorem Xq_nonneg (H : ℝ → ℝ) (b : ℕ → ℝ) (r : ℕ) (T : ℝ) (q : ℕ) : 0 ≤ Xq H b r T q :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem P0_eq_sum_Xq (H : ℝ → ℝ) (b : ℕ → ℝ) (r : ℕ) (T : ℝ) (Q : ℕ) :
    P0 H b r T Q = ∑ q ∈ Finset.Ioc Q (2 * Q), Xq H b r T q := rfl

theorem wt_nonneg (g r : ℕ) : 0 ≤ wt g r :=
  mul_nonneg (pow_nonneg (dtau_nonneg 2 g) 16) (pow_nonneg (dtau_nonneg 2 r) 8)

theorem inner_q_sum_le {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) {T : ℝ}
    (hT : Real.exp 2 ≤ T) (a : ℕ → ℝ) {A K₁ K₂ : ℝ} (hA : 1 ≤ A) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hSC : SCU θ H T A a K₁) (hLC : LCU θ H T a K₂) {g r : ℕ} (hg : 1 ≤ g) (hr : 1 ≤ r) :
    ∑ q ∈ Finset.Icc 2 (⌊T ^ θ⌋₊ / (g * r)),
        Xq H (rd a g r) r T q / ((q : ℝ) * Real.sqrt q)
      ≤ 6 * (wt g r * (r * T)) * (K₁ * Real.log T ^ (2 * A)
          + K₂ * (Real.log T ^ (-(A / 2)) + T ^ (-eps θ) * Real.log T)) := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 2) hT
  have hL2 : 2 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hT
  have hL1 : 1 ≤ Real.log T := by linarith
  have hL0 : 0 ≤ Real.log T := by linarith
  have hLpos : 0 < Real.log T := by linarith
  have hT1 : 1 ≤ T := by
    have := Real.add_one_le_exp (2 : ℝ)
    linarith
  have hA0 : 0 ≤ A := by linarith
  have hη : 1 ≤ Real.log T ^ A := Real.one_le_rpow hL1 hA0
  have hw : 0 ≤ wt g r := wt_nonneg g r
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hrT : 0 ≤ (r : ℝ) * T := by positivity
  have hW : 0 ≤ wt g r * ((r : ℝ) * T) := mul_nonneg hw hrT
  have hδ : 0 ≤ T ^ (-eps θ) := Real.rpow_nonneg hT0.le _
  have hgr : 0 < g * r := Nat.mul_pos hg hr

  have hN : ∀ q : ℕ, q ≤ ⌊T ^ θ⌋₊ / (g * r) → ((g * r * q : ℕ) : ℝ) ≤ T ^ θ := by
    intro q hq
    have h1 : q * (g * r) ≤ ⌊T ^ θ⌋₊ := (Nat.le_div_iff_mul_le hgr).mp hq
    have h2 : g * r * q ≤ ⌊T ^ θ⌋₊ := by rw [mul_comm]; exact h1
    have h3 : ((g * r * q : ℕ) : ℝ) ≤ (⌊T ^ θ⌋₊ : ℝ) := by exact_mod_cast h2
    exact le_trans h3 (Nat.floor_le (Real.rpow_nonneg hT0.le θ))

  have hsmall : ∀ q : ℕ, 2 ≤ q → q ≤ ⌊T ^ θ⌋₊ / (g * r) → (q : ℝ) ≤ Real.log T ^ A →
      Xq H (rd a g r) r T q ≤ K₁ * (wt g r * ((r : ℝ) * T)) * (q : ℝ) ^ 2 := by
    classical
    intro q hq2 hqN hqη
    have hq0 : (0 : ℝ) < q := by
      have : 0 < q := by omega
      exact_mod_cast this
    have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := by
      have : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
      exact_mod_cast this
    have hM : 0 ≤ K₁ * wt g r * ((q : ℝ) * r * T) := by positivity
    have h1 : ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun ψ => ψ.IsPrimitive), ‖TW0 H (rd a g r) (2 * π / (q * r * T)) ψ‖
        ≤ (Nat.totient q : ℝ) * (K₁ * wt g r * ((q : ℝ) * r * T)) := by
      have h2 : ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun ψ => ψ.IsPrimitive), ‖TW0 H (rd a g r) (2 * π / (q * r * T)) ψ‖
          ≤ ∑ _ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun ψ => ψ.IsPrimitive), K₁ * wt g r * ((q : ℝ) * r * T) := by
        refine Finset.sum_le_sum fun ψ hψ => ?_
        rw [Finset.mem_filter] at hψ
        exact hSC g r q ψ hg hr hq2 hqη (hN q hqN) hψ.2
      refine h2.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_primitive_le q (by omega)) hM
    unfold Xq
    calc ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun ψ => ψ.IsPrimitive), ‖TW0 H (rd a g r) (2 * π / (q * r * T)) ψ‖
        ≤ ((q : ℝ) / (Nat.totient q : ℝ)) *
            ((Nat.totient q : ℝ) * (K₁ * wt g r * ((q : ℝ) * r * T))) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hq0.le hφ.le)
      _ = K₁ * (wt g r * ((r : ℝ) * T)) * (q : ℝ) ^ 2 := by
          field_simp

  have hlarge : ∀ Q : ℕ, 1 ≤ Q → Q < ⌊T ^ θ⌋₊ / (g * r) →
      ∑ q ∈ Finset.Ioc Q (2 * Q), Xq H (rd a g r) r T q
        ≤ K₂ * (wt g r * ((r : ℝ) * T)) * (Q + Q * Real.sqrt Q * T ^ (-eps θ)) := by
    intro Q hQ1 hQN
    have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ1
    have h1 := hLC g r Q hg hr hQ1 (hN Q hQN.le)
    rw [P0_eq_sum_Xq, rpow_three_halves hQ0] at h1
    refine h1.trans (le_of_eq ?_)
    ring
  have hmain := dyadic_sum_le (⌊T ^ θ⌋₊ / (g * r)) hη (mul_nonneg hK₁ hW) (mul_nonneg hK₂ hW) hδ
    (Xq H (rd a g r) r T) (Xq_nonneg H (rd a g r) r T) hsmall hlarge
  refine hmain.trans ?_

  have hsqrt : Real.sqrt (Real.log T ^ A) = Real.log T ^ (A / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0]
    congr 1
    ring
  have h32 : Real.log T ^ A * Real.sqrt (Real.log T ^ A) ≤ Real.log T ^ (2 * A) := by
    rw [hsqrt, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hinv : 6 / Real.sqrt (Real.log T ^ A) = 6 * Real.log T ^ (-(A / 2)) := by
    rw [hsqrt, Real.rpow_neg hL0, div_eq_mul_inv]

  have hJ : (((Nat.log 2 (⌊T ^ θ⌋₊ / (g * r)) + 1 : ℕ)) : ℝ) ≤ 2 * Real.log T := by
    have h1 : ((Nat.log 2 (⌊T ^ θ⌋₊ / (g * r)) : ℕ) : ℝ) ≤ Real.log T := by
      rcases Nat.eq_zero_or_pos (⌊T ^ θ⌋₊ / (g * r)) with h0 | hpos
      · rw [h0, Nat.log_zero_right]
        simpa using hL0
      · have h2 : 2 ^ Nat.log 2 (⌊T ^ θ⌋₊ / (g * r)) ≤ ⌊T ^ θ⌋₊ / (g * r) :=
          Nat.pow_log_le_self 2 hpos.ne'
        have h3 : ⌊T ^ θ⌋₊ / (g * r) ≤ ⌊T ^ θ⌋₊ := Nat.div_le_self _ _
        have h4 : ((2 ^ Nat.log 2 (⌊T ^ θ⌋₊ / (g * r)) : ℕ) : ℝ) ≤ (⌊T ^ θ⌋₊ : ℝ) := by
          exact_mod_cast le_trans h2 h3
        have h5 : (2 : ℝ) ^ Nat.log 2 (⌊T ^ θ⌋₊ / (g * r)) ≤ T ^ θ := by
          have h6 := le_trans h4 (Nat.floor_le (Real.rpow_nonneg hT0.le θ))
          push_cast at h6
          exact h6
        have h7 := Real.log_le_log (by positivity) h5
        rw [Real.log_pow, Real.log_rpow hT0] at h7
        have h8 : θ * Real.log T ≤ 1 / 2 * Real.log T :=
          mul_le_mul_of_nonneg_right hθ'.le hL0
        have h9 := Real.log_two_gt_d9
        have h10 : (0 : ℝ) ≤ (Nat.log 2 (⌊T ^ θ⌋₊ / (g * r)) : ℕ) := Nat.cast_nonneg _
        nlinarith
    push_cast
    linarith
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Real.log T ^ (2 * A) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.log T ^ (-(A / 2)) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; exact Real.rpow_nonneg hL0 _
  have hR0 : 0 ≤ R := by rw [hR]; exact Real.rpow_nonneg hL0 _
  rw [hinv, ← hP, ← hR]
  rw [← hP] at h32
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = wt g r * ((r : ℝ) * T) := ⟨_, rfl⟩
  rw [← hWdef] at hW ⊢
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = T ^ (-eps θ) := ⟨_, rfl⟩
  rw [← hδdef] at hδ ⊢
  have e1 : K₁ * W * (Real.log T ^ A * Real.sqrt (Real.log T ^ A)) ≤ K₁ * W * P :=
    mul_le_mul_of_nonneg_left h32 (mul_nonneg hK₁ hW)
  have e2 : ((Nat.log 2 (⌊T ^ θ⌋₊ / (g * r)) + 1 : ℕ) : ℝ) * δ ≤ 2 * Real.log T * δ :=
    mul_le_mul_of_nonneg_right hJ hδ
  have e3 : K₂ * W * (6 * R + ((Nat.log 2 (⌊T ^ θ⌋₊ / (g * r)) + 1 : ℕ) : ℝ) * δ)
      ≤ K₂ * W * (6 * R + 2 * Real.log T * δ) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK₂ hW)
  have e4 : 0 ≤ K₁ * W * P := mul_nonneg (mul_nonneg hK₁ hW) hP0
  have e5 : 0 ≤ K₂ * W * (Real.log T * δ) :=
    mul_nonneg (mul_nonneg hK₂ hW) (mul_nonneg hL0 hδ)
  calc K₁ * W * (Real.log T ^ A * Real.sqrt (Real.log T ^ A))
        + K₂ * W * (6 * R + ((Nat.log 2 (⌊T ^ θ⌋₊ / (g * r)) + 1 : ℕ) : ℝ) * δ)
      ≤ K₁ * W * P + K₂ * W * (6 * R + 2 * Real.log T * δ) := add_le_add e1 e3
    _ ≤ 6 * W * (K₁ * P + K₂ * (R + δ * Real.log T)) := by
        have e6 : 6 * W * (K₁ * P + K₂ * (R + δ * Real.log T))
            - (K₁ * W * P + K₂ * W * (6 * R + 2 * Real.log T * δ))
            = 5 * (K₁ * W * P) + 4 * (K₂ * W * (Real.log T * δ)) := by ring
        linarith

theorem DevSum_le_aux (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) {s : ℤ}
    (hs : s = 1 ∨ s = -1) (e₁ e₂ : ℕ)
    (he₁ : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, dtau 2 n ^ 16 / n ≤ (1 + Real.log N) ^ e₁)
    (he₂ : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, dtau 2 n ^ 9 / n ≤ (1 + Real.log N) ^ e₂)
    {T : ℝ} (hT : Real.exp 2 ≤ T) (a : ℕ → ℝ) {s₀ : ℕ} {B A K₁ K₂ : ℝ} (ha : DB s₀ B a)
    (hA : 1 ≤ A) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hSC : SCU θ (hside w.h s) T A a K₁)
    (hLC : LCU θ (hside w.h s) T a K₂) :
    DevSum w.h θ T a s ≤ 6 * T * (Real.log T ^ e₁ * Real.log T ^ e₂) *
      (K₁ * Real.log T ^ (2 * A)
        + K₂ * (Real.log T ^ (-(A / 2)) + T ^ (-eps θ) * Real.log T)) := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 2) hT
  have hL2 : 2 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hT
  have hL0 : 0 ≤ Real.log T := by linarith
  have hT1 : 1 ≤ T := by
    have := Real.add_one_le_exp (2 : ℝ)
    linarith
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = K₁ * Real.log T ^ (2 * A)
      + K₂ * (Real.log T ^ (-(A / 2)) + T ^ (-eps θ) * Real.log T) := ⟨_, rfl⟩
  have hU0 : 0 ≤ U := by
    rw [hU]
    have h1 : 0 ≤ Real.log T ^ (2 * A) := Real.rpow_nonneg hL0 _
    have h2 : 0 ≤ Real.log T ^ (-(A / 2)) := Real.rpow_nonneg hL0 _
    have h3 : 0 ≤ T ^ (-eps θ) := Real.rpow_nonneg hT0.le _
    positivity
  rw [← hU]
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = ⌊T ^ θ⌋₊ := ⟨_, rfl⟩
  have h0 : DevSum w.h θ T a s ≤ ∑ g ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, ∑ r ∈ Finset.Icc 1 ⌊T ^ θ⌋₊,
      (1 / ((g : ℝ) * r * (Nat.totient r : ℝ))) *
        ∑ q ∈ Finset.Icc 2 (⌊T ^ θ⌋₊ / (g * r)), (q : ℝ) ^ (-(3 / 2 : ℝ)) *
          Xq (hside w.h s) (rd a g r) r T q := DevSum_le_triple w ha (θ := θ) hT1 hs
  rw [← hY] at h0
  refine h0.trans ?_

  have hterm : ∀ g ∈ Finset.Icc 1 Y, ∀ r ∈ Finset.Icc 1 Y,
      (1 / ((g : ℝ) * r * (Nat.totient r : ℝ))) *
        ∑ q ∈ Finset.Icc 2 (Y / (g * r)), (q : ℝ) ^ (-(3 / 2 : ℝ)) *
          Xq (hside w.h s) (rd a g r) r T q
        ≤ (dtau 2 g ^ 16 / g) * ((dtau 2 r ^ 9 / r) * (6 * T * U)) := by
    intro g hg r hr
    rw [Finset.mem_Icc] at hg hr
    have hg0 : (0 : ℝ) < g := by exact_mod_cast hg.1
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.1
    have hφ : (0 : ℝ) < (Nat.totient r : ℝ) := by
      have : 0 < Nat.totient r := Nat.totient_pos.mpr hr.1
      exact_mod_cast this
    have h1 : ∑ q ∈ Finset.Icc 2 (Y / (g * r)), (q : ℝ) ^ (-(3 / 2 : ℝ)) *
          Xq (hside w.h s) (rd a g r) r T q
        = ∑ q ∈ Finset.Icc 2 (Y / (g * r)),
            Xq (hside w.h s) (rd a g r) r T q / ((q : ℝ) * Real.sqrt q) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_Icc] at hq
      have hq0 : (0 : ℝ) < q := by
        have : 0 < q := by omega
        exact_mod_cast this
      rw [rpow_neg_three_halves hq0]
      ring
    have h2 := inner_q_sum_le hθ hθ' (hside w.h s) hT a hA hK₁ hK₂ hSC hLC hg.1 hr.1
    rw [← hU, ← hY] at h2
    rw [h1]
    have h3 : r / (Nat.totient r : ℝ) ≤ dtau 2 r := div_totient_le hr.1
    have h4 : 0 ≤ dtau 2 g ^ 16 := pow_nonneg (dtau_nonneg 2 g) 16
    have h5 : 0 ≤ dtau 2 r ^ 8 := pow_nonneg (dtau_nonneg 2 r) 8
    have h6 : dtau 2 r ^ 8 / (Nat.totient r : ℝ) ≤ dtau 2 r ^ 9 / r := by
      rw [div_le_div_iff₀ hφ hr0]
      rw [div_le_iff₀ hφ] at h3
      calc dtau 2 r ^ 8 * (r : ℝ) ≤ dtau 2 r ^ 8 * (dtau 2 r * (Nat.totient r : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 h5
        _ = dtau 2 r ^ 9 * (Nat.totient r : ℝ) := by ring
    calc (1 / ((g : ℝ) * r * (Nat.totient r : ℝ))) *
          ∑ q ∈ Finset.Icc 2 (Y / (g * r)),
            Xq (hside w.h s) (rd a g r) r T q / ((q : ℝ) * Real.sqrt q)
        ≤ (1 / ((g : ℝ) * r * (Nat.totient r : ℝ))) * (6 * (wt g r * (r * T)) * U) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (dtau 2 g ^ 16 / g) * ((dtau 2 r ^ 8 / (Nat.totient r : ℝ)) * (6 * T * U)) := by
          unfold wt
          field_simp
      _ ≤ (dtau 2 g ^ 16 / g) * ((dtau 2 r ^ 9 / r) * (6 * T * U)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h6 (by positivity)) (div_nonneg h4 hg0.le)

  have hlogY : 1 + Real.log (Y : ℝ) ≤ Real.log T := by
    rcases Nat.eq_zero_or_pos Y with h0' | hpos
    · rw [h0']
      simp only [Nat.cast_zero, Real.log_zero, add_zero]
      linarith
    · have hYr : (0 : ℝ) < Y := by exact_mod_cast hpos
      have h1 : (Y : ℝ) ≤ T ^ θ := by
        rw [hY]
        exact Nat.floor_le (Real.rpow_nonneg hT0.le θ)
      have h2 := Real.log_le_log hYr h1
      rw [Real.log_rpow hT0] at h2
      have h3 : θ * Real.log T ≤ 1 / 2 * Real.log T := mul_le_mul_of_nonneg_right hθ'.le hL0
      linarith
  have hlogY0 : 0 ≤ 1 + Real.log (Y : ℝ) := by
    have := Real.log_natCast_nonneg Y
    linarith
  have hS1 : ∑ g ∈ Finset.Icc 1 Y, dtau 2 g ^ 16 / g ≤ Real.log T ^ e₁ :=
    (he₁ Y).trans (pow_le_pow_left₀ hlogY0 hlogY e₁)
  have hS2 : ∑ r ∈ Finset.Icc 1 Y, dtau 2 r ^ 9 / r ≤ Real.log T ^ e₂ :=
    (he₂ Y).trans (pow_le_pow_left₀ hlogY0 hlogY e₂)
  have hS1nn : 0 ≤ ∑ g ∈ Finset.Icc 1 Y, dtau 2 g ^ 16 / g :=
    Finset.sum_nonneg fun g _ => div_nonneg (pow_nonneg (dtau_nonneg 2 g) 16) (Nat.cast_nonneg g)
  have hS2nn : 0 ≤ ∑ r ∈ Finset.Icc 1 Y, dtau 2 r ^ 9 / r :=
    Finset.sum_nonneg fun r _ => div_nonneg (pow_nonneg (dtau_nonneg 2 r) 9) (Nat.cast_nonneg r)
  have h6TU : 0 ≤ 6 * T * U := by positivity
  calc ∑ g ∈ Finset.Icc 1 Y, ∑ r ∈ Finset.Icc 1 Y,
        (1 / ((g : ℝ) * r * (Nat.totient r : ℝ))) *
          ∑ q ∈ Finset.Icc 2 (Y / (g * r)), (q : ℝ) ^ (-(3 / 2 : ℝ)) *
            Xq (hside w.h s) (rd a g r) r T q
      ≤ ∑ g ∈ Finset.Icc 1 Y, ∑ r ∈ Finset.Icc 1 Y,
          (dtau 2 g ^ 16 / g) * ((dtau 2 r ^ 9 / r) * (6 * T * U)) :=
        Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun r hr => hterm g hg r hr
    _ = (∑ g ∈ Finset.Icc 1 Y, dtau 2 g ^ 16 / g) *
          ((∑ r ∈ Finset.Icc 1 Y, dtau 2 r ^ 9 / r) * (6 * T * U)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.mul_sum, Finset.sum_mul]
    _ ≤ Real.log T ^ e₁ * (Real.log T ^ e₂ * (6 * T * U)) :=
        mul_le_mul hS1 (mul_le_mul_of_nonneg_right hS2 h6TU)
          (mul_nonneg hS2nn h6TU) (pow_nonneg hL0 e₁)
    _ = 6 * T * (Real.log T ^ e₁ * Real.log T ^ e₂) * U := by ring

end BHB.Arith.Asm
end
end Src_BHB_Arith_AssemblyAux2

section Src_BHB_Arith_Assembly

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace BHB.Arith

theorem DevSum_nonneg (h : ℝ → ℝ) (θ T : ℝ) (a : ℕ → ℝ) (s : ℤ) : 0 ≤ DevSum h θ T a s := by
  unfold DevSum
  exact Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (norm_nonneg _)

theorem DB_delta : DB 1 1 delta := by
  intro n
  unfold delta
  by_cases hn : n = 1
  · subst hn
    simp [dtau]
  · rw [if_neg hn, abs_zero]
    have h1 : 0 ≤ dtau 1 n := by
      unfold dtau
      exact Finset.sum_nonneg fun d _ => by unfold dtau; split_ifs <;> norm_num
    have h2 : 0 ≤ 1 + Real.log n := by
      have := Real.log_natCast_nonneg n
      linarith
    positivity

theorem SuppLe_delta {X : ℝ} (hX : 1 ≤ X) : SuppLe X delta := by
  intro n hn
  unfold delta
  rw [if_neg]
  rintro rfl
  norm_num at hn
  linarith

theorem DB_bT (θ : ℝ) {T : ℝ} (hT : 3 ≤ T) : DB 1 1 (bT θ T) := by
  have _ := hT
  exact Asm.DB_bT_aux θ T

theorem DB_bTlog (θ : ℝ) {T : ℝ} (hT : 3 ≤ T) : DB 1 1 (bTlog θ T) := by
  have _ := hT
  exact Asm.DB_bTlog_aux θ T

theorem SuppLe_bT (θ T : ℝ) : SuppLe (T ^ θ) (bT θ T) := by
  intro n hn
  unfold bT
  rw [if_neg]
  intro hmem
  unfold Krange at hmem
  rw [Finset.mem_Icc] at hmem
  have h1 : (n : ℝ) ≤ ymol θ T := by
    have h2 : (n : ℝ) ≤ (⌊ymol θ T⌋₊ : ℝ) := by exact_mod_cast hmem.2
    have h3 : 0 ≤ ymol θ T := by
      by_contra hneg
      push_neg at hneg
      have : ⌊ymol θ T⌋₊ = 0 := Nat.floor_of_nonpos hneg.le
      omega
    exact le_trans h2 (Nat.floor_le h3)
  unfold ymol at h1
  linarith

theorem SuppLe_bTlog (θ T : ℝ) : SuppLe (T ^ θ) (bTlog θ T) := by
  intro n hn
  unfold bTlog
  rw [SuppLe_bT θ T n hn, zero_mul]

theorem norm_Lin1_sub_Main1_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) {T : ℝ}
    (hT : 3 ≤ T) :
    ‖Lin1 w.h θ T - Main1 w.h θ T‖
      ≤ ∑ s ∈ ({1, -1} : Finset ℤ),
          (DevSum w.h θ T (seqA delta [0] 1) s
            + Real.log T * DevSum w.h θ T (seqA delta [0] 0) s) := by
  have hT1 : 1 ≤ T := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  have hdiff : Lin1 w.h θ T - Main1 w.h θ T
      = ∑ k ∈ Krange θ T, ((bcoef θ T k / k : ℝ) : ℂ) *
          (∑' m : ℕ, (acoef k m : ℂ) * wtwo w.h T ((m : ℝ) / k)
            - ∑' m : ℕ, (acoef k m : ℂ) * wmean w.h T ((m : ℝ) / k) (rmean k m)) := by
    unfold Lin1 Main1
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => (mul_sub _ _ _).symm
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun k hk => Asm.norm_inner_Lin1_le w hT1 hθ1 hk).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold DevSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem norm_PrimeLin_sub_MainP_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) {T : ℝ}
    (hT : 3 ≤ T) :
    ‖PrimeLin w.h θ T - MainP w.h θ T‖
      ≤ 2 * ∑ s ∈ ({1, -1} : Finset ℤ),
          (DevSum w.h θ T (seqA (bT θ T) [0, 2] 0) s + DevSum w.h θ T (seqA (bT θ T) [0, 1] 1) s
            + DevSum w.h θ T (seqA (bTlog θ T) [0, 1] 0) s
            + Real.log T * DevSum w.h θ T (seqA (bT θ T) [0, 1] 0) s) := by
  have hT1 : 1 ≤ T := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  have hdiff : PrimeLin w.h θ T - MainP w.h θ T
      = -2 * ∑ k₂ ∈ Krange θ T, ∑ k₁ ∈ Krange θ T,
          ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) *
            (∑' M : ℕ, (Acoef k₁ k₂ M : ℂ) * wtwo w.h T ((M : ℝ) * k₁ / k₂)
              - ∑' M : ℕ, (Acoef k₁ k₂ M : ℂ) *
                  wmean w.h T ((M : ℝ) * k₁ / k₂) (rmean k₂ (M * k₁))) := by
    unfold PrimeLin MainP
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun k₁ _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k₂ _ => (mul_sub _ _ _).symm
  have h2 : ‖(-2 : ℂ)‖ = 2 := by
    rw [norm_neg]
    exact Complex.norm_ofNat 2
  rw [hdiff, norm_mul, h2]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun k₂ hk₂ => Asm.norm_inner_PrimeLin_le w hT1 hθ1 hk₂).trans
    (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold DevSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem DB_seqA {F : ℕ → ℝ} (hF : DB 1 1 F) {is : List ℕ} (his : is.length ≤ 2)
    (his' : ∀ i ∈ is, i ≤ 2) {j : ℕ} (hj : j ≤ 1) : DB 7 1 (seqA F is j) :=
  Asm.DB_seqA_aux hF his his' hj

theorem eventually_rpow_neg_mul_log_pow_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ T₀ : ℝ, 3 ≤ T₀ ∧ ∀ T ≥ T₀, T ^ (-ε) * Real.log T ^ n ≤ 1 := by
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) hε).bound (c := 1) one_pos
  rw [Filter.eventually_atTop] at h
  obtain ⟨T₁, hT₁⟩ := h
  refine ⟨max 3 T₁, le_max_left _ _, fun T hT => ?_⟩
  have hT3 : 3 ≤ T := le_trans (le_max_left _ _) hT
  have hT0 : 0 < T := by linarith
  have h1 := hT₁ T (le_trans (le_max_right _ _) hT)
  have hL : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_natCast,
    abs_of_nonneg (pow_nonneg hL n), abs_of_nonneg (Real.rpow_nonneg hT0.le ε)] at h1
  rw [Real.rpow_neg hT0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hT0 ε), mul_one]
  exact h1

theorem DevSum_le_of_SCU_LCU (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) {s : ℤ}
    (hs : s = 1 ∨ s = -1) :
    ∃ (C₀ T₀ : ℝ) (c₁ : ℕ), 0 < C₀ ∧ ∀ T ≥ T₀, ∀ (a : ℕ → ℝ) (s₀ : ℕ) (B A K₁ K₂ : ℝ),
      DB s₀ B a → 1 ≤ A → 0 ≤ K₁ → 0 ≤ K₂ → SCU θ (hside w.h s) T A a K₁ →
      LCU θ (hside w.h s) T a K₂ →
      DevSum w.h θ T a s ≤ C₀ * T * Real.log T ^ c₁ *
        (K₁ * Real.log T ^ (2 * A)
          + K₂ * (Real.log T ^ (-(A / 2)) + T ^ (-eps θ) * Real.log T)) := by
  refine ⟨6, Real.exp 2, 2 ^ 16 + 2 ^ 9, by norm_num,
    fun T hT a s₀ B A K₁ K₂ ha hA hK₁ hK₂ hSC hLC => ?_⟩
  have h := Asm.DevSum_le_aux w hθ hθ' hs (2 ^ 16) (2 ^ 9) (fun N => sum_dtau_pow_div_le 2 16 N)
    (fun N => sum_dtau_pow_div_le 2 9 N) hT a ha hA hK₁ hK₂ hSC hLC
  rw [← pow_add] at h
  exact h

theorem DevSum_seqA_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∀ (F : ℕ → ℝ) (is : List ℕ) (j : ℕ) (s : ℤ),
      DB 1 1 F → SuppLe (T ^ θ) F → is.length ≤ 2 → (∀ i ∈ is, i ≤ 2) → j ≤ 1 →
      (s = 1 ∨ s = -1) → DevSum w.h θ T (seqA F is j) s ≤ C * T / Real.log T := by

  have key : ∀ s : ℤ, s = 1 ∨ s = -1 → ∃ C T₀ : ℝ, 3 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ (F : ℕ → ℝ)
      (is : List ℕ) (j : ℕ), DB 1 1 F → SuppLe (T ^ θ) F → is.length ≤ 2 → (∀ i ∈ is, i ≤ 2) →
      j ≤ 1 → DevSum w.h θ T (seqA F is j) s ≤ C * T / Real.log T := by
    intro s hs
    have hH := adm_hside w hs
    obtain ⟨C₀, T₀, c₁, hC₀, h5⟩ := DevSum_le_of_SCU_LCU w hθ hθ' hs
    obtain ⟨CL, TL, c, hCL, hLC⟩ := LCU_seqA hθ hθ' (hside w.h s) hH
    obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 2 * ((c₁ : ℝ) + c + 2) := ⟨_, rfl⟩
    have hc₁0 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have hA1 : 1 ≤ A := by
      rw [hAdef]
      linarith
    obtain ⟨B', hB'def⟩ : ∃ B' : ℝ, B' = 2 * A + c₁ + 1 := ⟨_, rfl⟩
    have hB'0 : 0 < B' := by
      rw [hB'def]
      linarith
    obtain ⟨CS, TS, hCS, hSC⟩ := SCU_seqA hθ hθ' (hside w.h s) hH A B' (by linarith) hB'0
    have hε : 0 < eps θ := by
      unfold eps
      linarith
    obtain ⟨TE, hTE3, hE⟩ := eventually_rpow_neg_mul_log_pow_le hε (c₁ + c + 2)
    refine ⟨C₀ * (CS + 2 * CL), max (max T₀ TL) (max TS TE),
      le_trans hTE3 (le_trans (le_max_right _ _) (le_max_right _ _)),
      fun T hT F is j hF hsupp his his' hj => ?_⟩
    have hT₀ : T₀ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
    have hTL : TL ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
    have hTS : TS ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
    have hTE : TE ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
    have hT3 : 3 ≤ T := le_trans hTE3 hTE
    have hT0 : 0 < T := by linarith
    have hL1 : 1 ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le hT0]
      exact le_trans (Real.exp_one_lt_d9.le.trans (by norm_num)) hT3
    have hL0 : 0 < Real.log T := by linarith
    have hSC' := hSC T hTS F is j hF hsupp his his' hj
    have hLC' := hLC T hTL F is j hF hsupp his his' hj
    have hK₁ : 0 ≤ CS / Real.log T ^ B' := div_nonneg hCS.le (Real.rpow_nonneg hL0.le _)
    have hK₂ : 0 ≤ CL * Real.log T ^ c := mul_nonneg hCL.le (pow_nonneg hL0.le c)
    have h := h5 T hT₀ (seqA F is j) 7 1 A (CS / Real.log T ^ B') (CL * Real.log T ^ c)
      (DB_seqA hF his his' hj) hA1 hK₁ hK₂ hSC' hLC'
    refine h.trans ?_
    have hE' := hE T hTE
    rw [pow_add, pow_add] at hE'

    have hB' : Real.log T ^ B' = Real.log T ^ (2 * A) * Real.log T ^ c₁ * Real.log T := by
      rw [hB'def, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_natCast, Real.rpow_one]
    have hA2 : Real.log T ^ (-(A / 2))
        = (Real.log T ^ c₁ * Real.log T ^ c * Real.log T ^ 2)⁻¹ := by
      have e : A / 2 = ((c₁ + c + 2 : ℕ) : ℝ) := by
        rw [hAdef]
        push_cast
        ring
      rw [Real.rpow_neg hL0.le, e, Real.rpow_natCast, pow_add, pow_add]
    rw [hB', hA2]
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log T ^ (2 * A) := ⟨_, rfl⟩
    have hx0 : 0 < x := by
      rw [hx]
      exact Real.rpow_pos_of_pos hL0 _
    obtain ⟨p, hp⟩ : ∃ p : ℝ, p = Real.log T ^ c₁ := ⟨_, rfl⟩
    have hp0 : 0 < p := by
      rw [hp]
      exact pow_pos hL0 _
    obtain ⟨pc, hpc⟩ : ∃ pc : ℝ, pc = Real.log T ^ c := ⟨_, rfl⟩
    have hpc0 : 0 < pc := by
      rw [hpc]
      exact pow_pos hL0 _
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = T ^ (-eps θ) := ⟨_, rfl⟩
    have hδ0 : 0 ≤ δ := by
      rw [hδ]
      exact Real.rpow_nonneg hT0.le _
    rw [← hp, ← hpc, ← hδ] at hE'
    rw [← hx, ← hp, ← hpc, ← hδ]
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log T := ⟨_, rfl⟩
    rw [← hL] at hE' hL0 hL1 ⊢
    have e1 : p * (CS / (x * p * L) * x) = CS / L := by
      field_simp
    have e2 : p * (CL * pc * (p * pc * L ^ 2)⁻¹) = CL / L ^ 2 := by
      field_simp
    have e3 : p * (CL * pc * (δ * L)) = CL * (δ * (p * pc * L ^ 2)) / L := by
      field_simp
    have b2 : CL / L ^ 2 ≤ CL / L :=
      div_le_div_of_nonneg_left hCL.le hL0 (by nlinarith)
    have b3 : CL * (δ * (p * pc * L ^ 2)) / L ≤ CL / L :=
      div_le_div_of_nonneg_right (by nlinarith) hL0.le
    have hCT : 0 ≤ C₀ * T := mul_nonneg hC₀.le hT0.le
    calc C₀ * T * p * (CS / (x * p * L) * x + CL * pc * ((p * pc * L ^ 2)⁻¹ + δ * L))
        = C₀ * T * (p * (CS / (x * p * L) * x) + p * (CL * pc * (p * pc * L ^ 2)⁻¹)
            + p * (CL * pc * (δ * L))) := by ring
      _ = C₀ * T * (CS / L + CL / L ^ 2 + CL * (δ * (p * pc * L ^ 2)) / L) := by
          rw [e1, e2, e3]
      _ ≤ C₀ * T * (CS / L + CL / L + CL / L) :=
          mul_le_mul_of_nonneg_left (by linarith) hCT
      _ = C₀ * (CS + 2 * CL) * T / L := by ring
  obtain ⟨Cp, Tp, hTp3, hp⟩ := key 1 (Or.inl rfl)
  obtain ⟨Cm, Tm, hTm3, hm⟩ := key (-1) (Or.inr rfl)
  refine ⟨max Cp Cm, max Tp Tm, fun T hT F is j s hF hsupp his his' hj hs => ?_⟩
  have hTp : Tp ≤ T := le_trans (le_max_left _ _) hT
  have hTm : Tm ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < Real.log T := Real.log_pos (by linarith)
  rcases hs with rfl | rfl
  · refine (hp T hTp F is j hF hsupp his his' hj).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0.le) hL0.le
  · refine (hm T hTm F is j hF hsupp his his' hj).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hT0.le) hL0.le

end BHB.Arith
end
end Src_BHB_Arith_Assembly

section Src_BHB_Arith_Main

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace BHB.Arith

theorem final_small (C δ : ℝ) (hδ : 0 < δ) (p : ℕ) (hp : 1 ≤ p) :
    ∃ T₁ : ℝ, ∀ T ≥ T₁, 3 ≤ T ∧ C * T * (1 / Real.log T + 1) ≤ δ * T * Real.log T ^ p := by
  refine ⟨max 3 (Real.exp (max 1 (2 * |C| / δ))), fun T hT => ?_⟩
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_left _ _) hT
  have hT0 : 0 < T := by linarith
  have hL : max 1 (2 * |C| / δ) ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact le_trans (le_max_right _ _) hT
  have hL1 : 1 ≤ Real.log T := le_trans (le_max_left _ _) hL
  have hLpos : 0 < Real.log T := by linarith
  have hL2 : 2 * |C| / δ ≤ Real.log T := le_trans (le_max_right _ _) hL
  have hL2' : 2 * |C| ≤ δ * Real.log T := by
    rw [div_le_iff₀ hδ] at hL2
    linarith
  have hpow : Real.log T ≤ Real.log T ^ p := le_self_pow₀ hL1 (by omega)
  have h1 : 1 / Real.log T ≤ 1 := by
    rw [div_le_one hLpos]
    exact hL1
  have h0 : 0 ≤ 1 / Real.log T := (one_div_pos.mpr hLpos).le
  have hC : C ≤ |C| := le_abs_self C
  have habs : 0 ≤ |C| := abs_nonneg C
  refine ⟨hT3, ?_⟩
  calc C * T * (1 / Real.log T + 1) ≤ |C| * T * (1 / Real.log T + 1) := by
        have h2 : 0 ≤ T * (1 / Real.log T + 1) := by positivity
        have := mul_le_mul_of_nonneg_right hC h2
        linarith
    _ ≤ |C| * T * 2 := by
        have h2 : 0 ≤ |C| * T := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) h2
    _ = (2 * |C|) * T := by ring
    _ ≤ (δ * Real.log T) * T := mul_le_mul_of_nonneg_right hL2' hT0.le
    _ ≤ (δ * Real.log T ^ p) * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hδ.le) hT0.le
    _ = δ * T * Real.log T ^ p := by ring

end BHB.Arith

open BHB.Arith in

theorem BHB.Lin1_sub_Main1 (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ‖Lin1 w.h θ T - Main1 w.h θ T‖ ≤ δ * T * Real.log T ^ 2 := by
  intro δ hδ
  obtain ⟨C, T₁, hC⟩ := DevSum_seqA_le w hθ hθ'
  obtain ⟨T₂, hT₂⟩ := final_small (2 * C) δ hδ 2 (by norm_num)
  refine ⟨max T₁ T₂, fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  obtain ⟨hT3, hfin⟩ := hT₂ T (le_trans (le_max_right _ _) hT)
  have hL0 : 0 < Real.log T := Real.log_pos (by linarith)
  have hsupp : SuppLe (T ^ θ) delta := SuppLe_delta (Real.one_le_rpow (by linarith) hθ.le)
  have key : ∀ s ∈ ({1, -1} : Finset ℤ),
      DevSum w.h θ T (seqA delta [0] 1) s + Real.log T * DevSum w.h θ T (seqA delta [0] 0) s
        ≤ C * T / Real.log T + Real.log T * (C * T / Real.log T) := by
    intro s hs
    have hs' : s = 1 ∨ s = -1 := by simpa using hs
    have a := hC T hT1 delta [0] 1 s DB_delta hsupp (by simp) (by simp) le_rfl hs'
    have b := hC T hT1 delta [0] 0 s DB_delta hsupp (by simp) (by simp) (by norm_num) hs'
    exact add_le_add a (mul_le_mul_of_nonneg_left b hL0.le)
  calc ‖Lin1 w.h θ T - Main1 w.h θ T‖
      ≤ ∑ s ∈ ({1, -1} : Finset ℤ),
          (DevSum w.h θ T (seqA delta [0] 1) s
            + Real.log T * DevSum w.h θ T (seqA delta [0] 0) s) :=
        norm_Lin1_sub_Main1_le w hθ hθ' hT3
    _ ≤ ∑ _s ∈ ({1, -1} : Finset ℤ),
          (C * T / Real.log T + Real.log T * (C * T / Real.log T)) := Finset.sum_le_sum key
    _ = 2 * C * T * (1 / Real.log T + 1) := by
        rw [Finset.sum_const, Finset.card_pair (by norm_num), nsmul_eq_mul]
        field_simp
        ring
    _ ≤ δ * T * Real.log T ^ 2 := hfin

open BHB.Arith in

theorem BHB.PrimeLin_sub_MainP (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ‖PrimeLin w.h θ T - MainP w.h θ T‖ ≤ δ * T * Real.log T ^ 3 := by
  intro δ hδ
  obtain ⟨C, T₁, hC⟩ := DevSum_seqA_le w hθ hθ'
  obtain ⟨T₂, hT₂⟩ := final_small (2 * (2 * (3 * C))) δ hδ 3 (by norm_num)
  refine ⟨max T₁ T₂, fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  obtain ⟨hT3, hfin⟩ := hT₂ T (le_trans (le_max_right _ _) hT)
  have hL0 : 0 < Real.log T := Real.log_pos (by linarith)
  have hb := DB_bT θ hT3
  have hbl := DB_bTlog θ hT3
  have hsb := SuppLe_bT θ T
  have hsbl := SuppLe_bTlog θ T
  have key : ∀ s ∈ ({1, -1} : Finset ℤ),
      DevSum w.h θ T (seqA (bT θ T) [0, 2] 0) s + DevSum w.h θ T (seqA (bT θ T) [0, 1] 1) s
        + DevSum w.h θ T (seqA (bTlog θ T) [0, 1] 0) s
        + Real.log T * DevSum w.h θ T (seqA (bT θ T) [0, 1] 0) s
        ≤ 3 * (C * T / Real.log T) + Real.log T * (C * T / Real.log T) := by
    intro s hs
    have hs' : s = 1 ∨ s = -1 := by simpa using hs
    have a1 := hC T hT1 (bT θ T) [0, 2] 0 s hb hsb (by simp) (by simp) (by norm_num) hs'
    have a2 := hC T hT1 (bT θ T) [0, 1] 1 s hb hsb (by simp) (by simp) le_rfl hs'
    have a3 := hC T hT1 (bTlog θ T) [0, 1] 0 s hbl hsbl (by simp) (by simp) (by norm_num) hs'
    have a4 := hC T hT1 (bT θ T) [0, 1] 0 s hb hsb (by simp) (by simp) (by norm_num) hs'
    have a4' := mul_le_mul_of_nonneg_left a4 hL0.le
    linarith
  calc ‖PrimeLin w.h θ T - MainP w.h θ T‖
      ≤ 2 * ∑ s ∈ ({1, -1} : Finset ℤ),
          (DevSum w.h θ T (seqA (bT θ T) [0, 2] 0) s + DevSum w.h θ T (seqA (bT θ T) [0, 1] 1) s
            + DevSum w.h θ T (seqA (bTlog θ T) [0, 1] 0) s
            + Real.log T * DevSum w.h θ T (seqA (bT θ T) [0, 1] 0) s) :=
        norm_PrimeLin_sub_MainP_le w hθ hθ' hT3
    _ ≤ 2 * ∑ _s ∈ ({1, -1} : Finset ℤ),
          (3 * (C * T / Real.log T) + Real.log T * (C * T / Real.log T)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum key) (by norm_num)
    _ = 2 * (2 * (C * T * (3 / Real.log T + 1))) := by
        rw [Finset.sum_const, Finset.card_pair (by norm_num), nsmul_eq_mul]
        field_simp
        ring
    _ ≤ 2 * (2 * (3 * C)) * T * (1 / Real.log T + 1) := by
        have h1 : 1 ≤ Real.log T := by
          rw [Real.le_log_iff_exp_le (by linarith)]
          exact le_trans (Real.exp_one_lt_d9.le.trans (by norm_num)) hT3
        have h3 : (3 : ℝ) / Real.log T + 1 ≤ 3 * (1 / Real.log T + 1) := by
          have : 0 ≤ 1 / Real.log T := (one_div_pos.mpr hL0).le
          have e : (3 : ℝ) / Real.log T = 3 * (1 / Real.log T) := by ring
          rw [e]; linarith
        have hnn := DevSum_nonneg w.h θ T (seqA (bT θ T) [0, 1] 0) 1
        have a4 := hC T hT1 (bT θ T) [0, 1] 0 1 hb hsb (by simp) (by simp) (by norm_num)
          (Or.inl rfl)
        have hCT' : 0 ≤ C * T := by
          have := le_trans hnn a4
          have h5 := mul_nonneg this hL0.le
          rwa [div_mul_cancel₀ _ hL0.ne'] at h5
        have := mul_le_mul_of_nonneg_left h3 hCT'
        nlinarith [this]
    _ ≤ δ * T * Real.log T ^ 3 := hfin

end
end Src_BHB_Arith_Main

section Src_BHB_Partial

open MeasureTheory Complex
open scoped BigOperators Real

noncomputable section

namespace BHB

structure Remaining : Prop where
  m1 : ∀ (w : Weight) {θ : ℝ}, 0 < θ → θ < 1 / 2 →
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ‖Main1 w.h θ T - ((c1 θ * w.kap1 * T * Real.log T ^ 2 / (2 * π) : ℝ) : ℂ)‖
        ≤ δ * T * Real.log T ^ 2
  m2 : ∀ (w : Weight) {θ : ℝ}, 0 < θ → θ < 1 / 2 →
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      |M2inf w.h θ T + (MainP w.h θ T).re - c2 θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)|
        ≤ δ * T * Real.log T ^ 3

theorem inputs_of_remaining (hRH : RiemannHypothesis) (R : Remaining) : Inputs where
  cs := fun w _ _ hθ hT => cauchy_schwarz_zeros hRH w hθ hT
  s1red := fun w _ hθ hθ' => S1_reduction hRH w hθ hθ'
  s2red := fun w _ hθ hθ' => S2_reduction hRH w hθ hθ'
  a1 := fun w _ hθ hθ' => Lin1_sub_Main1 w hθ hθ'
  aP := fun w _ hθ hθ' => PrimeLin_sub_MainP w hθ hθ'
  m1 := R.m1
  m2 := R.m2
  weight := fun _ hε => exists_weight hε

end BHB

end
end Src_BHB_Partial

section Src_BHB_MainDefs

open MeasureTheory Complex
open scoped BigOperators Real

noncomputable section

namespace BHB

def cM (θ : ℝ) : ℝ := 1 / 2 + 17 * θ / 40 + 13 / (36 * θ)

def cP (θ : ℝ) : ℝ := -(1 / 6 - 7 * θ / 12 - 49 * θ ^ 2 / 144 + 17 * θ / 40 + 13 / (48 * θ))

theorem cM_add_cP {θ : ℝ} (hθ : θ ≠ 0) : cM θ + cP θ = c2 θ := by
  unfold cM cP c2
  field_simp
  ring

theorem m2_of_parts {h : ℝ → ℝ} {κ θ : ℝ} (hθ : θ ≠ 0)
    (hM : ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      |M2inf h θ T - cM θ * κ * T * Real.log T ^ 3 / (2 * π)| ≤ δ * T * Real.log T ^ 3)
    (hP : ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      |(MainP h θ T).re - cP θ * κ * T * Real.log T ^ 3 / (2 * π)| ≤ δ * T * Real.log T ^ 3) :
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      |M2inf h θ T + (MainP h θ T).re - c2 θ * κ * T * Real.log T ^ 3 / (2 * π)|
        ≤ δ * T * Real.log T ^ 3 := by
  intro δ hδ
  obtain ⟨T₁, h₁⟩ := hM (δ / 2) (by positivity)
  obtain ⟨T₂, h₂⟩ := hP (δ / 2) (by positivity)
  refine ⟨max T₁ T₂, fun T hT => ?_⟩
  have a₁ := h₁ T (le_trans (le_max_left _ _) hT)
  have a₂ := h₂ T (le_trans (le_max_right _ _) hT)
  have e : M2inf h θ T + (MainP h θ T).re - c2 θ * κ * T * Real.log T ^ 3 / (2 * π)
      = (M2inf h θ T - cM θ * κ * T * Real.log T ^ 3 / (2 * π))
        + ((MainP h θ T).re - cP θ * κ * T * Real.log T ^ 3 / (2 * π)) := by
    rw [← cM_add_cP hθ]; ring
  rw [e]
  calc |(M2inf h θ T - cM θ * κ * T * Real.log T ^ 3 / (2 * π))
        + ((MainP h θ T).re - cP θ * κ * T * Real.log T ^ 3 / (2 * π))|
      ≤ |M2inf h θ T - cM θ * κ * T * Real.log T ^ 3 / (2 * π)|
        + |(MainP h θ T).re - cP θ * κ * T * Real.log T ^ 3 / (2 * π)| := abs_add_le _ _
    _ ≤ δ / 2 * T * Real.log T ^ 3 + δ / 2 * T * Real.log T ^ 3 := add_le_add a₁ a₂
    _ = δ * T * Real.log T ^ 3 := by ring

end BHB

end
end Src_BHB_MainDefs

section Src_BHB_MobiusAux1

open Complex MeasureTheory Filter Topology

noncomputable section

namespace BHB

theorem riesz_denom_ne_zero {s : ℂ} (hs : 0 < s.re) : s * (s + 1) ≠ 0 := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  have h1 : s + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  exact mul_ne_zero h0 h1

theorem norm_le_norm_add_one {s : ℂ} (hs : 0 ≤ s.re) : ‖s‖ ≤ ‖s + 1‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [add_re, one_re, add_im, one_im, add_zero]
  nlinarith

theorem norm_sub_one_le_norm_add_one {s : ℂ} (hs : 0 ≤ s.re) : ‖s - 1‖ ≤ ‖s + 1‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [add_re, sub_re, one_re, add_im, sub_im, one_im, add_zero, sub_zero]
  nlinarith

theorem sq_add_sq_le_norm_riesz_denom {s : ℂ} (hs : 0 ≤ s.re) :
    s.re ^ 2 + s.im ^ 2 ≤ ‖s * (s + 1)‖ := by
  have h1 : s.re ^ 2 + s.im ^ 2 = ‖s‖ * ‖s‖ := by
    rw [← sq, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [h1, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_norm_add_one hs) (norm_nonneg _)

theorem one_add_abs_im_le {s : ℂ} {σ : ℝ} (hσ : 0 < σ) (hs : σ ≤ s.re) :
    1 + |s.im| ≤ (1 + σ⁻¹) * ‖s‖ := by
  have h1 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have h2 : σ ≤ ‖s‖ := hs.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have h3 : 1 ≤ σ⁻¹ * ‖s‖ := by
    rw [← inv_mul_cancel₀ hσ.ne']
    exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hσ.le)
  nlinarith

theorem norm_inv_riesz_denom_le {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖(1 : ℂ) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖
      ≤ max 1 (1 / c ^ 2) * (1 + t ^ 2)⁻¹ := by
  have hprod : c ^ 2 + t ^ 2 ≤ ‖((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)‖ := by
    have := sq_add_sq_le_norm_riesz_denom (s := (c : ℂ) + t * I) (by simp [hc.le])
    simpa using this
  have hpos : 0 < c ^ 2 + t ^ 2 := by positivity
  have hc2 : 0 < c ^ 2 := by positivity
  have hK1 : (1 : ℝ) ≤ max 1 (1 / c ^ 2) := le_max_left _ _
  have hK3 : 1 ≤ max 1 (1 / c ^ 2) * c ^ 2 := by
    calc (1 : ℝ) = 1 / c ^ 2 * c ^ 2 := by field_simp
      _ ≤ max 1 (1 / c ^ 2) * c ^ 2 := by gcongr; exact le_max_right _ _
  rw [norm_div, norm_one]
  calc 1 / ‖((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)‖ ≤ 1 / (c ^ 2 + t ^ 2) := by
        gcongr
    _ ≤ max 1 (1 / c ^ 2) * (1 + t ^ 2)⁻¹ := by
        have h1t : 0 < 1 + t ^ 2 := by positivity
        have hmain : 1 + t ^ 2 ≤ max 1 (1 / c ^ 2) * (c ^ 2 + t ^ 2) := by
          nlinarith [sq_nonneg t]
        rw [div_le_iff₀ hpos]
        calc (1 : ℝ) = (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := (mul_inv_cancel₀ h1t.ne').symm
          _ ≤ (max 1 (1 / c ^ 2) * (c ^ 2 + t ^ 2)) * (1 + t ^ 2)⁻¹ := by gcongr
          _ = max 1 (1 / c ^ 2) * (1 + t ^ 2)⁻¹ * (c ^ 2 + t ^ 2) := by ring

theorem integrable_rieszIntegrand {c : ℝ} (hc : 0 < c) {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ =>
      (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hcont : Continuous (fun t : ℝ =>
      (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) := by
    apply Continuous.div
    · exact Continuous.const_cpow (by fun_prop) (Or.inl hy0)
    · fun_prop
    · intro t
      exact riesz_denom_ne_zero (by simp [hc])
  refine Integrable.mono'
    (integrable_inv_one_add_sq.const_mul (y ^ c * max 1 (1 / c ^ 2)))
    hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have h1 := norm_inv_riesz_denom_le hc t
  have h2 : ‖(y : ℂ) ^ ((c : ℂ) + t * I)‖ = y ^ c := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp
  have h3 : (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = (y : ℂ) ^ ((c : ℂ) + t * I) * (1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) := by
    ring
  rw [h3, norm_mul, h2, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hy.le _)

theorem riesz_kernel {c : ℝ} (hc : 0 < c) {y : ℝ} (hy : 0 < y) :
    (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = ((max (1 - y⁻¹) 0 : ℝ) : ℂ) := by
  set g : ℝ → ℂ := fun u => (Set.Ioc (0:ℝ) 1).indicator (fun _ => (1:ℂ)) u
    - (Set.Ioc (0:ℝ) 1).indicator (fun t : ℝ => (t:ℂ) ^ (1:ℂ)) u with hg
  have hM : ∀ s : ℂ, 0 < s.re → HasMellin g s (1 / (s * (s + 1))) := by
    intro s hs
    have h1 := hasMellin_one_Ioc hs
    have h2 := hasMellin_cpow_Ioc 1 (s := s) (by simp; linarith)
    have h3 := hasMellin_sub h1.1 h2.1
    rw [h1.2, h2.2] at h3
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    have hs1 : s + 1 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have e : 1 / (s * (s + 1)) = 1 / s - 1 / (s + 1) := by
      field_simp
      ring
    rw [e]
    exact h3
  have hgx : ∀ u : ℝ, 0 < u → g u = ((max (1 - u) 0 : ℝ) : ℂ) := by
    intro u hu
    by_cases h1 : u ≤ 1
    · simp [hg, Set.indicator, Set.mem_Ioc, hu, h1]
    · have h1' : 1 - u ≤ 0 := by linarith [not_le.mp h1]
      simp [hg, Set.indicator, Set.mem_Ioc, hu, h1, max_eq_right h1']
  have hpos : 0 < y⁻¹ := inv_pos.mpr hy
  have hcont : ContinuousAt g y⁻¹ := by
    have h : g =ᶠ[nhds y⁻¹] fun u => ((max (1 - u) 0 : ℝ) : ℂ) := by
      filter_upwards [lt_mem_nhds hpos] with u hu using hgx u hu
    exact ContinuousAt.congr (by fun_prop) h.symm
  have hVI : Complex.VerticalIntegrable (mellin g) c := by
    unfold Complex.VerticalIntegrable
    have hfun : (fun t : ℝ => mellin g ((c : ℂ) + t * I))
        = fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
      funext t
      exact (hM _ (by simp [hc])).2
    rw [hfun]
    have hcont : Continuous fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
      apply Continuous.div continuous_const (by fun_prop)
      intro t
      exact riesz_denom_ne_zero (by simp [hc])
    exact Integrable.mono' (integrable_inv_one_add_sq.const_mul (max 1 (1 / c ^ 2)))
      hcont.aestronglyMeasurable (Eventually.of_forall fun t => norm_inv_riesz_denom_le hc t)
  have key := mellinInv_mellin_eq c g hpos (hM c (by simpa using hc)).1 hVI hcont
  rw [hgx _ hpos] at key
  rw [← key, mellinInv]
  rw [Complex.real_smul]
  congr 1
  · push_cast; ring
  · congr 1
    funext t
    rw [(hM _ (by simp [hc])).2, smul_eq_mul]
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have e : ((y⁻¹ : ℝ) : ℂ) ^ (-((c : ℂ) + t * I)) = (y : ℂ) ^ ((c : ℂ) + t * I) := by
      rw [Complex.ofReal_inv, Complex.inv_cpow _ _
        (by rw [Complex.arg_ofReal_of_nonneg hy.le]; exact Real.pi_pos.ne), Complex.cpow_neg,
        inv_inv]
    rw [e]
    ring

theorem riesz_sum_eq_integral {a : ℕ → ℂ} {c : ℝ} (hc : 0 < c) (ha : LSeriesSummable a c)
    {x : ℝ} (hx : 0 < x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (1 - (n : ℂ) / x)
      = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (x : ℂ) ^ ((c : ℂ) + t * I) *
          (LSeries a ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) := by
  set P : ℝ → ℂ := fun t =>
    (x : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) with hP
  have hPint : Integrable P := integrable_rieszIntegrand hc hx
  set F : ℕ → ℝ → ℂ := fun n t => LSeries.term a ((c : ℂ) + t * I) n * P t with hF

  have hFeq : ∀ n : ℕ, n ≠ 0 → ∀ t : ℝ, F n t = a n *
      ((((x / n : ℝ)) : ℂ) ^ ((c : ℂ) + t * I)
        / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) := by
    intro n hn t
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hxn : (0 : ℝ) ≤ x / n := (div_pos hx hn0).le
    have e1 : (x : ℂ) ^ ((c : ℂ) + t * I)
        = (((x / n : ℝ)) : ℂ) ^ ((c : ℂ) + t * I) * ((n : ℝ) : ℂ) ^ ((c : ℂ) + t * I) := by
      rw [← Complex.mul_cpow_ofReal_nonneg hxn hn0.le]
      congr 1
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp
    have hncpow : ((n : ℝ) : ℂ) ^ ((c : ℂ) + t * I) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      intro h
      exact absurd h.1 (by exact_mod_cast hn0.ne')
    simp only [hF, hP, LSeries.term_of_ne_zero hn]
    rw [e1]
    have hcast : ((n : ℝ) : ℂ) = (n : ℂ) := by simp
    rw [hcast] at hncpow ⊢
    field_simp
  have hFint : ∀ n : ℕ, Integrable (F n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have : F 0 = fun _ => 0 := by
        funext t
        simp [hF]
      rw [this]
      exact integrable_zero _ _ _
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have := (integrable_rieszIntegrand hc (div_pos hx hn0)).const_mul (a n)
      exact this.congr (Eventually.of_forall fun t => (hFeq n hn t).symm)
  have hnorm : ∀ (n : ℕ) (t : ℝ), ‖F n t‖ = ‖LSeries.term a c n‖ * ‖P t‖ := by
    intro n t
    simp only [hF, norm_mul, LSeries.norm_term_eq]
    simp
  have hsum : Summable fun n : ℕ => ∫ t : ℝ, ‖F n t‖ := by
    have h1 : (fun n : ℕ => ∫ t : ℝ, ‖F n t‖)
        = fun n : ℕ => ‖LSeries.term a c n‖ * ∫ t : ℝ, ‖P t‖ := by
      funext n
      simp only [hnorm]
      rw [integral_const_mul]
    rw [h1]
    exact (ha.norm).mul_right _
  have hHS := hasSum_integral_of_summable_integral_norm hFint hsum

  have hR : (∫ t : ℝ, ∑' n : ℕ, F n t)
      = ∫ t : ℝ, (x : ℂ) ^ ((c : ℂ) + t * I) *
          (LSeries a ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) := by
    congr 1
    funext t
    simp only [hF]
    rw [tsum_mul_right, hP, LSeries]
    ring

  have hL : ∀ n : ℕ, (∫ t : ℝ, F n t)
      = if n ∈ Finset.Icc 1 ⌊x⌋₊ then (2 * Real.pi : ℂ) * (a n * (1 - (n : ℂ) / x)) else 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have : F 0 = fun _ => 0 := by
        funext t
        simp [hF]
      simp [this]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hy : 0 < x / n := div_pos hx hn0
      have hk := riesz_kernel hc hy
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      have hint : (∫ t : ℝ, F n t) = a n * ((2 * Real.pi : ℂ) * ((max (1 - (x / n)⁻¹) 0 : ℝ) : ℂ)) := by
        rw [← hk]
        have : (fun t : ℝ => F n t) = fun t : ℝ => a n *
            ((((x / n : ℝ)) : ℂ) ^ ((c : ℂ) + t * I)
              / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) := funext (hFeq n hn)
        rw [this, integral_const_mul, ← mul_assoc (2 * (Real.pi : ℂ)), mul_one_div_cancel hpi,
          one_mul]
      rw [hint]
      have hinv : (x / n)⁻¹ = n / x := by rw [inv_div]
      rw [hinv]
      by_cases hmem : n ∈ Finset.Icc 1 ⌊x⌋₊
      · rw [if_pos hmem]
        have hnx : (n : ℝ) ≤ x := by
          have := (Finset.mem_Icc.mp hmem).2
          exact (Nat.le_floor_iff hx.le).mp this
        have : (0 : ℝ) ≤ 1 - n / x := by
          rw [sub_nonneg, div_le_one hx]
          exact hnx
        rw [max_eq_left this]
        push_cast
        ring
      · rw [if_neg hmem]
        have hnx : x < (n : ℝ) := by
          by_contra hcon
          rw [not_lt] at hcon
          exact hmem (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn, (Nat.le_floor_iff hx.le).mpr hcon⟩)
        have : 1 - (n : ℝ) / x ≤ 0 := by
          rw [sub_nonpos, one_le_div hx]
          exact hnx.le
        rw [max_eq_right this]
        simp
  have hHS' : HasSum (fun n : ℕ => ∫ t : ℝ, F n t)
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (2 * Real.pi : ℂ) * (a n * (1 - (n : ℂ) / x))) := by
    have : (fun n : ℕ => ∫ t : ℝ, F n t) = fun n : ℕ =>
        if n ∈ Finset.Icc 1 ⌊x⌋₊ then (2 * Real.pi : ℂ) * (a n * (1 - (n : ℂ) / x)) else 0 :=
      funext hL
    rw [this]
    have h1 : HasSum (fun n : ℕ =>
        if n ∈ Finset.Icc 1 ⌊x⌋₊ then (2 * Real.pi : ℂ) * (a n * (1 - (n : ℂ) / x)) else 0)
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          if n ∈ Finset.Icc 1 ⌊x⌋₊ then (2 * Real.pi : ℂ) * (a n * (1 - (n : ℂ) / x)) else 0) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => if_neg hn)
    convert h1 using 1
    exact Finset.sum_congr rfl (fun n hn => (if_pos hn).symm)
  have huniq := hHS.unique hHS'
  rw [hR] at huniq
  rw [huniq, ← Finset.mul_sum]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  field_simp

theorem integrable_of_strip_bound {Φ : ℂ → ℂ} {σ₀ c σ : ℝ} (hσ : σ ∈ Set.Icc σ₀ c)
    (hcont : ContinuousOn Φ {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ c}) {B r : ℝ} (hr : 1 < r)
    (hB : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → ‖Φ s‖ ≤ B * (1 + |s.im|) ^ (-r)) :
    Integrable (fun t : ℝ => Φ ((σ : ℂ) + t * I)) := by
  have hcont' : Continuous (fun t : ℝ => Φ ((σ : ℂ) + t * I)) := by
    apply hcont.comp_continuous (by fun_prop)
    intro t
    simpa using hσ
  have hint : Integrable (fun t : ℝ => B * (1 + ‖t‖) ^ (-r)) :=
    (integrable_one_add_norm (by simpa using hr)).const_mul B
  refine hint.mono' hcont'.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have := hB ((σ : ℂ) + t * I) (by simpa using hσ.1) (by simpa using hσ.2)
  simpa using this

theorem vertical_integral_shift {Φ : ℂ → ℂ} {σ₀ c : ℝ} (hσc : σ₀ ≤ c) {S : Set ℂ}
    (hS : S.Countable) (hcont : ContinuousOn Φ {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ c})
    (hdiff : ∀ s : ℂ, σ₀ < s.re → s.re < c → s ∉ S → DifferentiableAt ℂ Φ s)
    {B r : ℝ} (hr : 1 < r)
    (hB : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → ‖Φ s‖ ≤ B * (1 + |s.im|) ^ (-r)) :
    ∫ t : ℝ, Φ ((c : ℂ) + t * I) = ∫ t : ℝ, Φ ((σ₀ : ℂ) + t * I) := by
  have hint_c := integrable_of_strip_bound (σ := c) ⟨hσc, le_rfl⟩ hcont hr hB
  have hint_0 := integrable_of_strip_bound (σ := σ₀) ⟨le_rfl, hσc⟩ hcont hr hB

  have hrect : ∀ T : ℝ, 0 < T →
      (∫ u : ℝ in σ₀..c, Φ ((u : ℂ) + ((-T : ℝ) : ℂ) * I))
        - (∫ u : ℝ in σ₀..c, Φ ((u : ℂ) + ((T : ℝ) : ℂ) * I))
        + I • (∫ y : ℝ in (-T)..T, Φ ((c : ℂ) + y * I))
        - I • (∫ y : ℝ in (-T)..T, Φ ((σ₀ : ℂ) + y * I)) = 0 := by
    intro T hT
    have hTT : -T ≤ T := by linarith
    have := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable Φ
      (⟨σ₀, -T⟩ : ℂ) (⟨c, T⟩ : ℂ) S hS ?_ ?_
    · simpa using this
    · apply hcont.mono
      intro s hs
      rw [Complex.mem_reProdIm] at hs
      have h1 := hs.1
      simp only [Set.uIcc_of_le hσc, Set.mem_Icc] at h1
      exact h1
    · intro s hs
      have h1 := hs.1
      rw [Complex.mem_reProdIm] at h1
      simp only [min_eq_left hσc, max_eq_right hσc, Set.mem_Ioo] at h1
      exact hdiff s h1.1.1 h1.1.2 hs.2

  have hbound : ∀ T : ℝ, ‖∫ u : ℝ in σ₀..c, Φ ((u : ℂ) + ((T : ℝ) : ℂ) * I)‖
      ≤ B * (1 + |T|) ^ (-r) * |c - σ₀| := by
    intro T
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [Set.uIoc_of_le hσc] at hu
    have := hB ((u : ℂ) + ((T : ℝ) : ℂ) * I) (by simpa using hu.1.le) (by simpa using hu.2)
    simpa using this
  have hto0 : Tendsto (fun T : ℝ => B * (1 + |T|) ^ (-r) * |c - σ₀|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => 1 + |T|) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_abs_atTop_atTop
    have h2 := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < r)).comp h1
    have h3 := (h2.const_mul B).mul_const |c - σ₀|
    simpa using h3
  have hH2 : Tendsto (fun T : ℝ => ∫ u : ℝ in σ₀..c, Φ ((u : ℂ) + ((T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := squeeze_zero_norm hbound hto0
  have hH1 : Tendsto (fun T : ℝ => ∫ u : ℝ in σ₀..c, Φ ((u : ℂ) + ((-T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun T => ?_) hto0
    have := hbound (-T)
    simpa using this

  have hV_c : Tendsto (fun T : ℝ => ∫ y : ℝ in (-T)..T, Φ ((c : ℂ) + y * I)) atTop
      (𝓝 (∫ y : ℝ, Φ ((c : ℂ) + y * I))) :=
    intervalIntegral_tendsto_integral hint_c tendsto_neg_atTop_atBot tendsto_id
  have hV_0 : Tendsto (fun T : ℝ => ∫ y : ℝ in (-T)..T, Φ ((σ₀ : ℂ) + y * I)) atTop
      (𝓝 (∫ y : ℝ, Φ ((σ₀ : ℂ) + y * I))) :=
    intervalIntegral_tendsto_integral hint_0 tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((hH1.sub hH2).add (hV_c.const_smul I)).sub (hV_0.const_smul I)
  have hzero : Tendsto (fun T : ℝ =>
      (∫ u : ℝ in σ₀..c, Φ ((u : ℂ) + ((-T : ℝ) : ℂ) * I))
        - (∫ u : ℝ in σ₀..c, Φ ((u : ℂ) + ((T : ℝ) : ℂ) * I))
        + I • (∫ y : ℝ in (-T)..T, Φ ((c : ℂ) + y * I))
        - I • (∫ y : ℝ in (-T)..T, Φ ((σ₀ : ℂ) + y * I))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT using (hrect T hT).symm
  have huniq := tendsto_nhds_unique hlim hzero
  have hI : I • ((∫ y : ℝ, Φ ((c : ℂ) + y * I)) - ∫ y : ℝ, Φ ((σ₀ : ℂ) + y * I)) = 0 := by
    rw [smul_sub]
    simpa using huniq
  rw [smul_eq_mul, mul_eq_zero] at hI
  rcases hI with hI | hI
  · exact absurd hI Complex.I_ne_zero
  · exact sub_eq_zero.mp hI

def rieszConst : ℝ := (2 * Real.pi)⁻¹ * ∫ t : ℝ, (1 + |t|) ^ (-(4 / 3) : ℝ)

theorem rieszConst_nonneg : 0 ≤ rieszConst := by
  unfold rieszConst
  have : 0 ≤ ∫ t : ℝ, (1 + |t|) ^ (-(4 / 3) : ℝ) :=
    integral_nonneg fun t => Real.rpow_nonneg (by positivity) _
  positivity

theorem riesz_sum_bound {a : ℕ → ℂ} {σ₀ c : ℝ} (hσc : σ₀ ≤ c) (hc : 0 < c)
    (ha : LSeriesSummable a c) {Ψ : ℂ → ℂ} {S : Set ℂ} (hS : S.Countable)
    (hcont : ContinuousOn Ψ {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ c})
    (hdiff : ∀ s : ℂ, σ₀ < s.re → s.re < c → s ∉ S → DifferentiableAt ℂ Ψ s)
    (hΨ : ∀ t : ℝ, Ψ ((c : ℂ) + t * I)
      = LSeries a ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
    {B : ℝ} (hB : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → ‖Ψ s‖ ≤ B * (1 + |s.im|) ^ (-(4 / 3) : ℝ))
    {x : ℝ} (hx : 1 ≤ x) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (1 - (n : ℂ) / x)‖ ≤ rieszConst * B * x ^ σ₀ := by
  have hx0 : 0 < x := by linarith
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  set Φ : ℂ → ℂ := fun s => (x : ℂ) ^ s * Ψ s with hΦ
  have hΦcont : ContinuousOn Φ {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ c} := by
    apply ContinuousOn.mul _ hcont
    exact (Continuous.const_cpow continuous_id (Or.inl hxc)).continuousOn
  have hΦdiff : ∀ s : ℂ, σ₀ < s.re → s.re < c → s ∉ S → DifferentiableAt ℂ Φ s := by
    intro s h1 h2 h3
    exact (DifferentiableAt.const_cpow differentiableAt_id (Or.inl hxc)).mul (hdiff s h1 h2 h3)
  have hΦnorm : ∀ s : ℂ, ‖Φ s‖ = x ^ s.re * ‖Ψ s‖ := by
    intro s
    rw [hΦ, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hΦB : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c →
      ‖Φ s‖ ≤ (x ^ c * B) * (1 + |s.im|) ^ (-(4 / 3) : ℝ) := by
    intro s h1 h2
    rw [hΦnorm, mul_assoc]
    have hb := hB s h1 h2
    have hb0 : 0 ≤ B * (1 + |s.im|) ^ (-(4 / 3) : ℝ) := (norm_nonneg _).trans hb
    calc x ^ s.re * ‖Ψ s‖ ≤ x ^ s.re * (B * (1 + |s.im|) ^ (-(4 / 3) : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hx0.le _)
      _ ≤ x ^ c * (B * (1 + |s.im|) ^ (-(4 / 3) : ℝ)) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx h2) hb0
  have hshift := vertical_integral_shift hσc hS hΦcont hΦdiff (by norm_num : (1 : ℝ) < 4 / 3) hΦB
  have hformula := riesz_sum_eq_integral hc ha hx0
  have hint_eq : (∫ t : ℝ, (x : ℂ) ^ ((c : ℂ) + t * I) *
      (LSeries a ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))))
      = ∫ t : ℝ, Φ ((c : ℂ) + t * I) := by
    congr 1
    funext t
    rw [hΦ]
    simp only
    rw [hΨ t]
  rw [hformula, hint_eq, hshift]
  have hg : Integrable (fun t : ℝ => (x ^ σ₀ * B) * (1 + |t|) ^ (-(4 / 3) : ℝ)) := by
    have := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 4 / 3) (by norm_num)).const_mul
      (x ^ σ₀ * B)
    simpa using this
  have hle : ‖∫ t : ℝ, Φ ((σ₀ : ℂ) + t * I)‖
      ≤ ∫ t : ℝ, (x ^ σ₀ * B) * (1 + |t|) ^ (-(4 / 3) : ℝ) := by
    apply norm_integral_le_of_norm_le hg
    refine Eventually.of_forall fun t => ?_
    rw [hΦnorm, mul_assoc]
    have hb := hB ((σ₀ : ℂ) + t * I) (by simp) (by simpa using hσc)
    have : ((σ₀ : ℂ) + t * I).re = σ₀ := by simp
    rw [this]
    have him : ((σ₀ : ℂ) + t * I).im = t := by simp
    rw [him] at hb
    exact mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hx0.le _)
  rw [integral_const_mul] at hle
  have hpi : ‖(1 / (2 * Real.pi) : ℂ)‖ = (2 * Real.pi)⁻¹ := by
    rw [one_div, norm_inv]
    congr 1
    have : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, hpi]
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, Φ ((σ₀ : ℂ) + t * I)‖
      ≤ (2 * Real.pi)⁻¹ * (x ^ σ₀ * B * ∫ t : ℝ, (1 + |t|) ^ (-(4 / 3) : ℝ)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = rieszConst * B * x ^ σ₀ := by
        unfold rieszConst
        ring

end BHB
end
end Src_BHB_MobiusAux1

section Src_BHB_MobiusAux2

open Complex Filter Topology

noncomputable section

namespace BHB

theorem riemannZeta_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1
  · intro h0
    have hre : s.re = 1 / 2 := by
      refine hRH s h0 ?_ ?_
      · rintro ⟨n, hn⟩
        have h2 := congrArg Complex.re hn
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        simp at h2
        linarith
      · rintro rfl
        simp at h1
    linarith

theorem LSeries_moebius_eq_inv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = (riemannZeta s)⁻¹ := by
  have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h
  exact eq_inv_of_mul_eq_one_right h

theorem LSeriesSummable_moebius {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (ArithmeticFunction.moebius n : ℂ)) s :=
  ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs

theorem exists_norm_inv_riemannZeta_le {c : ℝ} (hc : 1 < c) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ s : ℂ, c ≤ s.re → ‖(riemannZeta s)⁻¹‖ ≤ L := by
  set f : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ) with hf
  have hsum : LSeriesSummable f (c : ℂ) := LSeriesSummable_moebius (by simpa using hc)
  refine ⟨1 + ∑' n : ℕ, ‖LSeries.term f (c : ℂ) n‖, ?_, ?_⟩
  · have : 0 ≤ ∑' n : ℕ, ‖LSeries.term f (c : ℂ) n‖ := tsum_nonneg fun n => norm_nonneg _
    linarith
  · intro s hs
    have hs1 : 1 < s.re := lt_of_lt_of_le hc hs
    rw [← LSeries_moebius_eq_inv hs1]
    have hterm : ∀ n : ℕ, ‖LSeries.term f s n‖ ≤ ‖LSeries.term f (c : ℂ) n‖ := fun n =>
      LSeries.norm_term_le_of_re_le_re f (by simpa using hs) n
    have hsum' : Summable fun n : ℕ => ‖LSeries.term f s n‖ :=
      (LSeriesSummable_moebius hs1).norm
    calc ‖LSeries f s‖ ≤ ∑' n : ℕ, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hsum'
      _ ≤ ∑' n : ℕ, ‖LSeries.term f (c : ℂ) n‖ := hsum'.tsum_le_tsum hterm hsum.norm
      _ ≤ _ := by linarith

theorem norm_inv_riemannZeta_le_of_RH_disc (hRH : RiemannHypothesis) {c R r : ℝ} (hc : 1 < c)
    (hR1 : R ≤ 1) (hcR : 1 / 2 < c - R) (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, |s.re - c| ≤ r → 2 ≤ |s.im| →
      ‖(riemannZeta s)⁻¹‖ ≤ C * |s.im| ^ (2 * r / (R - r)) := by
  obtain ⟨L, hL1, hL⟩ := exists_norm_inv_riemannZeta_le hc
  have hL0 : 0 < L := by linarith
  have hR0 : 0 < R := by linarith
  refine ⟨L * (7 * L) ^ (2 * r / (R - r)), by positivity, fun s hs ht => ?_⟩
  have ht0 : 0 < |s.im| := by linarith
  set z₀ : ℂ := (c : ℂ) + s.im * I with hz₀
  set Bf : ℂ → ℂ := fun w => riemannZeta (z₀ + w) with hBf

  have hgeom : ∀ w : ℂ, ‖w‖ ≤ R →
      c - R ≤ (z₀ + w).re ∧ 1 ≤ |(z₀ + w).im| ∧ |(z₀ + w).im| ≤ 3 / 2 * |s.im| := by
    intro w hw
    have hre : |w.re| ≤ R := (Complex.abs_re_le_norm w).trans hw
    have him : |w.im| ≤ R := (Complex.abs_im_le_norm w).trans hw
    have e1 : (z₀ + w).re = c + w.re := by simp [hz₀]
    have e2 : (z₀ + w).im = s.im + w.im := by simp [hz₀]
    rw [e1, e2]
    have h3 := abs_le.mp him
    refine ⟨by linarith [(abs_le.mp hre).1], ?_, ?_⟩
    · rcases abs_cases s.im with ⟨h, _⟩ | ⟨h, _⟩ <;>
        rcases abs_cases (s.im + w.im) with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
    · rcases abs_cases s.im with ⟨h, _⟩ | ⟨h, _⟩ <;>
        rcases abs_cases (s.im + w.im) with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
  have hne1 : ∀ w : ℂ, ‖w‖ ≤ R → z₀ + w ≠ 1 := by
    intro w hw h
    have h2 := (hgeom w hw).2.1
    rw [h] at h2
    norm_num at h2
  have hBan : AnalyticOnNhd ℂ Bf (Metric.closedBall 0 R) := by
    intro w hw
    have hw' : ‖w‖ ≤ R := by simpa using hw
    have h1 : AnalyticAt ℂ riemannZeta (z₀ + w) :=
      Zeta23.RvM.analyticOnNhd_riemannZeta (S := {1}ᶜ) (by simp) (z₀ + w) (hne1 w hw')
    exact h1.comp (analyticAt_const.add analyticAt_id)
  have hBne : ∀ w ∈ Metric.closedBall (0 : ℂ) R, Bf w ≠ 0 := by
    intro w hw
    have hw' : ‖w‖ ≤ R := by simpa using hw
    exact riemannZeta_ne_zero_of_RH hRH (by linarith [(hgeom w hw').1])
  obtain ⟨J, hJan, hJ0, -, hJre⟩ := LogOfAnalyticFunction (r := r) (R := R) hr hrR hBan hBne

  set M : ℝ := Real.log (7 * L * |s.im|) with hM
  have hMpos : 0 < M := Real.log_pos (by nlinarith)
  have hB0 : ‖(Bf 0)⁻¹‖ ≤ L := by
    apply hL
    simp [hz₀]
  have hB0pos : 0 < ‖Bf 0‖ := norm_pos_iff.mpr (hBne 0 (by simpa using hR0.le))
  have hlogB0 : -Real.log ‖Bf 0‖ ≤ Real.log L := by
    rw [← Real.log_inv]
    apply Real.log_le_log (inv_pos.mpr hB0pos)
    rwa [norm_inv] at hB0
  have hJle : ∀ w ∈ Metric.ball (0 : ℂ) R, (J w).re ≤ M := by
    intro w hw
    have hw' : ‖w‖ ≤ R := by
      have := Metric.mem_ball.mp hw
      rw [dist_zero_right] at this
      exact this.le
    obtain ⟨g1, g2, g3⟩ := hgeom w hw'
    have hup : ‖Bf w‖ ≤ 7 * |s.im| := by
      have := Zeta23.RvM.riemannZeta_linear_growth (δ := 1 / 2) (by norm_num) (s := z₀ + w)
        (by linarith) g2
      calc ‖Bf w‖ ≤ (5 / 2 + (1 / 2 : ℝ)⁻¹) * |(z₀ + w).im| := this
        _ ≤ (5 / 2 + (1 / 2 : ℝ)⁻¹) * (3 / 2 * |s.im|) := by gcongr
        _ ≤ 7 * |s.im| := by norm_num; linarith
    have hpos : 0 < ‖Bf w‖ := norm_pos_iff.mpr (hBne w (Metric.ball_subset_closedBall hw))
    rw [← hJre w hw]
    have h1 : Real.log ‖Bf w‖ ≤ Real.log (7 * |s.im|) := Real.log_le_log hpos hup
    have h2 : Real.log (7 * L * |s.im|) = Real.log (7 * |s.im|) + Real.log L := by
      rw [show 7 * L * |s.im| = 7 * |s.im| * L by ring, Real.log_mul (by positivity) hL0.ne']
    rw [hM, h2]
    linarith

  set w₀ : ℂ := s - z₀ with hw₀
  have hw₀re : w₀ = ((s.re - c : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hw₀, hz₀]
  have hw₀n : ‖w₀‖ ≤ r := by
    rw [hw₀re, Complex.norm_real, Real.norm_eq_abs]
    exact hs
  have hbc := borelCaratheodory' (M := M) (r := r) (R := R) (f := J) (z := w₀) hMpos
    hR0 hrR hJan.analyticOn hJ0 hJle (by simpa using hw₀n)
  have hbc' : ‖J w₀‖ ≤ 2 * r / (R - r) * M := by
    calc ‖J w₀‖ ≤ 2 * M * r / (R - r) := hbc
      _ = 2 * r / (R - r) * M := by ring
  have hw₀ball : w₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hre := hJre w₀ hw₀ball
  have hBw₀ : Bf w₀ = riemannZeta s := by simp [hBf, hw₀]
  rw [hBw₀] at hre
  have hspos : 0 < ‖riemannZeta s‖ := by
    rw [← hBw₀]
    exact norm_pos_iff.mpr (hBne w₀ (Metric.ball_subset_closedBall hw₀ball))
  have hlow : -(2 * r / (R - r) * M) ≤ (J w₀).re := by
    have := Complex.abs_re_le_norm (J w₀)
    linarith [neg_abs_le (J w₀).re]
  have hlog : Real.log (‖riemannZeta s‖⁻¹) ≤ 2 * r / (R - r) * M + Real.log L := by
    rw [Real.log_inv]
    linarith
  have hfinal : ‖riemannZeta s‖⁻¹ ≤ Real.exp (2 * r / (R - r) * M + Real.log L) := by
    rw [← Real.exp_log (inv_pos.mpr hspos)]
    exact Real.exp_le_exp.mpr hlog
  have hexp : Real.exp (2 * r / (R - r) * M + Real.log L)
      = L * (7 * L) ^ (2 * r / (R - r)) * |s.im| ^ (2 * r / (R - r)) := by
    rw [Real.exp_add, Real.exp_log hL0, mul_comm (2 * r / (R - r)) M, Real.exp_mul, hM,
      Real.exp_log (by positivity), Real.mul_rpow (by positivity) (abs_nonneg _)]
    ring
  rw [norm_inv, ← hexp]
  exact hfinal

theorem norm_inv_riemannZeta_le_of_RH (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 15 / 16 ≤ s.re → s.re ≤ 17 / 16 → 2 ≤ |s.im| →
      ‖(riemannZeta s)⁻¹‖ ≤ C * |s.im| ^ (2 / 3 : ℝ) := by
  obtain ⟨C, hC, h⟩ := norm_inv_riemannZeta_le_of_RH_disc hRH (c := 17 / 16) (R := 1 / 2)
    (r := 1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun s hs1 hs2 ht => ?_⟩
  have := h s (by rw [abs_le]; constructor <;> linarith) ht
  have e : (2 * (1 / 8) / (1 / 2 - 1 / 8) : ℝ) = 2 / 3 := by norm_num
  rwa [e] at this

theorem norm_inv_riemannZeta_le_of_RH_halfplane (hRH : RiemannHypothesis) {σ₁ : ℝ}
    (hσ₁ : 1 / 2 < σ₁) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧ ∀ s : ℂ, σ₁ ≤ s.re → 2 ≤ |s.im| →
      ‖(riemannZeta s)⁻¹‖ ≤ C * |s.im| ^ A := by

  set σ : ℝ := min σ₁ 1 with hσ
  have hσ_lo : 1 / 2 < σ := lt_min hσ₁ (by norm_num)
  have hσ_hi : σ ≤ 1 := min_le_right _ _
  set ε : ℝ := (σ - 1 / 2) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ 1 / 4 := by rw [hε]; linarith
  obtain ⟨C₁, hC₁, h1⟩ := norm_inv_riemannZeta_le_of_RH_disc hRH (c := 3 / 2) (R := 1 - ε)
    (r := 1 - 2 * ε) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨L, hL1, hL⟩ := exists_norm_inv_riemannZeta_le (c := 2) (by norm_num)
  have hA : 0 ≤ 2 * (1 - 2 * ε) / (1 - ε - (1 - 2 * ε)) := by
    apply div_nonneg <;> linarith
  refine ⟨2 * (1 - 2 * ε) / (1 - ε - (1 - 2 * ε)), C₁ + L, hA, by positivity,
    fun s hs ht => ?_⟩
  have hpow : 1 ≤ |s.im| ^ (2 * (1 - 2 * ε) / (1 - ε - (1 - 2 * ε))) :=
    Real.one_le_rpow (by linarith) hA
  have hpow0 : 0 ≤ |s.im| ^ (2 * (1 - 2 * ε) / (1 - ε - (1 - 2 * ε))) := by linarith
  by_cases h2 : 2 ≤ s.re
  · calc ‖(riemannZeta s)⁻¹‖ ≤ L := hL s h2
      _ ≤ L * |s.im| ^ (2 * (1 - 2 * ε) / (1 - ε - (1 - 2 * ε))) :=
          le_mul_of_one_le_right (by linarith) hpow
      _ ≤ (C₁ + L) * |s.im| ^ (2 * (1 - 2 * ε) / (1 - ε - (1 - 2 * ε))) := by
          apply mul_le_mul_of_nonneg_right _ hpow0
          linarith
  · rw [not_le] at h2
    have hσs : σ ≤ s.re := (min_le_left _ _).trans hs
    have habs : |s.re - 3 / 2| ≤ 1 - 2 * ε := by
      rw [abs_le]
      constructor
      · rw [hε]; linarith
      · linarith
    calc ‖(riemannZeta s)⁻¹‖
        ≤ C₁ * |s.im| ^ (2 * (1 - 2 * ε) / (1 - ε - (1 - 2 * ε))) := h1 s habs ht
      _ ≤ (C₁ + L) * |s.im| ^ (2 * (1 - 2 * ε) / (1 - ε - (1 - 2 * ε))) := by
          apply mul_le_mul_of_nonneg_right _ hpow0
          linarith

def zetaInvReg : ℂ → ℂ := Function.update (fun w : ℂ => ((w - 1) * riemannZeta w)⁻¹) 1 1

theorem zetaInvReg_one : zetaInvReg 1 = 1 := by simp [zetaInvReg]

theorem zetaInvReg_of_ne {w : ℂ} (hw : w ≠ 1) :
    zetaInvReg w = ((w - 1) * riemannZeta w)⁻¹ := by
  simp [zetaInvReg, Function.update_of_ne hw]

theorem sub_one_mul_zetaInvReg {w : ℂ} (hw : w ≠ 1) :
    (w - 1) * zetaInvReg w = (riemannZeta w)⁻¹ := by
  rw [zetaInvReg_of_ne hw, mul_inv, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hw), one_mul]

theorem continuousAt_zetaInvReg_one : ContinuousAt zetaInvReg 1 := by
  unfold zetaInvReg
  rw [continuousAt_update_same]
  have := riemannZeta_residue_one.inv₀ one_ne_zero
  simpa using this

theorem differentiableAt_zetaInvReg (hRH : RiemannHypothesis) {w : ℂ} (hw : 1 / 2 < w.re)
    (hw1 : w ≠ 1) : DifferentiableAt ℂ zetaInvReg w := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ => ((w - 1) * riemannZeta w)⁻¹) w := by
    apply DifferentiableAt.inv
    · exact (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hw1)
    · exact mul_ne_zero (sub_ne_zero.mpr hw1) (riemannZeta_ne_zero_of_RH hRH hw)
  apply h1.congr_of_eventuallyEq
  filter_upwards [isOpen_compl_singleton.mem_nhds (show w ∈ ({1}ᶜ : Set ℂ) from hw1)] with v hv
  exact zetaInvReg_of_ne hv

theorem continuousOn_zetaInvReg (hRH : RiemannHypothesis) :
    ContinuousOn zetaInvReg {w : ℂ | 1 / 2 < w.re} := by
  intro w hw
  by_cases hw1 : w = 1
  · rw [hw1]
    exact continuousAt_zetaInvReg_one.continuousWithinAt
  · exact (differentiableAt_zetaInvReg hRH hw hw1).continuousAt.continuousWithinAt

theorem norm_zetaInvReg_le_of_RH (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 15 / 16 ≤ w.re → w.re ≤ 17 / 16 →
      ‖zetaInvReg w‖ ≤ C * (1 + |w.im|) ^ (-(1 / 3) : ℝ) := by
  obtain ⟨C₁, hC₁, h1⟩ := norm_inv_riemannZeta_le_of_RH hRH
  have hK : IsCompact (Set.Icc (15 / 16 : ℝ) (17 / 16) ×ℂ Set.Icc (-2 : ℝ) 2) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hcontK : ContinuousOn zetaInvReg (Set.Icc (15 / 16 : ℝ) (17 / 16) ×ℂ Set.Icc (-2 : ℝ) 2) := by
    apply (continuousOn_zetaInvReg hRH).mono
    intro w hw
    have := (Complex.mem_reProdIm.mp hw).1.1
    show (1 / 2 : ℝ) < w.re
    linarith
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hcontK
  have hC₀' : 0 ≤ C₀ := by
    refine (norm_nonneg _).trans (hC₀ ((15 / 16 : ℝ) : ℂ) ?_)
    rw [Complex.mem_reProdIm]
    constructor
    · simp only [Complex.ofReal_re, Set.mem_Icc]
      norm_num
    · simp only [Complex.ofReal_im, Set.mem_Icc]
      norm_num
  refine ⟨3 * C₀ + 2 * C₁ + 1, by positivity, fun w hw1 hw2 => ?_⟩
  have hbase : (0 : ℝ) < 1 + |w.im| := by positivity
  have hrp : 0 < (1 + |w.im|) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hbase _
  by_cases ht : 2 ≤ |w.im|
  · have hw_ne : w ≠ 1 := by
      rintro rfl
      norm_num at ht
    rw [zetaInvReg_of_ne hw_ne, mul_inv, norm_mul, norm_inv (w - 1)]
    have hz := h1 w hw1 hw2 ht
    have hsub : |w.im| ≤ ‖w - 1‖ := by
      have := Complex.abs_im_le_norm (w - 1)
      simpa using this
    have h2 : ‖w - 1‖⁻¹ ≤ 2 * (1 + |w.im|)⁻¹ := by
      have h2a : (1 + |w.im|) / 2 ≤ ‖w - 1‖ := by linarith
      have h2b := inv_anti₀ (by positivity : (0 : ℝ) < (1 + |w.im|) / 2) h2a
      rwa [inv_div, div_eq_mul_inv] at h2b
    have h3 : |w.im| ^ (2 / 3 : ℝ) ≤ (1 + |w.im|) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by norm_num)
    have h4 : (1 + |w.im|)⁻¹ * (1 + |w.im|) ^ (2 / 3 : ℝ) = (1 + |w.im|) ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hbase]
      norm_num
    have h5 : ‖(riemannZeta w)⁻¹‖ ≤ C₁ * (1 + |w.im|) ^ (2 / 3 : ℝ) :=
      hz.trans (mul_le_mul_of_nonneg_left h3 hC₁.le)
    calc ‖w - 1‖⁻¹ * ‖(riemannZeta w)⁻¹‖
        ≤ (2 * (1 + |w.im|)⁻¹) * (C₁ * (1 + |w.im|) ^ (2 / 3 : ℝ)) :=
          mul_le_mul h2 h5 (norm_nonneg _) (by positivity)
      _ = 2 * C₁ * ((1 + |w.im|)⁻¹ * (1 + |w.im|) ^ (2 / 3 : ℝ)) := by ring
      _ = 2 * C₁ * (1 + |w.im|) ^ (-(1 / 3) : ℝ) := by rw [h4]
      _ ≤ (3 * C₀ + 2 * C₁ + 1) * (1 + |w.im|) ^ (-(1 / 3) : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hrp.le
          linarith
  · rw [not_le] at ht
    have hmem : w ∈ Set.Icc (15 / 16 : ℝ) (17 / 16) ×ℂ Set.Icc (-2 : ℝ) 2 := by
      rw [Complex.mem_reProdIm]
      have := abs_le.mp ht.le
      exact ⟨⟨hw1, hw2⟩, ⟨this.1, this.2⟩⟩
    have hb := hC₀ w hmem
    have h7 : 0 < (1 + |w.im|) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hbase _
    have h6 : (1 + |w.im|) ^ (1 / 3 : ℝ) ≤ 3 := by
      calc (1 + |w.im|) ^ (1 / 3 : ℝ) ≤ (1 + |w.im|) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg w.im]) (by norm_num)
        _ = 1 + |w.im| := Real.rpow_one _
        _ ≤ 3 := by linarith
    have h5 : 1 ≤ 3 * (1 + |w.im|) ^ (-(1 / 3) : ℝ) := by
      rw [Real.rpow_neg hbase.le, ← div_eq_mul_inv, le_div_iff₀ h7]
      linarith
    calc ‖zetaInvReg w‖ ≤ C₀ := hb
      _ ≤ C₀ * (3 * (1 + |w.im|) ^ (-(1 / 3) : ℝ)) := le_mul_of_one_le_right hC₀' h5
      _ = 3 * C₀ * (1 + |w.im|) ^ (-(1 / 3) : ℝ) := by ring
      _ ≤ (3 * C₀ + 2 * C₁ + 1) * (1 + |w.im|) ^ (-(1 / 3) : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hrp.le
          linarith

end BHB
end
end Src_BHB_MobiusAux2

section Src_BHB_MobiusAux3

open Complex Filter Topology

noncomputable section

namespace BHB

theorem norm_zetaInvReg_mul_inv_le {C : ℝ}
    (hG : ∀ w : ℂ, 15 / 16 ≤ w.re → w.re ≤ 17 / 16 →
      ‖zetaInvReg w‖ ≤ C * (1 + |w.im|) ^ (-(1 / 3) : ℝ))
    {w : ℂ} (h1 : 15 / 16 ≤ w.re) (h2 : w.re ≤ 17 / 16) :
    ‖zetaInvReg w‖ * ‖w‖⁻¹ ≤ 3 * C * (1 + |w.im|) ^ (-(4 / 3) : ℝ) := by
  have hbase : (0 : ℝ) < 1 + |w.im| := by positivity
  have hg := hG w h1 h2
  have hg0 : 0 ≤ C * (1 + |w.im|) ^ (-(1 / 3) : ℝ) := (norm_nonneg _).trans hg
  have hw := one_add_abs_im_le (s := w) (σ := 15 / 16) (by norm_num) h1
  have hw' : (1 + |w.im|) / 3 ≤ ‖w‖ := by
    have : (1 + (15 / 16 : ℝ)⁻¹) * ‖w‖ ≤ 3 * ‖w‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      norm_num
    linarith
  have hinv : ‖w‖⁻¹ ≤ 3 * (1 + |w.im|)⁻¹ := by
    have := inv_anti₀ (by positivity : (0 : ℝ) < (1 + |w.im|) / 3) hw'
    rwa [inv_div, div_eq_mul_inv] at this
  have hpow : (1 + |w.im|) ^ (-(1 / 3) : ℝ) * (1 + |w.im|)⁻¹ = (1 + |w.im|) ^ (-(4 / 3) : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hbase]
    norm_num
  calc ‖zetaInvReg w‖ * ‖w‖⁻¹
      ≤ (C * (1 + |w.im|) ^ (-(1 / 3) : ℝ)) * (3 * (1 + |w.im|)⁻¹) :=
        mul_le_mul hg hinv (inv_nonneg.mpr (norm_nonneg _)) hg0
    _ = 3 * C * ((1 + |w.im|) ^ (-(1 / 3) : ℝ) * (1 + |w.im|)⁻¹) := by ring
    _ = 3 * C * (1 + |w.im|) ^ (-(4 / 3) : ℝ) := by rw [hpow]

theorem riesz_moebius_of_RH (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℂ) * (1 - (n : ℂ) / x)‖
        ≤ K * x ^ (15 / 16 : ℝ) := by
  obtain ⟨C, hC, hG⟩ := norm_zetaInvReg_le_of_RH hRH
  refine ⟨rieszConst * (3 * C) + 1, by have := rieszConst_nonneg; positivity, fun x hx => ?_⟩
  set Ψ : ℂ → ℂ := fun s => (s - 1) * zetaInvReg s / (s * (s + 1)) with hΨ
  have hstrip : ∀ s : ℂ, (15 / 16 : ℝ) ≤ s.re → 0 < s.re := fun s h => by linarith
  have key := riesz_sum_bound (a := fun n => (ArithmeticFunction.moebius n : ℂ))
    (σ₀ := 15 / 16) (c := 17 / 16) (Ψ := Ψ) (S := {1}) (B := 3 * C) (by norm_num) (by norm_num)
    (LSeriesSummable_moebius (by simp; norm_num)) (Set.countable_singleton 1) ?_ ?_ ?_ ?_ hx
  · refine key.trans ?_
    have : 0 ≤ x ^ (15 / 16 : ℝ) := Real.rpow_nonneg (by linarith) _
    nlinarith
  ·
    intro s hs
    have hs' : (15 / 16 : ℝ) ≤ s.re := hs.1
    have h1 : ContinuousWithinAt zetaInvReg {s : ℂ | (15 / 16 : ℝ) ≤ s.re ∧ s.re ≤ 17 / 16} s :=
      ((continuousOn_zetaInvReg hRH) s (by show (1 / 2 : ℝ) < s.re; linarith)).mono
        (fun z hz => by show (1 / 2 : ℝ) < z.re; linarith [hz.1])
    exact ((continuousWithinAt_id.sub continuousWithinAt_const).mul h1).div
      (continuousWithinAt_id.mul (continuousWithinAt_id.add continuousWithinAt_const))
      (riesz_denom_ne_zero (hstrip s hs'))
  ·
    intro s h1 h2 h3
    have hs1 : s ≠ 1 := h3
    exact (((differentiableAt_id.sub_const 1).mul
      (differentiableAt_zetaInvReg hRH (by linarith) hs1)).div
      (differentiableAt_id.mul (differentiableAt_id.add_const 1))
      (riesz_denom_ne_zero (by linarith)))
  ·
    intro t
    have hre : (((17 / 16 : ℝ) : ℂ) + t * I).re = 17 / 16 := by simp
    have hs1 : ((17 / 16 : ℝ) : ℂ) + t * I ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      rw [hre] at this
      norm_num at this
    rw [hΨ]
    simp only
    rw [sub_one_mul_zetaInvReg hs1, LSeries_moebius_eq_inv (by rw [hre]; norm_num)]
  ·
    intro s h1 h2
    have h0 : (0 : ℝ) ≤ s.re := by linarith
    have hb := norm_zetaInvReg_mul_inv_le hG h1 h2
    have hs0 : 0 < ‖s‖ := by
      rw [norm_pos_iff]
      rintro rfl
      simp at h1
      linarith
    have hs1 : 0 < ‖s + 1‖ := lt_of_lt_of_le hs0 (norm_le_norm_add_one h0)
    have hratio : ‖s - 1‖ / ‖s + 1‖ ≤ 1 := (div_le_one hs1).mpr (norm_sub_one_le_norm_add_one h0)
    have heq : ‖Ψ s‖ = (‖s - 1‖ / ‖s + 1‖) * (‖zetaInvReg s‖ * ‖s‖⁻¹) := by
      rw [hΨ]
      simp only [norm_div, norm_mul]
      field_simp
    rw [heq]
    calc (‖s - 1‖ / ‖s + 1‖) * (‖zetaInvReg s‖ * ‖s‖⁻¹)
        ≤ 1 * (‖zetaInvReg s‖ * ‖s‖⁻¹) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = ‖zetaInvReg s‖ * ‖s‖⁻¹ := one_mul _
      _ ≤ _ := hb

theorem term_moebius_div (s : ℂ) (n : ℕ) :
    LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ) / n) s n
      = LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (s + 1) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [Complex.cpow_add _ _ hn0, Complex.cpow_one, div_div, mul_comm]

theorem riesz_moebius_div_of_RH (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.moebius n : ℂ) / n) * (1 - (n : ℂ) / x)‖
        ≤ K * x ^ (-(1 / 16) : ℝ) := by
  obtain ⟨C, hC, hG⟩ := norm_zetaInvReg_le_of_RH hRH
  refine ⟨rieszConst * (3 * C) + 1, by have := rieszConst_nonneg; positivity, fun x hx => ?_⟩
  set Ψ : ℂ → ℂ := fun s => zetaInvReg (s + 1) / (s + 1) with hΨ
  have hL : ∀ s : ℂ, LSeries (fun n => (ArithmeticFunction.moebius n : ℂ) / n) s
      = LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (s + 1) := by
    intro s
    unfold LSeries
    exact tsum_congr (term_moebius_div s)
  have hsumm : LSeriesSummable (fun n => (ArithmeticFunction.moebius n : ℂ) / n)
      (((1 / 16 : ℝ) : ℂ)) := by
    have h := LSeriesSummable_moebius (s := ((1 / 16 : ℝ) : ℂ) + 1) (by norm_num)
    unfold LSeriesSummable at h ⊢
    have e : LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ) / n) ((1 / 16 : ℝ) : ℂ)
        = LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (((1 / 16 : ℝ) : ℂ) + 1) :=
      funext (term_moebius_div _)
    rw [e]
    exact h
  have hne : ∀ s : ℂ, (-(1 / 16) : ℝ) ≤ s.re → s + 1 ≠ 0 := by
    intro s h h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have key := riesz_sum_bound (a := fun n => (ArithmeticFunction.moebius n : ℂ) / n)
    (σ₀ := -(1 / 16)) (c := 1 / 16) (Ψ := Ψ) (S := {0}) (B := 3 * C) (by norm_num) (by norm_num)
    hsumm (Set.countable_singleton 0) ?_ ?_ ?_ ?_ hx
  · refine key.trans ?_
    have : 0 ≤ x ^ (-(1 / 16) : ℝ) := Real.rpow_nonneg (by linarith) _
    nlinarith
  ·
    intro s hs
    have hs' : (-(1 / 16) : ℝ) ≤ s.re := hs.1
    have hmaps : Set.MapsTo (fun z : ℂ => z + 1) {s : ℂ | (-(1 / 16) : ℝ) ≤ s.re ∧ s.re ≤ 1 / 16}
        {w : ℂ | 1 / 2 < w.re} := by
      intro z hz
      show (1 / 2 : ℝ) < (z + 1).re
      have := hz.1
      simp only [add_re, one_re]
      linarith
    have h1 : ContinuousWithinAt (fun z : ℂ => zetaInvReg (z + 1))
        {s : ℂ | (-(1 / 16) : ℝ) ≤ s.re ∧ s.re ≤ 1 / 16} s :=
      ((continuousOn_zetaInvReg hRH).comp
        (continuous_id.add continuous_const).continuousOn hmaps) s hs
    exact h1.div (continuousWithinAt_id.add continuousWithinAt_const) (hne s hs')
  ·
    intro s h1 h2 h3
    have hs0 : s ≠ 0 := h3
    have hs1 : s + 1 ≠ 1 := by
      intro h
      exact hs0 (by linear_combination h)
    have hd : DifferentiableAt ℂ zetaInvReg (s + 1) :=
      differentiableAt_zetaInvReg hRH (by simp only [add_re, one_re]; linarith) hs1
    have hd' : DifferentiableAt ℂ (fun z : ℂ => zetaInvReg (z + 1)) s :=
      hd.comp s (differentiableAt_id.add_const 1)
    exact hd'.div (differentiableAt_id.add_const 1) (hne s h1.le)
  ·
    intro t
    set s : ℂ := ((1 / 16 : ℝ) : ℂ) + t * I with hs
    have hre : s.re = 1 / 16 := by simp [hs]
    have hs0 : s ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      rw [hre] at this
      norm_num at this
    have hs1 : s + 1 ≠ 1 := by
      intro h
      exact hs0 (by linear_combination h)
    have hs10 : s + 1 ≠ 0 := hne s (by rw [hre]; norm_num)
    rw [hΨ]
    simp only
    rw [hL, LSeries_moebius_eq_inv (by simp only [add_re, one_re]; rw [hre]; norm_num),
      zetaInvReg_of_ne hs1]
    have : s + 1 - 1 = s := by ring
    rw [this, mul_inv]
    field_simp
  ·
    intro s h1 h2
    have hb := norm_zetaInvReg_mul_inv_le hG (w := s + 1)
      (by simp only [add_re, one_re]; linarith) (by simp only [add_re, one_re]; linarith)
    have him : (s + 1).im = s.im := by simp
    rw [him] at hb
    have heq : ‖Ψ s‖ = ‖zetaInvReg (s + 1)‖ * ‖s + 1‖⁻¹ := by
      rw [hΨ]
      simp only [norm_div]
      rw [div_eq_mul_inv]
    rw [heq]
    exact hb

theorem riesz_difference {a : ℕ → ℝ} {x h b : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hb0 : 0 ≤ b)
    (hb : ∀ n : ℕ, x < n → (n : ℝ) ≤ x + h → |a n| ≤ b) :
    |h * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n)
        - ((∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, a n * (x + h - n))
            - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (x - n))| ≤ b * h * (h + 1) := by
  have hxh : 0 ≤ x + h := by linarith
  have hfl : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_le_floor (by linarith)
  have hIcc : ∀ N : ℕ, Finset.Icc 1 N = Finset.Ioc 0 N := fun N => by
    rw [← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  have hsplit : ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, a n * (x + h - n)
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (x + h - n)
        + ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n * (x + h - n) := by
    rw [hIcc, hIcc, Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hfl]
  have hfirst : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (x + h - n)
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (x - n) + h * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hE : h * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n)
        - ((∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, a n * (x + h - n))
            - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (x - n))
      = -∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n * (x + h - n) := by
    rw [hsplit, hfirst]
    ring
  rw [hE, abs_neg]
  have hterm : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, |a n * (x + h - n)| ≤ b * h := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have h1 : x < n := Nat.lt_of_floor_lt hn.1
    have h2 : (n : ℝ) ≤ x + h := (Nat.le_floor_iff hxh).mp hn.2
    rw [abs_mul]
    have h3 : |x + h - n| ≤ h := by
      rw [abs_le]
      constructor <;> linarith
    exact mul_le_mul (hb n h1 h2) h3 (abs_nonneg _) hb0
  have hcard : ((Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card : ℝ) ≤ h + 1 := by
    rw [Nat.card_Ioc, Nat.cast_sub hfl]
    have h1 : (⌊x + h⌋₊ : ℝ) ≤ x + h := Nat.floor_le hxh
    have h2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
    linarith
  calc |∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n * (x + h - n)|
      ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, |a n * (x + h - n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, b * h := Finset.sum_le_sum hterm
    _ = (Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card * (b * h) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (h + 1) * (b * h) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = b * h * (h + 1) := by ring

theorem sum_bound_of_riesz_bound {a : ℕ → ℝ} {K θ : ℝ} (hK : 0 ≤ K) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2)
    (hR : ∀ y : ℝ, 1 ≤ y → |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n * (y - n)| ≤ K * y ^ θ)
    {x b : ℝ} (hx : 1 ≤ x) (hb0 : 0 ≤ b) (hb : ∀ n : ℕ, x < n → |a n| ≤ b) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n|
      ≤ 5 * K * x ^ (θ - 31 / 32) + 2 * b * x ^ (31 / 32 : ℝ) := by
  have hx0 : 0 < x := by linarith
  set h : ℝ := x ^ (31 / 32 : ℝ) with hh
  have hh1 : 1 ≤ h := Real.one_le_rpow hx (by norm_num)
  have hhx : h ≤ x := by
    calc h ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = x := Real.rpow_one x
  have hh0 : 0 < h := by linarith
  have hD := riesz_difference (a := a) (x := x) (h := h) (b := b) hx0.le hh0.le hb0
    (fun n hn _ => hb n hn)
  have h1 := hR (x + h) (by linarith)
  have h2 := hR x hx
  have hxθ : 0 ≤ x ^ θ := Real.rpow_nonneg hx0.le _
  have h3 : (x + h) ^ θ ≤ 4 * x ^ θ := by
    calc (x + h) ^ θ ≤ (2 * x) ^ θ := Real.rpow_le_rpow (by linarith) (by linarith) hθ0
      _ = 2 ^ θ * x ^ θ := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ 2 ^ (2 : ℝ) * x ^ θ := by
          apply mul_le_mul_of_nonneg_right _ hxθ
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ2
      _ = 4 * x ^ θ := by norm_num
  set S : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n with hS
  set A : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, a n * (x + h - n) with hA
  set B : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (x - n) with hB
  have h4 : |h * S| ≤ |A| + |B| + b * h * (h + 1) := by
    have e : h * S = (h * S - (A - B)) + A - B := by ring
    rw [e]
    calc |h * S - (A - B) + A - B| ≤ |h * S - (A - B) + A| + |B| := abs_sub _ _
      _ ≤ |h * S - (A - B)| + |A| + |B| := by
          gcongr
          exact abs_add_le _ _
      _ ≤ b * h * (h + 1) + |A| + |B| := by gcongr
      _ = |A| + |B| + b * h * (h + 1) := by ring
  have h5 : |S| * h ≤ 5 * K * x ^ θ + 2 * b * h * h := by
    have e : |h * S| = |S| * h := by rw [abs_mul, abs_of_pos hh0, mul_comm]
    rw [← e]
    have h6 : |A| ≤ 4 * K * x ^ θ := by
      calc |A| ≤ K * (x + h) ^ θ := h1
        _ ≤ K * (4 * x ^ θ) := mul_le_mul_of_nonneg_left h3 hK
        _ = 4 * K * x ^ θ := by ring
    have h7 : b * h * (h + 1) ≤ 2 * b * h * h := by
      have : b * h * (h + 1) ≤ b * h * (2 * h) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    linarith
  have h8 : x ^ (θ - 31 / 32) * h = x ^ θ := by
    rw [hh, ← Real.rpow_add hx0]
    congr 1
    ring
  have h9 : |S| * h ≤ (5 * K * x ^ (θ - 31 / 32) + 2 * b * h) * h := by
    calc |S| * h ≤ 5 * K * x ^ θ + 2 * b * h * h := h5
      _ = (5 * K * x ^ (θ - 31 / 32) + 2 * b * h) * h := by rw [← h8]; ring
  exact le_of_mul_le_mul_right h9 hh0

theorem moebius_sum_base (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)| ≤ C * x ^ (31 / 32 : ℝ) := by
  obtain ⟨K, hK, hR⟩ := riesz_moebius_of_RH hRH
  refine ⟨5 * K + 2, by positivity, fun x hx => ?_⟩
  have hriesz : ∀ y : ℝ, 1 ≤ y →
      |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.moebius n : ℝ) * (y - n)|
        ≤ K * y ^ (31 / 16 : ℝ) := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have h1 := hR y hy
    have e : (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.moebius n : ℂ) * (1 - (n : ℂ) / y))
        = ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.moebius n : ℝ) * (1 - (n : ℝ) / y) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h1
    have e2 : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.moebius n : ℝ) * (y - n)
        = y * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.moebius n : ℝ) * (1 - (n : ℝ) / y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      field_simp
    rw [e2, abs_mul, abs_of_pos hy0]
    have e3 : y ^ (31 / 16 : ℝ) = y * y ^ (15 / 16 : ℝ) := by
      rw [← Real.rpow_one_add' hy0.le (by norm_num)]
      norm_num
    rw [e3]
    calc y * |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.moebius n : ℝ) * (1 - (n : ℝ) / y)|
        ≤ y * (K * y ^ (15 / 16 : ℝ)) := mul_le_mul_of_nonneg_left h1 hy0.le
      _ = K * (y * y ^ (15 / 16 : ℝ)) := by ring
  have hb : ∀ n : ℕ, x < n → |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    intro n _
    have := ArithmeticFunction.abs_moebius_le_one (n := n)
    exact_mod_cast this
  have key := sum_bound_of_riesz_bound (a := fun n => (ArithmeticFunction.moebius n : ℝ))
    (K := K) (θ := 31 / 16) hK.le (by norm_num) (by norm_num) hriesz hx zero_le_one hb
  have e : (31 / 16 - 31 / 32 : ℝ) = 31 / 32 := by norm_num
  rw [e] at key
  calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)|
      ≤ 5 * K * x ^ (31 / 32 : ℝ) + 2 * 1 * x ^ (31 / 32 : ℝ) := key
    _ = (5 * K + 2) * x ^ (31 / 32 : ℝ) := by ring

theorem moebius_div_sum_base (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n|
        ≤ C * x ^ (-(1 / 32) : ℝ) := by
  obtain ⟨K, hK, hR⟩ := riesz_moebius_div_of_RH hRH
  refine ⟨5 * K + 2, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hriesz : ∀ y : ℝ, 1 ≤ y →
      |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius n : ℝ) / n) * (y - n)|
        ≤ K * y ^ (15 / 16 : ℝ) := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have h1 := hR y hy
    have e : (∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
          ((ArithmeticFunction.moebius n : ℂ) / n) * (1 - (n : ℂ) / y))
        = ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
          ((ArithmeticFunction.moebius n : ℝ) / n) * (1 - (n : ℝ) / y) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h1
    have e2 : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius n : ℝ) / n) * (y - n)
        = y * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
            ((ArithmeticFunction.moebius n : ℝ) / n) * (1 - (n : ℝ) / y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      field_simp
    rw [e2, abs_mul, abs_of_pos hy0]
    have e3 : y ^ (15 / 16 : ℝ) = y * y ^ (-(1 / 16) : ℝ) := by
      rw [← Real.rpow_one_add' hy0.le (by norm_num)]
      norm_num
    rw [e3]
    calc y * |∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
            ((ArithmeticFunction.moebius n : ℝ) / n) * (1 - (n : ℝ) / y)|
        ≤ y * (K * y ^ (-(1 / 16) : ℝ)) := mul_le_mul_of_nonneg_left h1 hy0.le
      _ = K * (y * y ^ (-(1 / 16) : ℝ)) := by ring
  have hb : ∀ n : ℕ, x < n → |(ArithmeticFunction.moebius n : ℝ) / n| ≤ 1 / x := by
    intro n hn
    have hn0 : (0 : ℝ) < n := lt_trans hx0 hn
    have hmu : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := n)
      exact_mod_cast this
    rw [abs_div, abs_of_pos hn0]
    calc |(ArithmeticFunction.moebius n : ℝ)| / n ≤ 1 / n := by gcongr
      _ ≤ 1 / x := one_div_le_one_div_of_le hx0 hn.le
  have key := sum_bound_of_riesz_bound (a := fun n => (ArithmeticFunction.moebius n : ℝ) / n)
    (K := K) (θ := 15 / 16) hK.le (by norm_num) (by norm_num) hriesz hx (by positivity) hb
  have e : (15 / 16 - 31 / 32 : ℝ) = -(1 / 32) := by norm_num
  rw [e] at key
  have e4 : 1 / x * x ^ (31 / 32 : ℝ) = x ^ (-(1 / 32) : ℝ) := by
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hx0]
    norm_num
  calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n|
      ≤ 5 * K * x ^ (-(1 / 32) : ℝ) + 2 * (1 / x) * x ^ (31 / 32 : ℝ) := key
    _ = 5 * K * x ^ (-(1 / 32) : ℝ) + 2 * (1 / x * x ^ (31 / 32 : ℝ)) := by ring
    _ = (5 * K + 2) * x ^ (-(1 / 32) : ℝ) := by rw [e4]; ring

end BHB
end
end Src_BHB_MobiusAux3

section Src_BHB_MobiusAux4

noncomputable section

namespace BHB

def coprimeSum (κ : ℕ) (S : Finset ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p ∈ S, ¬ p ∣ n),
    (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ κ

theorem coprimeSum_zero (κ : ℕ) (S : Finset ℕ) : coprimeSum κ S 0 = 0 := by
  simp [coprimeSum]

theorem moebius_prime_mul {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ArithmeticFunction.moebius (p * m)
      = if p ∣ m then 0 else -ArithmeticFunction.moebius m := by
  split_ifs with h
  · apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
    intro hsq
    obtain ⟨k, rfl⟩ := h
    have hu : IsUnit p := hsq p ⟨k, by ring⟩
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp hu)
  · have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).mpr h
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp]
    ring

theorem coprimeSum_insert (κ : ℕ) {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {p : ℕ}
    (hp : p.Prime) (hpS : p ∉ S) (N : ℕ) :
    coprimeSum κ (insert p S) N
      = coprimeSum κ S N + ((p : ℝ) ^ κ)⁻¹ * coprimeSum κ (insert p S) (N / p) := by
  set f : ℕ → ℝ := fun n => (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ κ with hf
  set A : Finset ℕ := (Finset.Icc 1 N).filter (fun n => ∀ q ∈ S, ¬ q ∣ n) with hA
  set B : Finset ℕ := (Finset.Icc 1 (N / p)).filter (fun n => ∀ q ∈ S, ¬ q ∣ n) with hB
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero

  have h1 : A.filter (fun n => ¬ p ∣ n)
      = (Finset.Icc 1 N).filter (fun n => ∀ q ∈ insert p S, ¬ q ∣ n) := by
    rw [hA, Finset.filter_filter]
    apply Finset.filter_congr
    intro n _
    rw [Finset.forall_mem_insert]
    exact and_comm
  have h1' : B.filter (fun n => ¬ p ∣ n)
      = (Finset.Icc 1 (N / p)).filter (fun n => ∀ q ∈ insert p S, ¬ q ∣ n) := by
    rw [hB, Finset.filter_filter]
    apply Finset.filter_congr
    intro n _
    rw [Finset.forall_mem_insert]
    exact and_comm

  have h2 : A.filter (fun n => p ∣ n) = B.image (fun m => p * m) := by
    ext n
    simp only [hA, hB, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hn1, hnN⟩, hgood⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp at hn1
        · exact hm
      · rw [Nat.le_div_iff_mul_le hp.pos, mul_comm]
        exact hnN
      · intro q hq hqm
        exact hgood q hq (Dvd.dvd.mul_left hqm p)
    · rintro ⟨m, ⟨⟨hm1, hmN⟩, hgood⟩, rfl⟩
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Dvd.intro m rfl⟩
      · exact Nat.mul_pos hp.pos hm1
      · rw [Nat.le_div_iff_mul_le hp.pos, mul_comm] at hmN
        exact hmN
      · intro q hq hqpm
        rcases (hS q hq).dvd_mul.mp hqpm with h | h
        · have : q = p := (Nat.prime_dvd_prime_iff_eq (hS q hq) hp).mp h
          exact hpS (this ▸ hq)
        · exact hgood q hq h
  have hinj : Set.InjOn (fun m => p * m) (B : Set ℕ) := fun a _ b _ hab =>
    Nat.eq_of_mul_eq_mul_left hp.pos hab
  have h3 : ∑ n ∈ A.filter (fun n => p ∣ n), f n
      = -(((p : ℝ) ^ κ)⁻¹ * ∑ m ∈ B.filter (fun m => ¬ p ∣ m), f m) := by
    have h3a : ∑ m ∈ B.filter (fun m => ¬ p ∣ m), f m
        = ∑ m ∈ B, if ¬ p ∣ m then f m else 0 := Finset.sum_filter _ _
    rw [h2, Finset.sum_image hinj, h3a, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hf]
    rw [moebius_prime_mul hp m]
    by_cases h : p ∣ m
    · rw [if_pos h, if_neg (not_not.mpr h)]
      simp
    · rw [if_neg h, if_pos h]
      push_cast
      rw [mul_pow]
      field_simp
  have h4 := Finset.sum_filter_add_sum_filter_not A (fun n => p ∣ n) f
  unfold coprimeSum
  rw [← h1, ← h1']
  rw [h3] at h4
  linarith

theorem coprimeSum_bound (κ : ℕ) {θ C : ℝ}
    (hbase : ∀ x : ℝ, 1 ≤ x → |coprimeSum κ ∅ ⌊x⌋₊| ≤ C * x ^ θ)
    (hq : ∀ p : ℕ, p.Prime → (p : ℝ) ^ (-θ) / (p : ℝ) ^ κ < 1) :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∀ x : ℝ, 1 ≤ x →
      |coprimeSum κ S ⌊x⌋₊|
        ≤ C * (∏ p ∈ S, (1 - (p : ℝ) ^ (-θ) / (p : ℝ) ^ κ)⁻¹) * x ^ θ := by
  have hC : 0 ≤ C := by
    have := hbase 1 le_rfl
    rw [Real.one_rpow, mul_one] at this
    exact (abs_nonneg _).trans this
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ x hx
    simpa using hbase x hx
  | insert p S hpS ih =>
    intro hprime x hx
    have hp : p.Prime := hprime p (Finset.mem_insert_self p S)
    have hS : ∀ q ∈ S, q.Prime := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
    have ihS := ih hS
    set q : ℝ := (p : ℝ) ^ (-θ) / (p : ℝ) ^ κ with hq_def
    have hq1 : q < 1 := hq p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hq0 : 0 < q := div_pos (Real.rpow_pos_of_pos hp0 _) (pow_pos hp0 _)
    have h1q : 0 < 1 - q := by linarith
    set P : ℝ := ∏ r ∈ S, (1 - (r : ℝ) ^ (-θ) / (r : ℝ) ^ κ)⁻¹ with hP
    have hPpos : 0 < P := by
      apply Finset.prod_pos
      intro r hr
      have := hq r (hS r hr)
      exact inv_pos.mpr (by linarith)
    set Bd : ℝ := C * P with hBd
    have hBd0 : 0 ≤ Bd := by positivity
    have hinv1 : 1 ≤ (1 - q)⁻¹ := by
      rw [one_le_inv₀ h1q]
      linarith

    have claim : ∀ k : ℕ, ∀ y : ℝ, 1 ≤ y → y < 2 ^ k →
        |coprimeSum κ (insert p S) ⌊y⌋₊| ≤ Bd * (1 - q)⁻¹ * y ^ θ := by
      intro k
      induction k with
      | zero =>
        intro y hy1 hy2
        norm_num at hy2
        linarith
      | succ k ihk =>
        intro y hy1 hy2
        have hy0 : 0 < y := by linarith
        have hyθ : 0 ≤ y ^ θ := Real.rpow_nonneg hy0.le _
        have hrec := coprimeSum_insert κ hS hp hpS ⌊y⌋₊
        have hfloor : ⌊y⌋₊ / p = ⌊y / (p : ℝ)⌋₊ := (Nat.floor_div_natCast y p).symm
        rw [hfloor] at hrec
        have hS_y := ihS y hy1
        by_cases hyp : y / (p : ℝ) < 1
        ·
          have h0 : ⌊y / (p : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr hyp
          rw [h0, coprimeSum_zero, mul_zero, add_zero] at hrec
          rw [hrec]
          calc |coprimeSum κ S ⌊y⌋₊| ≤ Bd * y ^ θ := hS_y
            _ = Bd * 1 * y ^ θ := by ring
            _ ≤ Bd * (1 - q)⁻¹ * y ^ θ := by gcongr
        · rw [not_lt] at hyp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
          have hylt : y / (p : ℝ) < 2 ^ k := by
            rw [div_lt_iff₀ hp0]
            calc y < 2 ^ (k + 1) := hy2
              _ = 2 ^ k * 2 := by ring
              _ ≤ 2 ^ k * p := by gcongr
          have hih := ihk (y / p) hyp hylt
          have hdiv : (y / (p : ℝ)) ^ θ = y ^ θ * (p : ℝ) ^ (-θ) := by
            rw [Real.div_rpow hy0.le hp0.le, Real.rpow_neg hp0.le, div_eq_mul_inv]
          rw [hrec]
          have hpk : 0 < ((p : ℝ) ^ κ)⁻¹ := inv_pos.mpr (pow_pos hp0 _)
          calc |coprimeSum κ S ⌊y⌋₊
                + ((p : ℝ) ^ κ)⁻¹ * coprimeSum κ (insert p S) ⌊y / (p : ℝ)⌋₊|
              ≤ |coprimeSum κ S ⌊y⌋₊|
                + |((p : ℝ) ^ κ)⁻¹ * coprimeSum κ (insert p S) ⌊y / (p : ℝ)⌋₊| := abs_add_le _ _
            _ = |coprimeSum κ S ⌊y⌋₊|
                + ((p : ℝ) ^ κ)⁻¹ * |coprimeSum κ (insert p S) ⌊y / (p : ℝ)⌋₊| := by
                rw [abs_mul, abs_of_pos hpk]
            _ ≤ Bd * y ^ θ + ((p : ℝ) ^ κ)⁻¹ * (Bd * (1 - q)⁻¹ * (y / (p : ℝ)) ^ θ) := by
                gcongr
            _ = Bd * y ^ θ * (1 + q * (1 - q)⁻¹) := by
                rw [hdiv, hq_def]
                ring
            _ = Bd * (1 - q)⁻¹ * y ^ θ := by
                have : 1 + q * (1 - q)⁻¹ = (1 - q)⁻¹ := by
                  field_simp
                  ring
                rw [this]
                ring
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt x (one_lt_two (α := ℝ))
    have hfin := claim k x hx hk
    rw [Finset.prod_insert hpS]
    calc |coprimeSum κ (insert p S) ⌊x⌋₊| ≤ Bd * (1 - q)⁻¹ * x ^ θ := hfin
      _ = C * ((1 - q)⁻¹ * P) * x ^ θ := by rw [hBd]; ring

theorem coprime_iff_forall_primeFactors {n d : ℕ} (hd : d ≠ 0) :
    Nat.Coprime n d ↔ ∀ p ∈ d.primeFactors, ¬ p ∣ n := by
  constructor
  · intro h p hp hpn
    have hp' := Nat.mem_primeFactors.mp hp
    have := Nat.eq_one_of_dvd_coprimes h hpn hp'.2.1
    exact hp'.1.one_lt.ne' this
  · intro h
    by_contra hcon
    obtain ⟨p, hp, hpn, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcon
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd⟩) hpn

end BHB
end
end Src_BHB_MobiusAux4

section Src_BHB_Mobius

noncomputable section

namespace BHB

def mobiusF (δ : ℝ) (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, (1 - (p : ℝ) ^ (δ - 1))⁻¹

@[simp] theorem mobiusF_one (δ : ℝ) : mobiusF δ 1 = 1 := by simp [mobiusF]

theorem prime_rpow_sub_one_lt_one {δ : ℝ} (hδ : δ < 1) {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ (δ - 1) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

theorem one_le_mobiusF {δ : ℝ} (hδ : δ < 1) (d : ℕ) : 1 ≤ mobiusF δ d := by
  unfold mobiusF
  calc (1 : ℝ) = ∏ _p ∈ d.primeFactors, (1 : ℝ) := by simp
    _ ≤ ∏ p ∈ d.primeFactors, (1 - (p : ℝ) ^ (δ - 1))⁻¹ := by
        apply Finset.prod_le_prod (fun _ _ => zero_le_one)
        intro p hp
        have hp' := (Nat.mem_primeFactors.mp hp).1
        have h1 := prime_rpow_sub_one_lt_one hδ hp'
        have h2 : (0 : ℝ) < (p : ℝ) ^ (δ - 1) :=
          Real.rpow_pos_of_pos (by exact_mod_cast hp'.pos) _
        rw [one_le_inv₀ (by linarith)]
        linarith

theorem mobiusF_pos {δ : ℝ} (hδ : δ < 1) (d : ℕ) : 0 < mobiusF δ d :=
  lt_of_lt_of_le zero_lt_one (one_le_mobiusF hδ d)

theorem rpow_le_of_inv_cube_le {a c : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c) (h : (a ^ 3)⁻¹ ≤ c ^ 4) :
    a ^ ((1 / 32 : ℝ) - 1) ≤ c := by
  have ha0 : 0 < a := by linarith
  have h1 : a ^ ((1 / 32 : ℝ) - 1) ≤ a ^ (-(3 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  have hu : 0 ≤ a ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg ha0.le _
  have h2 : (a ^ (-(3 / 4) : ℝ)) ^ 4 = (a ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast (a ^ (-(3 / 4) : ℝ)) 4, ← Real.rpow_mul ha0.le,
      ← Real.rpow_natCast a 3, ← Real.rpow_neg ha0.le]
    norm_num
  have h3 : (a ^ (-(3 / 4) : ℝ)) ^ 4 ≤ c ^ 4 := by rw [h2]; exact h
  exact h1.trans ((pow_le_pow_iff_left₀ hu hc (by norm_num)).mp h3)

theorem coprimeSum_zero_eq {d : ℕ} (hd : d ≠ 0) (N : ℕ) :
    coprimeSum 0 d.primeFactors N
      = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d),
          (ArithmeticFunction.moebius n : ℝ) := by
  unfold coprimeSum
  have : (Finset.Icc 1 N).filter (fun n => ∀ p ∈ d.primeFactors, ¬ p ∣ n)
      = (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d) :=
    Finset.filter_congr fun n _ => (coprime_iff_forall_primeFactors hd).symm
  rw [this]
  exact Finset.sum_congr rfl fun n _ => by simp

theorem coprimeSum_one_eq {d : ℕ} (hd : d ≠ 0) (N : ℕ) :
    coprimeSum 1 d.primeFactors N
      = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d),
          (ArithmeticFunction.moebius n : ℝ) / n := by
  unfold coprimeSum
  have : (Finset.Icc 1 N).filter (fun n => ∀ p ∈ d.primeFactors, ¬ p ∣ n)
      = (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d) :=
    Finset.filter_congr fun n _ => (coprime_iff_forall_primeFactors hd).symm
  rw [this]
  exact Finset.sum_congr rfl fun n _ => by simp

theorem coprime_moebius_sum_le (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n d),
          (ArithmeticFunction.moebius n : ℝ)|
        ≤ C * mobiusF (1 / 32) d * x ^ (31 / 32 : ℝ) := by
  obtain ⟨C, hC, hbase⟩ := moebius_sum_base hRH
  refine ⟨C, hC, fun d hd x hx => ?_⟩
  have hd0 : d ≠ 0 := by omega
  have hbase' : ∀ y : ℝ, 1 ≤ y → |coprimeSum 0 ∅ ⌊y⌋₊| ≤ C * y ^ (31 / 32 : ℝ) := by
    intro y hy
    have := hbase y hy
    simpa [coprimeSum] using this
  have hq : ∀ p : ℕ, p.Prime → (p : ℝ) ^ (-(31 / 32) : ℝ) / (p : ℝ) ^ 0 < 1 := by
    intro p hp
    rw [pow_zero, div_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)
  have key := coprimeSum_bound 0 hbase' hq d.primeFactors
    (fun p hp => (Nat.mem_primeFactors.mp hp).1) x hx
  rw [coprimeSum_zero_eq hd0] at key
  have hprod : ∏ p ∈ d.primeFactors, (1 - (p : ℝ) ^ (-(31 / 32) : ℝ) / (p : ℝ) ^ 0)⁻¹
      = mobiusF (1 / 32) d := by
    unfold mobiusF
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [pow_zero, div_one]
    norm_num
  rw [hprod] at key
  exact key

theorem coprime_moebius_div_sum_le (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n d),
          (ArithmeticFunction.moebius n : ℝ) / n|
        ≤ C * mobiusF (1 / 32) d * x ^ (-(1 / 32) : ℝ) := by
  obtain ⟨C, hC, hbase⟩ := moebius_div_sum_base hRH
  refine ⟨C, hC, fun d hd x hx => ?_⟩
  have hd0 : d ≠ 0 := by omega
  have hbase' : ∀ y : ℝ, 1 ≤ y → |coprimeSum 1 ∅ ⌊y⌋₊| ≤ C * y ^ (-(1 / 32) : ℝ) := by
    intro y hy
    have := hbase y hy
    simpa [coprimeSum] using this
  have hpow : ∀ p : ℕ, p.Prime →
      (p : ℝ) ^ (-(-(1 / 32)) : ℝ) / (p : ℝ) ^ 1 = (p : ℝ) ^ ((1 / 32 : ℝ) - 1) := by
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [neg_neg, pow_one, Real.rpow_sub_one hp0]
  have hq : ∀ p : ℕ, p.Prime → (p : ℝ) ^ (-(-(1 / 32)) : ℝ) / (p : ℝ) ^ 1 < 1 := by
    intro p hp
    rw [hpow p hp]
    exact prime_rpow_sub_one_lt_one (by norm_num) hp
  have key := coprimeSum_bound 1 hbase' hq d.primeFactors
    (fun p hp => (Nat.mem_primeFactors.mp hp).1) x hx
  rw [coprimeSum_one_eq hd0] at key
  have hprod : ∏ p ∈ d.primeFactors, (1 - (p : ℝ) ^ (-(-(1 / 32)) : ℝ) / (p : ℝ) ^ 1)⁻¹
      = mobiusF (1 / 32) d := by
    unfold mobiusF
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hpow p (Nat.mem_primeFactors.mp hp).1]
  rw [hprod] at key
  exact key

theorem mobius_bounds_of_RH (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧
      (∀ x : ℝ, 1 ≤ x →
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)|
          ≤ C * x ^ (1 - 1 / 32 : ℝ)) ∧
      (∀ d : ℕ, 1 ≤ d → ∀ x : ℝ, 1 ≤ x →
        |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n d),
            (ArithmeticFunction.moebius n : ℝ)|
          ≤ C * mobiusF (1 / 32) d * x ^ (1 - 1 / 32 : ℝ)) ∧
      (∀ d : ℕ, 1 ≤ d → ∀ x : ℝ, 1 ≤ x →
        |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n d),
            (ArithmeticFunction.moebius n : ℝ) / n|
          ≤ C * mobiusF (1 / 32) d * x ^ (-(1 / 32) : ℝ)) := by
  obtain ⟨C₀, hC₀, h0⟩ := coprime_moebius_sum_le hRH
  obtain ⟨C₁, hC₁, h1⟩ := coprime_moebius_div_sum_le hRH
  have e : (1 - 1 / 32 : ℝ) = 31 / 32 := by norm_num
  have hF : ∀ d : ℕ, 0 < mobiusF (1 / 32) d := fun d => mobiusF_pos (by norm_num) d
  refine ⟨C₀ + C₁, by positivity, ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : 0 ≤ x ^ (31 / 32 : ℝ) := Real.rpow_nonneg (by linarith) _
    have := h0 1 le_rfl x hx
    simp only [Nat.coprime_one_right_eq_true, Finset.filter_true, mobiusF_one, mul_one] at this
    rw [e]
    calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)|
        ≤ C₀ * x ^ (31 / 32 : ℝ) := this
      _ ≤ (C₀ + C₁) * x ^ (31 / 32 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hx0
          linarith
  · intro d hd x hx
    have hx0 : 0 ≤ x ^ (31 / 32 : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [e]
    refine (h0 d hd x hx).trans ?_
    apply mul_le_mul_of_nonneg_right _ hx0
    apply mul_le_mul_of_nonneg_right _ (hF d).le
    linarith
  · intro d hd x hx
    have hx0 : 0 ≤ x ^ (-(1 / 32) : ℝ) := Real.rpow_nonneg (by linarith) _
    refine (h1 d hd x hx).trans ?_
    apply mul_le_mul_of_nonneg_right _ hx0
    apply mul_le_mul_of_nonneg_right _ (hF d).le
    linarith

end BHB

end
end Src_BHB_Mobius

section Src_BHB_MainT1_CommonDefs

open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MT

structure TameBy (F : ℝ → ℝ) (C : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 F
  zero : F 0 = 0
  bound : ∀ x : ℝ, 0 ≤ x → |F x| + |deriv F x| + |deriv (deriv F) x| ≤ C / (1 + x) ^ 4

def kapF (F : ℝ → ℝ) : ℝ := ∫ x in Set.Ioi (0 : ℝ), F x

def mom1 (F : ℝ → ℝ) : ℝ := ∫ x in Set.Ioi (0 : ℝ), F x * Real.log x

def Hsym (h : ℝ → ℝ) (x : ℝ) : ℝ := h x + h (-x)

def Mcop (d : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n d), (μ n : ℝ) / n

def MobiusHyp (C : ℝ) : Prop :=
  0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ x : ℝ, 1 ≤ x →
    |Mcop d x| ≤ C * mobiusF (1 / 32) d * x ^ (-(1 / 32) : ℝ)

theorem mobiusHyp_of_RH (hRH : RiemannHypothesis) : ∃ C : ℝ, MobiusHyp C := by
  obtain ⟨C, hC, -, -, h3⟩ := mobius_bounds_of_RH hRH
  exact ⟨C, hC, h3⟩

def LLsum (Q : ℝ → ℝ) (y kk : ℝ) (d j : ℕ) : ℝ :=
  ∑ l ∈ (Finset.Icc 1 ⌊y / kk⌋₊).filter (fun l => Nat.Coprime l d),
    (μ l : ℝ) / l * Q (Real.log (y / (kk * l)) / Real.log y) * Real.log l ^ j

def pprod (g : ℕ → ℝ) (k : ℕ) : ℝ := ∏ p ∈ k.primeFactors, (1 + g p)

def TameWt (a : ℝ) (g : ℕ → ℝ) : Prop := ∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p ≤ a / Real.sqrt p

end BHB.MT
end
end Src_BHB_MainT1_CommonDefs

section Src_BHB_MainT1_Basic

open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MT

def Xk (T : ℝ) (k : ℕ) : ℝ := k * T / (2 * π)

def L0 (T : ℝ) : ℝ := Real.log (T / (2 * π))

def xk (θ T : ℝ) (k : ℕ) : ℝ := 1 - Real.log k / Real.log (ymol θ T)

def dPpoly (x : ℝ) : ℝ := (3 - 2 * x) / 2

def PPpoly (x : ℝ) : ℝ := 3 * x ^ 2 / 4 - x ^ 3 / 6

def vp (p : ℕ) : ℝ := (p : ℝ) * Real.log p ^ 2 / ((p : ℝ) - 1) ^ 2

def Hk (w : Weight) (T : ℝ) (k m : ℕ) : ℝ := Hsym w.h (2 * π * ((m : ℝ) / k) / T)

def kap2 (m : ℕ) : ℝ := ∑ n ∈ m.divisors, Λ n * Real.log n

def S0 (w : Weight) (T : ℝ) (k : ℕ) : ℝ :=
  ∑' m : ℕ, if Nat.Coprime m k then Hk w T k m else 0

def S1 (w : Weight) (T : ℝ) (k : ℕ) : ℝ :=
  ∑' m : ℕ, if Nat.Coprime m k then Hk w T k m * Real.log m else 0

def S2 (w : Weight) (T : ℝ) (k : ℕ) : ℝ :=
  ∑' m : ℕ, if Nat.Coprime m k then Hk w T k m * kap2 m else 0

def Sp (w : Weight) (T : ℝ) (k p : ℕ) : ℝ :=
  ∑' m : ℕ, if Nat.Coprime m k then Hk w T k m * (padicValNat p m : ℝ) else 0

def Uk (w : Weight) (T : ℝ) (k l : ℕ) : ℝ :=
  ∑' m : ℕ, if Nat.Coprime m k then Hk w T k m * acoef (k * l) (l * m) else 0

def Ik (w : Weight) (θ T : ℝ) (k : ℕ) : ℝ :=
  ∑ l ∈ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun l => Nat.Coprime l k),
    (μ l : ℝ) / l * Ppoly (Real.log (ymol θ T / ((k : ℝ) * l)) / Real.log (ymol θ T))
      * Uk w T k l

def T4 (w : Weight) (θ T : ℝ) (k : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ k),
    Real.log p ^ 2 * (S0 w T k + Sp w T k p)
      * (-(1 / (p : ℝ)) * LLsum Ppoly (ymol θ T) ((k : ℝ) * p) (k * p) 0)

def Wmain (L₀ ly v : ℝ) : ℝ :=
  ((L₀ + v) ^ 2 / 2 - v * (L₀ + v)) * dPpoly (1 - v / ly) / ly
    + (L₀ + 2 * v) * Ppoly (1 - v / ly) - ly * PPpoly (1 - v / ly)

def Wprim (L₀ ly v : ℝ) : ℝ :=
  -((L₀ ^ 2 - v ^ 2) / 2) * Ppoly (1 - v / ly) - ly * (L₀ + v) * PPpoly (1 - v / ly)

def s1 (k : ℕ) : ℝ := ∑ e ∈ k.divisors, (1 + Real.log e) / e

def rho (θ T : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) / φ k * mobiusF (1 / 32) k
    * (s1 k + Real.log T * ((k : ℝ) / ymol θ T) ^ (1 / 32 : ℝ))

theorem log_ymol {T : ℝ} (hT : 0 < T) (θ : ℝ) : Real.log (ymol θ T) = θ * Real.log T := by
  unfold ymol
  exact Real.log_rpow hT θ

theorem ymol_pos {T : ℝ} (hT : 0 < T) (θ : ℝ) : 0 < ymol θ T := Real.rpow_pos_of_pos hT θ

theorem exp_log_ymol {T : ℝ} (hT : 0 < T) (θ : ℝ) : Real.exp (Real.log (ymol θ T)) = ymol θ T :=
  Real.exp_log (ymol_pos hT θ)

theorem L0_eq {T : ℝ} (hT : 0 < T) : L0 T = Real.log T - Real.log (2 * π) := by
  unfold L0
  rw [Real.log_div hT.ne' (by positivity)]

theorem Xk_pos {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) : 0 < Xk T k := by
  unfold Xk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

theorem log_Xk {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    Real.log (Xk T k) = L0 T + Real.log k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold Xk L0
  rw [mul_div_assoc, Real.log_mul hk0.ne' (by positivity)]
  ring

theorem mem_Krange {θ T : ℝ} {k : ℕ} : k ∈ Krange θ T ↔ 1 ≤ k ∧ k ≤ ⌊ymol θ T⌋₊ := by
  unfold Krange
  exact Finset.mem_Icc

theorem Ppoly_zero : Ppoly 0 = 0 := by unfold Ppoly; norm_num

theorem Ppoly_one : Ppoly 1 = 1 := by unfold Ppoly; norm_num

theorem PPpoly_zero : PPpoly 0 = 0 := by unfold PPpoly; norm_num

theorem PPpoly_one : PPpoly 1 = 7 / 12 := by unfold PPpoly; norm_num

theorem hasDerivAt_Ppoly (x : ℝ) : HasDerivAt Ppoly (dPpoly x) x := by
  have h : HasDerivAt (fun x : ℝ => (3 * x - x ^ 2) / 2)
      ((3 * 1 - (2 : ℕ) * x ^ (2 - 1) * 1) / 2) x :=
    (((hasDerivAt_id' x).const_mul 3).sub ((hasDerivAt_id' x).pow 2)).div_const 2
  have e : Ppoly = fun x : ℝ => (3 * x - x ^ 2) / 2 := rfl
  rw [e]
  convert h using 1
  unfold dPpoly
  norm_num

theorem hasDerivAt_dPpoly (x : ℝ) : HasDerivAt dPpoly (-1) x := by
  have h : HasDerivAt (fun x : ℝ => (3 - 2 * x) / 2) ((0 - 2 * 1) / 2) x :=
    ((hasDerivAt_const x (3 : ℝ)).sub ((hasDerivAt_id' x).const_mul 2)).div_const 2
  have e : dPpoly = fun x : ℝ => (3 - 2 * x) / 2 := rfl
  rw [e]
  convert h using 1
  norm_num

theorem hasDerivAt_PPpoly (x : ℝ) : HasDerivAt PPpoly (Ppoly x) x := by
  have h : HasDerivAt (fun x : ℝ => 3 * x ^ 2 / 4 - x ^ 3 / 6)
      (3 * ((2 : ℕ) * x ^ (2 - 1) * 1) / 4 - (3 : ℕ) * x ^ (3 - 1) * 1 / 6) x :=
    ((((hasDerivAt_id' x).pow 2).const_mul 3).div_const 4).sub
      (((hasDerivAt_id' x).pow 3).div_const 6)
  have e : PPpoly = fun x : ℝ => 3 * x ^ 2 / 4 - x ^ 3 / 6 := rfl
  rw [e]
  convert h using 1
  unfold Ppoly
  norm_num
  ring

theorem deriv_Ppoly : deriv Ppoly = dPpoly := funext fun x => (hasDerivAt_Ppoly x).deriv

theorem deriv_dPpoly : deriv dPpoly = fun _ => (-1 : ℝ) :=
  funext fun x => (hasDerivAt_dPpoly x).deriv

theorem contDiff_Ppoly : ContDiff ℝ 2 Ppoly := by
  unfold Ppoly
  fun_prop

theorem Ppoly_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ Ppoly x ∧ Ppoly x ≤ 1 := by
  unfold Ppoly
  constructor <;> nlinarith

theorem dPpoly_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ dPpoly x ∧ dPpoly x ≤ 3 / 2 := by
  unfold dPpoly
  constructor <;> linarith

theorem PPpoly_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ PPpoly x ∧ PPpoly x ≤ 1 := by
  unfold PPpoly
  constructor <;> nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, mul_nonneg h0 (sub_nonneg.mpr h1)]

theorem one_le_div_totient {k : ℕ} (hk : 1 ≤ k) : 1 ≤ (k : ℝ) / φ k := by
  have hφ : (0 : ℝ) < φ k := by exact_mod_cast Nat.totient_pos.mpr hk
  rw [one_le_div hφ]
  exact_mod_cast Nat.totient_le k

theorem one_le_s1 {k : ℕ} (hk : 1 ≤ k) : 1 ≤ s1 k := by
  unfold s1
  have h1 : (1 : ℕ) ∈ k.divisors := Nat.mem_divisors.mpr ⟨one_dvd k, by omega⟩
  have hnn : ∀ e ∈ k.divisors, 0 ≤ (1 + Real.log e) / (e : ℝ) := by
    intro e _
    have := Real.log_natCast_nonneg e
    positivity
  have h := Finset.single_le_sum hnn h1
  simpa using h

theorem one_le_rho {θ T : ℝ} (hT : 1 ≤ T) {k : ℕ} (hk : 1 ≤ k) : 1 ≤ rho θ T k := by
  unfold rho
  have h1 := one_le_div_totient hk
  have h2 : 1 ≤ mobiusF (1 / 32) k := one_le_mobiusF (by norm_num) k
  have h3 := one_le_s1 hk
  have hy : 0 < ymol θ T := ymol_pos (by linarith) θ
  have h4 : 0 ≤ Real.log T * ((k : ℝ) / ymol θ T) ^ (1 / 32 : ℝ) :=
    mul_nonneg (Real.log_nonneg hT) (Real.rpow_nonneg (by positivity) _)
  have h5 : 1 ≤ (k : ℝ) / φ k * mobiusF (1 / 32) k := one_le_mul_of_one_le_of_one_le h1 h2
  exact one_le_mul_of_one_le_of_one_le h5 (by linarith)

end BHB.MT
end
end Src_BHB_MainT1_Basic

section Src_BHB_MainT1_CommonMobiusC0

open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MT

theorem Mcop_of_lt_one (d : ℕ) {x : ℝ} (hx : x < 1) : Mcop d x = 0 := by
  unfold Mcop
  have h : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  rw [h]
  simp

theorem Mcop_eq_coprimeSum {d : ℕ} (hd : d ≠ 0) (x : ℝ) :
    Mcop d x = coprimeSum 1 d.primeFactors ⌊x⌋₊ :=
  (coprimeSum_one_eq hd ⌊x⌋₊).symm

theorem measurable_Mcop (d : ℕ) : Measurable (Mcop d) := by
  have h : Mcop d = (fun N : ℕ => ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d),
      (μ n : ℝ) / n) ∘ (Nat.floor : ℝ → ℕ) := by
    funext x
    rfl
  rw [h]
  exact measurable_from_nat.comp Nat.measurable_floor

theorem Mcop_mul_prime {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime) (hpd : ¬ p ∣ d) (x : ℝ) :
    Mcop (d * p) x = Mcop d x + 1 / (p : ℝ) * Mcop (d * p) (x / p) := by
  have hd0 : d ≠ 0 := by omega
  have hdp0 : d * p ≠ 0 := Nat.mul_ne_zero hd0 hp.ne_zero
  have hpf : (d * p).primeFactors = insert p d.primeFactors := by
    rw [Nat.primeFactors_mul hd0 hp.ne_zero, hp.primeFactors, Finset.union_comm,
      Finset.insert_eq]
  rw [Mcop_eq_coprimeSum hdp0, Mcop_eq_coprimeSum hdp0, Mcop_eq_coprimeSum hd0, hpf,
    coprimeSum_insert 1 (fun q hq => (Nat.mem_primeFactors.mp hq).1) hp
      (fun h => hpd (Nat.mem_primeFactors.mp h).2.1), Nat.floor_div_natCast]
  simp

namespace MC

theorem abs_Mcop_div_le {C₀ : ℝ} (hM : MobiusHyp C₀) {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 1 ≤ x) :
    |Mcop d x / x| ≤ C₀ * mobiusF (1 / 32) d * x ^ (-(1 / 32) - 1 : ℝ) := by
  have hx0 : 0 < x := by linarith
  rw [abs_div, abs_of_pos hx0, Real.rpow_sub_one hx0.ne', ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hM.2 d hd x hx) hx0.le

theorem integrableOn_bound (c : ℝ) :
    IntegrableOn (fun x : ℝ => c * x ^ (-(1 / 32) - 1 : ℝ)) (Set.Ioi 1) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _

end MC

theorem integrableOn_Mcop_div {C₀ : ℝ} (hM : MobiusHyp C₀) {d : ℕ} (hd : 1 ≤ d) :
    IntegrableOn (fun x : ℝ => Mcop d x / x) (Set.Ioi 1) := by
  refine Integrable.mono' (MC.integrableOn_bound (C₀ * mobiusF (1 / 32) d))
    ((measurable_Mcop d).div measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs]
  exact MC.abs_Mcop_div_le hM hd (le_of_lt hx)

namespace MC

theorem partial_sums_isBigO {r : ℝ} (hr : 0 < r) :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ) / k) =O[Filter.atTop]
      fun n : ℕ => (n : ℝ) ^ r := by
  have h1 : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ) / k) =O[Filter.atTop]
      fun n : ℕ => 1 + Real.log (n : ℝ) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards with n
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc ‖∑ k ∈ Finset.Icc 1 n, (μ k : ℂ) / k‖
        ≤ ∑ k ∈ Finset.Icc 1 n, ‖(μ k : ℂ) / k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 n, ((k : ℝ))⁻¹ := by
          apply Finset.sum_le_sum
          intro k _
          rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
          have hmu : ‖((μ k : ℤ) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          calc ‖((μ k : ℤ) : ℂ)‖ * ((k : ℝ))⁻¹ ≤ 1 * ((k : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_right hmu (by positivity)
            _ = ((k : ℝ))⁻¹ := one_mul _
      _ = ((harmonic n : ℚ) : ℝ) := by
          rw [harmonic_eq_sum_Icc]
          push_cast
          rfl
      _ ≤ 1 + Real.log (n : ℝ) := harmonic_le_one_add_log n
  have h2 : (fun x : ℝ => 1 + Real.log x) =O[Filter.atTop] fun x : ℝ => x ^ r := by
    apply Asymptotics.IsBigO.add
    · apply Asymptotics.IsBigO.of_bound 1
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      rw [one_mul, norm_one, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact Real.one_le_rpow hx hr.le
    · exact (isLittleO_log_rpow_atTop hr).isBigO
  exact h1.trans (h2.comp_tendsto tendsto_natCast_atTop_atTop)

end MC

theorem mul_integral_Mcop_one {s : ℝ} (hs : 0 < s) :
    (s : ℂ) * ∫ x in Set.Ioi (1 : ℝ), ((Mcop 1 x : ℝ) : ℂ) * (x : ℂ) ^ (-((s : ℂ) + 1))
      = (riemannZeta (1 + s))⁻¹ := by
  set f : ℕ → ℂ := fun n => (μ n : ℂ) / n with hf
  have hre : 1 < ((s : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re]
    linarith
  have hsum : LSeriesSummable f (s : ℂ) := by
    have h1 : LSeriesSummable (fun n => (μ n : ℂ)) ((s : ℂ) + 1) := LSeriesSummable_moebius hre
    unfold LSeriesSummable at h1 ⊢
    exact h1.congr (fun n => (term_moebius_div (s : ℂ) n).symm)
  have hL : LSeries f (s : ℂ) = (riemannZeta (1 + s))⁻¹ := by
    have h1 : LSeries f (s : ℂ) = LSeries (fun n => (μ n : ℂ)) ((s : ℂ) + 1) := by
      unfold LSeries
      exact tsum_congr (term_moebius_div (s : ℂ))
    rw [h1, LSeries_moebius_eq_inv hre, add_comm]
  have key := LSeries_eq_mul_integral f (r := s / 2) (by positivity) (s := (s : ℂ))
    (by simp only [Complex.ofReal_re]; linarith) hsum (MC.partial_sums_isBigO (by positivity))
  rw [← hL, key]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  have hM1 : ((Mcop 1 x : ℝ) : ℂ) = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, f k := by
    unfold Mcop
    simp only [Nat.coprime_one_right_eq_true, Finset.filter_true, hf]
    push_cast
    rfl
  simp only [hM1]

theorem integral_Mcop_one {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∫ x in Set.Ioi (1 : ℝ), Mcop 1 x / x = 1 := by
  set I : ℝ → ℝ := fun s => ∫ x in Set.Ioi (1 : ℝ), Mcop 1 x * x ^ (-(s + 1)) with hI

  have h1 : ∀ s : ℝ, 0 < s → ((I s : ℝ) : ℂ) = zetaInvReg (1 + (s : ℂ)) := by
    intro s hs
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hne : (1 : ℂ) + s ≠ 1 := by
      intro h
      apply hs0
      linear_combination h
    have hcast : ((I s : ℝ) : ℂ)
        = ∫ x in Set.Ioi (1 : ℝ), ((Mcop 1 x : ℝ) : ℂ) * (x : ℂ) ^ (-((s : ℂ) + 1)) := by
      rw [hI]
      simp only
      rw [← integral_complex_ofReal]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_trans zero_lt_one hx)
      simp only
      rw [Complex.ofReal_mul, Complex.ofReal_cpow hx0]
      push_cast
      rfl
    rw [zetaInvReg_of_ne hne, hcast, mul_inv, ← mul_integral_Mcop_one hs, add_sub_cancel_left,
      ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]

  have h2 : Filter.Tendsto I (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x in Set.Ioi (1 : ℝ), Mcop 1 x / x)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ => C₀ * mobiusF (1 / 32) 1 * x ^ (-(1 / 32) - 1 : ℝ))
    · exact Filter.Eventually.of_forall fun s =>
        ((measurable_Mcop 1).mul (measurable_id.pow_const _)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
      have hx0 : (0 : ℝ) < x := by linarith
      have hs' : (0 : ℝ) < s := hs
      have hpow : x ^ (-(s + 1)) ≤ x⁻¹ := by
        rw [← Real.rpow_neg_one x]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have hpow0 : 0 ≤ x ^ (-(s + 1)) := Real.rpow_nonneg hx0.le _
      calc ‖Mcop 1 x * x ^ (-(s + 1))‖ = |Mcop 1 x| * x ^ (-(s + 1)) := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow0]
        _ ≤ |Mcop 1 x| * x⁻¹ := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ = |Mcop 1 x / x| := by rw [abs_div, abs_of_pos hx0, div_eq_mul_inv]
        _ ≤ _ := MC.abs_Mcop_div_le hM le_rfl hx1
    · exact MC.integrableOn_bound _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx
      have hc : ContinuousAt (fun s : ℝ => Mcop 1 x * x ^ (-(s + 1))) 0 :=
        continuousAt_const.mul
          (continuousAt_const.rpow (by fun_prop) (Or.inl hx0.ne'))
      have ht := hc.tendsto
      simp only [zero_add, Real.rpow_neg_one] at ht
      rw [div_eq_mul_inv]
      exact ht.mono_left nhdsWithin_le_nhds
  have h3 : Filter.Tendsto (fun s : ℝ => zetaInvReg (1 + (s : ℂ))) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 1) := by
    have hc : ContinuousAt (fun s : ℝ => zetaInvReg (1 + (s : ℂ))) 0 := by
      apply ContinuousAt.comp (g := zetaInvReg) (f := fun s : ℝ => (1 : ℂ) + (s : ℂ))
      · simpa using continuousAt_zetaInvReg_one
      · fun_prop
    have ht := hc.tendsto
    simp only [Complex.ofReal_zero, add_zero, zetaInvReg_one] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have h4 : Filter.Tendsto (fun s : ℝ => ((I s : ℝ) : ℂ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((∫ x in Set.Ioi (1 : ℝ), Mcop 1 x / x : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp h2
  have h5 : Filter.Tendsto (fun s : ℝ => ((I s : ℝ) : ℂ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 1) := by
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (h1 s hs).symm
  have h6 := tendsto_nhds_unique h4 h5
  exact_mod_cast h6

namespace MC

theorem div_totient_eq_prod {d : ℕ} (hd : d ≠ 0) :
    (d : ℝ) / φ d = ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have h := Nat.totient_eq_mul_prod_factors d
  have h' : ((φ d : ℕ) : ℝ) = d * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h2 := congrArg (fun q : ℚ => (q : ℝ)) h
    simpa using h2
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [h', Finset.prod_inv_distrib, div_mul_eq_div_div, div_self hd', one_div]

theorem integral_Mcop_mul_prime {C₀ : ℝ} (hM : MobiusHyp C₀) {d p : ℕ} (hd : 1 ≤ d)
    (hp : p.Prime) (hpd : ¬ p ∣ d) :
    (∫ x in Set.Ioi (1 : ℝ), Mcop (d * p) x / x) * (1 - (p : ℝ)⁻¹)
      = ∫ x in Set.Ioi (1 : ℝ), Mcop d x / x := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hdp : 1 ≤ d * p := Nat.mul_pos hd hp.pos
  have hi1 := integrableOn_Mcop_div hM hd
  have hi2 := integrableOn_Mcop_div hM hdp
  set g : ℝ → ℝ := fun t => Mcop (d * p) t / t with hg

  have hshift : ∫ x in Set.Ioi (1 : ℝ), g ((p : ℝ)⁻¹ * x)
      = (p : ℝ) * ∫ x in Set.Ioi (1 : ℝ), g x := by
    rw [integral_comp_mul_left_Ioi g 1 (inv_pos.mpr hp0), mul_one, inv_inv, smul_eq_mul]
    congr 1
    have hIci : ∫ x in Set.Ioi (1 : ℝ), g x = ∫ x in Set.Ici (1 : ℝ), g x :=
      integral_Ici_eq_integral_Ioi.symm
    rw [hIci]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · intro x hx
      exact lt_of_lt_of_le (inv_lt_one_of_one_lt₀ hp1) hx
    · intro x hx
      have hx1 : x < 1 := not_le.mp hx.2
      simp only [hg, Mcop_of_lt_one _ hx1, zero_div]
  have hpt : ∀ x ∈ Set.Ioi (1 : ℝ),
      g x = Mcop d x / x + (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * g ((p : ℝ)⁻¹ * x)) := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_trans zero_lt_one hx).ne'
    simp only [hg]
    rw [Mcop_mul_prime hd hp hpd x]
    rw [show x / (p : ℝ) = (p : ℝ)⁻¹ * x by ring]
    field_simp
  have hi3 : IntegrableOn (fun x : ℝ => (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * g ((p : ℝ)⁻¹ * x)))
      (Set.Ioi 1) := by
    refine (hi2.sub hi1).congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    rw [hpt x hx]
    ring
  have hmain : ∫ x in Set.Ioi (1 : ℝ), g x
      = (∫ x in Set.Ioi (1 : ℝ), Mcop d x / x)
        + (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * ((p : ℝ) * ∫ x in Set.Ioi (1 : ℝ), g x)) := by
    calc ∫ x in Set.Ioi (1 : ℝ), g x
        = ∫ x in Set.Ioi (1 : ℝ),
            (Mcop d x / x + (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * g ((p : ℝ)⁻¹ * x))) :=
          setIntegral_congr_fun measurableSet_Ioi hpt
      _ = (∫ x in Set.Ioi (1 : ℝ), Mcop d x / x)
            + ∫ x in Set.Ioi (1 : ℝ), (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * g ((p : ℝ)⁻¹ * x)) :=
          integral_add hi1 hi3
      _ = _ := by rw [integral_const_mul, integral_const_mul, hshift]
  have hp' : (p : ℝ) ≠ 0 := hp0.ne'
  have e : (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * ((p : ℝ) * ∫ x in Set.Ioi (1 : ℝ), g x))
      = (p : ℝ)⁻¹ * ∫ x in Set.Ioi (1 : ℝ), g x := by
    field_simp
  rw [e] at hmain
  linear_combination hmain

theorem integral_Mcop_prod {C₀ : ℝ} (hM : MobiusHyp C₀) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    ∫ x in Set.Ioi (1 : ℝ), Mcop (∏ p ∈ S, p) x / x = ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
  induction S using Finset.induction_on with
  | empty => simpa using integral_Mcop_one hM
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hd : 1 ≤ ∏ q ∈ S, q :=
      Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun q hq => (hS' q hq).ne_zero)
    have hpd : ¬ p ∣ ∏ q ∈ S, q := by
      intro h
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
      have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS' q hq)).mp hpq
      exact hpS (hpq' ▸ hq)
    have key := integral_Mcop_mul_prime hM hd hp hpd
    rw [ih hS'] at key
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hne : (1 - (p : ℝ)⁻¹) ≠ 0 := by
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      linarith
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS, mul_comm p, ← key,
      mul_comm _ (1 - (p : ℝ)⁻¹), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end MC

theorem integral_Mcop_div {C₀ : ℝ} (hM : MobiusHyp C₀) {d : ℕ} (hd : 1 ≤ d) :
    ∫ x in Set.Ioi (1 : ℝ), Mcop d x / x = (d : ℝ) / φ d := by
  have hd0 : d ≠ 0 := by omega
  have hpr : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hrad : (∏ p ∈ d.primeFactors, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hpr p hp).ne_zero
  have hM' : ∀ x : ℝ, Mcop d x = Mcop (∏ p ∈ d.primeFactors, p) x := by
    intro x
    rw [Mcop_eq_coprimeSum hd0, Mcop_eq_coprimeSum hrad, Nat.primeFactors_prod hpr]
  simp_rw [hM']
  rw [MC.integral_Mcop_prod hM _ hpr, MC.div_totient_eq_prod hd0]

end BHB.MT
end
end Src_BHB_MainT1_CommonMobiusC0

section Src_BHB_MainT1_CommonMobius

open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MT

theorem sum_moebius_div_eq_integral (d : ℕ) {z : ℝ} (hz : 1 ≤ z) {G : ℝ → ℝ}
    (hG : ContDiff ℝ 1 G) :
    ∑ n ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun n => Nat.Coprime n d), (μ n : ℝ) / n * G (Real.log n)
      = G (Real.log z) * Mcop d z - ∫ x in (1 : ℝ)..z, Mcop d x * deriv G (Real.log x) / x := by
  set c : ℕ → ℝ := fun n => if Nat.Coprime n d then (μ n : ℝ) / n else 0 with hc
  set f : ℝ → ℝ := fun t => G (Real.log t) with hf
  have hc0 : c 0 = 0 := by simp [hc]
  have hIcc : ∀ N : ℕ, Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    intro N
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hA : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = Mcop d t := by
    intro t
    unfold Mcop
    rw [Finset.sum_filter, hIcc, Finset.sum_insert (by simp), hc0, zero_add]
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt f (deriv G (Real.log t) * t⁻¹) t := by
    intro t ht
    have h1 : HasDerivAt G (deriv G (Real.log t)) (Real.log t) :=
      (hG.differentiable (by norm_num)).differentiableAt.hasDerivAt
    exact h1.comp t (Real.hasDerivAt_log ht.ne')
  have hf_diff : ∀ t ∈ Set.Icc 1 z, DifferentiableAt ℝ f t := fun t ht =>
    (hderiv t (lt_of_lt_of_le zero_lt_one ht.1)).differentiableAt
  have hf_int : IntegrableOn (deriv f) (Set.Icc 1 z) := by
    have hne : ∀ t ∈ Set.Icc 1 z, t ≠ 0 := fun t ht => (lt_of_lt_of_le zero_lt_one ht.1).ne'
    have hcont : ContinuousOn (fun t : ℝ => deriv G (Real.log t) * t⁻¹) (Set.Icc 1 z) := by
      apply ContinuousOn.mul
      · exact (hG.continuous_deriv le_rfl).comp_continuousOn
          (Real.continuousOn_log.mono fun t ht => hne t ht)
      · exact continuousOn_inv₀.mono fun t ht => hne t ht
    exact hcont.integrableOn_Icc.congr_fun
      (fun t ht => ((hderiv t (lt_of_lt_of_le zero_lt_one ht.1)).deriv).symm) measurableSet_Icc
  have key := sum_mul_eq_sub_integral_mul₀ c hc0 z hf_diff hf_int
  rw [hIcc, Finset.sum_insert (by simp), hc0, mul_zero, zero_add, ← hIcc, hA] at key
  have hL : ∑ n ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun n => Nat.Coprime n d),
      (μ n : ℝ) / n * G (Real.log n) = ∑ k ∈ Finset.Icc 1 ⌊z⌋₊, f k * c k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hc, hf]
    split_ifs
    · ring
    · ring
  rw [hL, key, intervalIntegral.integral_of_le hz]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp only
  rw [hA, (hderiv t (lt_trans zero_lt_one ht.1)).deriv]
  ring

theorem integral_rpow_tail {z : ℝ} (hz : 1 ≤ z) :
    IntegrableOn (fun x : ℝ => x ^ (-(1 / 32) - 1 : ℝ)) (Set.Ioi z) ∧
    ∫ x in Set.Ioi z, x ^ (-(1 / 32) - 1 : ℝ) = 32 * z ^ (-(1 / 32) : ℝ) := by
  have hz0 : 0 < z := by linarith
  refine ⟨integrableOn_Ioi_rpow_of_lt (by norm_num) hz0, ?_⟩
  rw [integral_Ioi_rpow_of_lt (by norm_num) hz0]
  have e : (-(1 / 32) - 1 + 1 : ℝ) = -(1 / 32) := by norm_num
  rw [e]
  ring

namespace MO

theorem hasDerivAt_prim {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => -((32 * Real.log x + 1024) * x ^ (-(1 / 32) : ℝ)))
      (x ^ (-(1 / 32) - 1 : ℝ) * Real.log x) x := by
  have h1 : HasDerivAt (fun x : ℝ => 32 * Real.log x + 1024) (32 * x⁻¹) x :=
    ((Real.hasDerivAt_log hx.ne').const_mul 32).add_const 1024
  have h2 : HasDerivAt (fun x : ℝ => x ^ (-(1 / 32) : ℝ))
      (-(1 / 32) * x ^ (-(1 / 32) - 1 : ℝ)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h3 := (h1.fun_mul h2).fun_neg
  refine h3.congr_deriv ?_
  rw [Real.rpow_sub_one hx.ne']
  field_simp
  ring

theorem tendsto_prim :
    Filter.Tendsto (fun x : ℝ => -((32 * Real.log x + 1024) * x ^ (-(1 / 32) : ℝ)))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 32 : ℝ)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
  have h2 : Filter.Tendsto (fun x : ℝ => x ^ (-(1 / 32) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h3 : Filter.Tendsto
      (fun x : ℝ => -(32 * (Real.log x / x ^ (1 / 32 : ℝ)) + 1024 * x ^ (-(1 / 32) : ℝ)))
      Filter.atTop (nhds (-(32 * 0 + 1024 * 0))) :=
    ((h1.const_mul 32).add (h2.const_mul 1024)).neg
  have e : (-(32 * 0 + 1024 * 0) : ℝ) = 0 := by norm_num
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_neg hx.le]
  ring

end MO

theorem integral_rpow_log :
    IntegrableOn (fun x : ℝ => x ^ (-(1 / 32) - 1 : ℝ) * Real.log x) (Set.Ioi 1) ∧
    ∫ x in Set.Ioi (1 : ℝ), x ^ (-(1 / 32) - 1 : ℝ) * Real.log x = 1024 := by
  have hcont : ContinuousWithinAt
      (fun x : ℝ => -((32 * Real.log x + 1024) * x ^ (-(1 / 32) : ℝ))) (Set.Ici 1) 1 :=
    (MO.hasDerivAt_prim zero_lt_one).continuousAt.continuousWithinAt
  have hder : ∀ x ∈ Set.Ioi (1 : ℝ),
      HasDerivAt (fun x : ℝ => -((32 * Real.log x + 1024) * x ^ (-(1 / 32) : ℝ)))
        (x ^ (-(1 / 32) - 1 : ℝ) * Real.log x) x :=
    fun x hx => MO.hasDerivAt_prim (lt_trans zero_lt_one hx)
  have hpos : ∀ x ∈ Set.Ioi (1 : ℝ), 0 ≤ x ^ (-(1 / 32) - 1 : ℝ) * Real.log x :=
    fun x hx => mul_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one hx).le _)
      (Real.log_nonneg (le_of_lt hx))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hder hpos MO.tendsto_prim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hder hpos MO.tendsto_prim]
  simp

namespace MO

theorem abs_deriv_sub_le {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) {B L : ℝ}
    (hB : ∀ v ∈ Set.Icc 0 L, |deriv (deriv G) v| ≤ B) {v : ℝ} (hv : v ∈ Set.Icc 0 L) :
    |deriv G v - deriv G 0| ≤ B * v := by
  have hd : Differentiable ℝ (deriv G) := hG.differentiable_deriv_two
  have h0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hv.1.trans hv.2⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv G) (s := Set.Icc 0 L)
    (fun x _ => hd x) (fun x hx => by rw [Real.norm_eq_abs]; exact hB x hx) (convex_Icc 0 L) h0 hv
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hv.1] at h

theorem mobius_moment_explicit {C₀ : ℝ} (hM : MobiusHyp C₀) {d : ℕ} (hd : 1 ≤ d) {z : ℝ}
    (hz : 1 ≤ z) {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) {B : ℝ}
    (hB : ∀ v ∈ Set.Icc 0 (Real.log z), |deriv (deriv G) v| ≤ B) :
    |∑ n ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun n => Nat.Coprime n d), (μ n : ℝ) / n * G (Real.log n)
        - (-(deriv G 0) * ((d : ℝ) / φ d) + G (Real.log z) * Mcop d z)|
      ≤ 1024 * C₀ * mobiusF (1 / 32) d * (|deriv G 0| * z ^ (-(1 / 32) : ℝ) + B) := by
  have hC₀ : 0 < C₀ := hM.1
  have hF : 0 < mobiusF (1 / 32) d := mobiusF_pos (by norm_num) d
  have hlogz : 0 ≤ Real.log z := Real.log_nonneg hz
  have hz0 : 0 < z := by linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hlogz⟩)
  set K : ℝ := C₀ * mobiusF (1 / 32) d with hK
  have hK0 : 0 < K := mul_pos hC₀ hF

  have hint : IntegrableOn (fun x : ℝ => Mcop d x / x) (Set.Ioi 1) := integrableOn_Mcop_div hM hd
  have hint_z : IntegrableOn (fun x : ℝ => Mcop d x / x) (Set.Ioi z) :=
    hint.mono_set (Set.Ioi_subset_Ioi hz)
  have hint_c : IntegrableOn (fun x : ℝ => Mcop d x / x) (Set.Ioc 1 z) :=
    hint.mono_set Set.Ioc_subset_Ioi_self

  have hsplit : (d : ℝ) / φ d
      = (∫ x in Set.Ioc 1 z, Mcop d x / x) + ∫ x in Set.Ioi z, Mcop d x / x := by
    rw [← integral_Mcop_div hM hd, ← Set.Ioc_union_Ioi_eq_Ioi hz]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_c hint_z

  set R : ℝ → ℝ := fun x => deriv G (Real.log x) - deriv G 0 with hR
  have hRle : ∀ x ∈ Set.Ioc 1 z, |R x| ≤ B * Real.log x := by
    intro x hx
    exact abs_deriv_sub_le hG hB
      ⟨Real.log_nonneg hx.1.le, Real.log_le_log (lt_trans zero_lt_one hx.1) hx.2⟩
  have hR_int : IntegrableOn (fun x : ℝ => Mcop d x / x * R x) (Set.Ioc 1 z) := by
    have hRc : ContinuousOn R (Set.Icc 1 z) := by
      apply ContinuousOn.sub _ continuousOn_const
      exact (hG.continuous_deriv (by norm_num)).comp_continuousOn
        (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le zero_lt_one ht.1).ne')
    have h1 : IntegrableOn (fun x : ℝ => Mcop d x / x) (Set.Icc 1 z) :=
      (integrableOn_Icc_iff_integrableOn_Ioc (by simp)).mpr hint_c
    exact (h1.mul_continuousOn hRc isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hI : ∫ x in (1 : ℝ)..z, Mcop d x * deriv G (Real.log x) / x
      = deriv G 0 * (∫ x in Set.Ioc 1 z, Mcop d x / x)
        + ∫ x in Set.Ioc 1 z, Mcop d x / x * R x := by
    rw [intervalIntegral.integral_of_le hz, ← integral_const_mul,
      ← integral_add (hint_c.const_mul _) hR_int]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x _
    simp only [hR]
    ring
  rw [sum_moebius_div_eq_integral d hz (hG.of_le (by norm_num)), hI, hsplit]
  have e : G (Real.log z) * Mcop d z
        - (deriv G 0 * (∫ x in Set.Ioc 1 z, Mcop d x / x)
          + ∫ x in Set.Ioc 1 z, Mcop d x / x * R x)
        - (-(deriv G 0) * ((∫ x in Set.Ioc 1 z, Mcop d x / x)
          + ∫ x in Set.Ioi z, Mcop d x / x) + G (Real.log z) * Mcop d z)
      = deriv G 0 * (∫ x in Set.Ioi z, Mcop d x / x)
        - ∫ x in Set.Ioc 1 z, Mcop d x / x * R x := by ring
  rw [e]

  have hb1 : |∫ x in Set.Ioi z, Mcop d x / x| ≤ K * (32 * z ^ (-(1 / 32) : ℝ)) := by
    obtain ⟨hi, hv⟩ := integral_rpow_tail hz
    rw [← hv, ← integral_const_mul, ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hi.const_mul K)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs]
    exact MC.abs_Mcop_div_le hM hd (hz.trans (le_of_lt hx))
  have hb2 : |∫ x in Set.Ioc 1 z, Mcop d x / x * R x| ≤ K * B * 1024 := by
    obtain ⟨hi, hv⟩ := integral_rpow_log
    have hi' : IntegrableOn
        (fun x : ℝ => K * B * (x ^ (-(1 / 32) - 1 : ℝ) * Real.log x)) (Set.Ioi 1) :=
      hi.const_mul _
    calc |∫ x in Set.Ioc 1 z, Mcop d x / x * R x|
        ≤ ∫ x in Set.Ioc 1 z, K * B * (x ^ (-(1 / 32) - 1 : ℝ) * Real.log x) := by
          rw [← Real.norm_eq_abs]
          apply norm_integral_le_of_norm_le (hi'.mono_set Set.Ioc_subset_Ioi_self)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          rw [Real.norm_eq_abs, abs_mul]
          have h1 := MC.abs_Mcop_div_le hM hd (le_of_lt hx.1)
          have h2 := hRle x hx
          have hx0 : 0 ≤ x ^ (-(1 / 32) - 1 : ℝ) :=
            Real.rpow_nonneg (lt_trans zero_lt_one hx.1).le _
          calc |Mcop d x / x| * |R x| ≤ (K * x ^ (-(1 / 32) - 1 : ℝ)) * (B * Real.log x) :=
                mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hK0.le hx0)
            _ = K * B * (x ^ (-(1 / 32) - 1 : ℝ) * Real.log x) := by ring
      _ ≤ ∫ x in Set.Ioi 1, K * B * (x ^ (-(1 / 32) - 1 : ℝ) * Real.log x) := by
          apply setIntegral_mono_set hi' _ Set.Ioc_subset_Ioi_self.eventuallyLE
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 ≤ x ^ (-(1 / 32) - 1 : ℝ) :=
            Real.rpow_nonneg (lt_trans zero_lt_one hx).le _
          exact mul_nonneg (mul_nonneg hK0.le hB0)
            (mul_nonneg hx0 (Real.log_nonneg (le_of_lt hx)))
      _ = K * B * 1024 := by rw [integral_const_mul, hv]
  have hzp : 0 ≤ z ^ (-(1 / 32) : ℝ) := Real.rpow_nonneg hz0.le _
  calc |deriv G 0 * (∫ x in Set.Ioi z, Mcop d x / x) - ∫ x in Set.Ioc 1 z, Mcop d x / x * R x|
      ≤ |deriv G 0| * |∫ x in Set.Ioi z, Mcop d x / x|
        + |∫ x in Set.Ioc 1 z, Mcop d x / x * R x| := by
        rw [← abs_mul]
        exact abs_sub _ _
    _ ≤ |deriv G 0| * (K * (32 * z ^ (-(1 / 32) : ℝ))) + K * B * 1024 :=
        add_le_add (mul_le_mul_of_nonneg_left hb1 (abs_nonneg _)) hb2
    _ ≤ 1024 * K * (|deriv G 0| * z ^ (-(1 / 32) : ℝ) + B) := by
        have h : 0 ≤ K * (|deriv G 0| * z ^ (-(1 / 32) : ℝ)) :=
          mul_nonneg hK0.le (mul_nonneg (abs_nonneg _) hzp)
        nlinarith
    _ = 1024 * C₀ * mobiusF (1 / 32) d * (|deriv G 0| * z ^ (-(1 / 32) : ℝ) + B) := by
        rw [hK]
        ring

end MO

namespace MO

theorem deriv_mul_pow_zero {q q1 q2 : ℝ → ℝ} (h1 : ∀ v, HasDerivAt q (q1 v) v)
    (h2 : ∀ v, HasDerivAt q1 (q2 v) v) :
    deriv (fun v => q v * v ^ 0) = q1 ∧ deriv (deriv (fun v => q v * v ^ 0)) = q2 := by
  have e : (fun v => q v * v ^ 0) = q := by
    funext v
    rw [pow_zero, mul_one]
  have e1 : deriv q = q1 := funext fun v => (h1 v).deriv
  rw [e, e1]
  exact ⟨rfl, funext fun v => (h2 v).deriv⟩

theorem deriv_mul_pow_one {q q1 q2 : ℝ → ℝ} (h1 : ∀ v, HasDerivAt q (q1 v) v)
    (h2 : ∀ v, HasDerivAt q1 (q2 v) v) :
    deriv (fun v => q v * v ^ 1) = (fun v => q1 v * v + q v) ∧
    deriv (deriv (fun v => q v * v ^ 1)) = fun v => q2 v * v + 2 * q1 v := by
  have e : (fun v => q v * v ^ 1) = fun v => q v * v := by
    funext v
    rw [pow_one]
  have e1 : deriv (fun v => q v * v) = fun v => q1 v * v + q v := by
    funext v
    have h := (h1 v).fun_mul (hasDerivAt_id' v)
    exact h.deriv.trans (by ring)
  rw [e, e1]
  refine ⟨rfl, ?_⟩
  funext v
  have h := ((h2 v).fun_mul (hasDerivAt_id' v)).fun_add (h1 v)
  exact h.deriv.trans (by ring)

theorem deriv_mul_pow_two {q q1 q2 : ℝ → ℝ} (h1 : ∀ v, HasDerivAt q (q1 v) v)
    (h2 : ∀ v, HasDerivAt q1 (q2 v) v) :
    deriv (fun v => q v * v ^ 2) = (fun v => q1 v * v ^ 2 + 2 * q v * v) ∧
    deriv (deriv (fun v => q v * v ^ 2))
      = fun v => q2 v * v ^ 2 + 4 * q1 v * v + 2 * q v := by
  have hp : ∀ v : ℝ, HasDerivAt (fun v : ℝ => v ^ 2) (2 * v) v := by
    intro v
    have h := hasDerivAt_pow 2 v
    simpa using h
  have e1 : deriv (fun v => q v * v ^ 2) = fun v => q1 v * v ^ 2 + 2 * q v * v := by
    funext v
    have h := (h1 v).fun_mul (hp v)
    exact h.deriv.trans (by ring)
  rw [e1]
  refine ⟨rfl, ?_⟩
  funext v
  have h := ((h2 v).fun_mul (hp v)).fun_add
    (((h1 v).const_mul 2).fun_mul (hasDerivAt_id' v))
  exact h.deriv.trans (by ring)

theorem LLsum_eq_sum (Q : ℝ → ℝ) {y kk : ℝ} (hy : 0 < y) (hkk : 0 < kk) (d j : ℕ) :
    LLsum Q y kk d j = ∑ n ∈ (Finset.Icc 1 ⌊y / kk⌋₊).filter (fun n => Nat.Coprime n d),
      (μ n : ℝ) / n * (Q (Real.log (y / kk) / Real.log y - Real.log n / Real.log y)
        * Real.log n ^ j) := by
  unfold LLsum
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).1
  have hl0 : (l : ℝ) ≠ 0 := by
    have : (0 : ℝ) < l := by exact_mod_cast hl1
    exact this.ne'
  have e : Real.log (y / (kk * l)) / Real.log y
      = Real.log (y / kk) / Real.log y - Real.log l / Real.log y := by
    rw [← div_div, Real.log_div (div_pos hy hkk).ne' hl0, sub_div]
  rw [e]
  ring

theorem final_le {C₀ F B S E : ℝ} (hC₀ : 0 ≤ C₀) (hF : 0 ≤ F) (hE : E ≤ 7 * (B * S)) :
    1024 * C₀ * F * E ≤ 7168 * C₀ * B * F * S := by
  calc 1024 * C₀ * F * E ≤ 1024 * C₀ * F * (7 * (B * S)) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = 7168 * C₀ * B * F * S := by ring

end MO

theorem LLsum_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ A : ℝ, ∀ (Q : ℝ → ℝ) (B : ℝ),
    ContDiff ℝ 2 Q → Q 0 = 0 →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, |Q x| + |deriv Q x| + |deriv (deriv Q) x| ≤ B) →
    ∀ y : ℝ, 2 ≤ y → ∀ kk : ℝ, 1 ≤ kk → kk ≤ y → ∀ d : ℕ, 1 ≤ d →
      |LLsum Q y kk d 0
          - (d : ℝ) / φ d * deriv Q (Real.log (y / kk) / Real.log y) / Real.log y|
        ≤ A * B * mobiusF (1 / 32) d
            * ((kk / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2) ∧
      |LLsum Q y kk d 1 + (d : ℝ) / φ d * Q (Real.log (y / kk) / Real.log y)|
        ≤ A * B * mobiusF (1 / 32) d * ((kk / y) ^ (1 / 32 : ℝ) + 1 / Real.log y) ∧
      |LLsum Q y kk d 2| ≤ A * B * mobiusF (1 / 32) d := by
  refine ⟨7168 * C₀, ?_⟩
  intro Q B hQ hQ0 hQB y hy kk hkk hkky d hd
  have hC₀ : 0 < C₀ := hM.1
  have hF : 0 < mobiusF (1 / 32) d := mobiusF_pos (by norm_num) d
  have hy0 : 0 < y := by linarith
  have hkk0 : 0 < kk := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  set ly := Real.log y with hly_def
  set z := y / kk with hz_def
  have hz : 1 ≤ z := (one_le_div hkk0).mpr hkky
  have hz0 : 0 < z := by linarith
  have hlogz : 0 ≤ Real.log z := Real.log_nonneg hz
  have hzy : Real.log z ≤ ly := Real.log_le_log hz0 (div_le_self hy0.le hkk)
  set x := Real.log z / ly with hx_def
  have hx0 : 0 ≤ x := div_nonneg hlogz hly.le
  have hx1 : x ≤ 1 := (div_le_one hly).mpr hzy
  have hQb : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |Q u| ≤ B ∧ |deriv Q u| ≤ B ∧ |deriv (deriv Q) u| ≤ B := by
    intro u hu
    have h := hQB u hu
    have a1 := abs_nonneg (Q u)
    have a2 := abs_nonneg (deriv Q u)
    have a3 := abs_nonneg (deriv (deriv Q) u)
    exact ⟨by linarith, by linarith, by linarith⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hQb 0 ⟨le_rfl, zero_le_one⟩).1
  have hzpow : z ^ (-(1 / 32) : ℝ) = (kk / y) ^ (1 / 32 : ℝ) := by
    rw [Real.rpow_neg hz0.le, ← Real.inv_rpow hz0.le, hz_def, inv_div]
  have ht0 : 0 ≤ (kk / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (div_nonneg hkk0.le hy0.le) _

  set q : ℝ → ℝ := fun v => Q (x - v / ly) with hq
  set q1 : ℝ → ℝ := fun v => -(deriv Q (x - v / ly) / ly) with hq1
  set q2 : ℝ → ℝ := fun v => deriv (deriv Q) (x - v / ly) / ly ^ 2 with hq2
  have hin : ∀ v : ℝ, HasDerivAt (fun v : ℝ => x - v / ly) (-(1 / ly)) v := fun v =>
    ((hasDerivAt_id' v).div_const ly).const_sub x
  have h1 : ∀ v, HasDerivAt q (q1 v) v := by
    intro v
    have hQ' : HasDerivAt Q (deriv Q (x - v / ly)) (x - v / ly) :=
      (hQ.differentiable (by norm_num)).differentiableAt.hasDerivAt
    exact (hQ'.comp v (hin v)).congr_deriv (by simp only [hq1]; ring)
  have h2 : ∀ v, HasDerivAt q1 (q2 v) v := by
    intro v
    have hQ'' : HasDerivAt (deriv Q) (deriv (deriv Q) (x - v / ly)) (x - v / ly) :=
      hQ.differentiable_deriv_two.differentiableAt.hasDerivAt
    have h := ((hQ''.comp v (hin v)).div_const ly).fun_neg
    have e : -(deriv (deriv Q) (x - v / ly) * -(1 / ly) / ly) = q2 v := by
      simp only [hq2]
      ring
    exact h.congr_deriv e
  have hmem : ∀ v ∈ Set.Icc 0 (Real.log z),
      x - v / ly ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ v / ly ∧ v / ly ≤ 1 := by
    intro v hv
    have hv1 : 0 ≤ v / ly := div_nonneg hv.1 hly.le
    have hv2 : v / ly ≤ x := div_le_div_of_nonneg_right hv.2 hly.le
    exact ⟨⟨by linarith, by linarith⟩, hv1, by linarith⟩
  have hGc : ∀ j : ℕ, ContDiff ℝ 2 (fun v : ℝ => q v * v ^ j) := by
    intro j
    exact (hQ.comp (contDiff_const.sub (contDiff_id.div_const ly))).mul (contDiff_id.pow j)
  have hGz : ∀ j : ℕ, q (Real.log z) * Real.log z ^ j = 0 := by
    intro j
    simp only [hq, hx_def, sub_self, hQ0, zero_mul]
  have hLL : ∀ j : ℕ, LLsum Q y kk d j
      = ∑ n ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun n => Nat.Coprime n d),
          (μ n : ℝ) / n * (q (Real.log n) * Real.log n ^ j) :=
    fun j => MO.LLsum_eq_sum Q hy0 hkk0 d j
  refine ⟨?_, ?_, ?_⟩
  ·
    obtain ⟨e1, e2⟩ := MO.deriv_mul_pow_zero h1 h2
    have hB' : ∀ v ∈ Set.Icc 0 (Real.log z),
        |deriv (deriv (fun v : ℝ => q v * v ^ 0)) v| ≤ B / ly ^ 2 := by
      intro v hv
      rw [e2]
      simp only [hq2]
      rw [abs_div, abs_of_pos (pow_pos hly 2)]
      exact div_le_div_of_nonneg_right (hQb _ (hmem v hv).1).2.2 (pow_pos hly 2).le
    have e0 : deriv (fun v : ℝ => q v * v ^ 0) 0 = -(deriv Q x / ly) := by
      rw [e1]
      simp only [hq1, zero_div, sub_zero]
    have key := MO.mobius_moment_explicit hM hd hz (hGc 0) hB'
    rw [← hLL 0, hGz 0, e0] at key
    have e : LLsum Q y kk d 0 - (-(-(deriv Q x / ly)) * ((d : ℝ) / φ d) + 0 * Mcop d z)
        = LLsum Q y kk d 0 - (d : ℝ) / φ d * deriv Q x / ly := by ring
    rw [e, abs_neg, abs_div, abs_of_pos hly, hzpow] at key
    refine key.trans (MO.final_le hC₀.le hF.le ?_)
    have hQx := (hQb x ⟨hx0, hx1⟩).2.1
    have h3 : |deriv Q x| / ly * (kk / y) ^ (1 / 32 : ℝ)
        ≤ B * ((kk / y) ^ (1 / 32 : ℝ) / ly) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hQx (div_nonneg ht0 hly.le)
    have h4 : B / ly ^ 2 = B * (1 / ly ^ 2) := by ring
    have h5 : 0 ≤ B * ((kk / y) ^ (1 / 32 : ℝ) / ly + 1 / ly ^ 2) :=
      mul_nonneg hB0 (add_nonneg (div_nonneg ht0 hly.le) (by positivity))
    rw [h4]
    linarith
  ·
    obtain ⟨e1, e2⟩ := MO.deriv_mul_pow_one h1 h2
    have hB' : ∀ v ∈ Set.Icc 0 (Real.log z),
        |deriv (deriv (fun v : ℝ => q v * v ^ 1)) v| ≤ 3 * B / ly := by
      intro v hv
      obtain ⟨hu, hv0, hv1⟩ := hmem v hv
      obtain ⟨-, hb1, hb2⟩ := hQb _ hu
      rw [e2]
      simp only [hq2, hq1]
      have e : deriv (deriv Q) (x - v / ly) / ly ^ 2 * v + 2 * -(deriv Q (x - v / ly) / ly)
          = (deriv (deriv Q) (x - v / ly) * (v / ly) - 2 * deriv Q (x - v / ly)) / ly := by
        field_simp
        ring
      rw [e, abs_div, abs_of_pos hly]
      apply div_le_div_of_nonneg_right _ hly.le
      calc |deriv (deriv Q) (x - v / ly) * (v / ly) - 2 * deriv Q (x - v / ly)|
          ≤ |deriv (deriv Q) (x - v / ly) * (v / ly)| + |2 * deriv Q (x - v / ly)| :=
            abs_sub _ _
        _ = |deriv (deriv Q) (x - v / ly)| * (v / ly) + 2 * |deriv Q (x - v / ly)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hv0, abs_two]
        _ ≤ B * 1 + 2 * B :=
            add_le_add (mul_le_mul hb2 hv1 hv0 hB0)
              (mul_le_mul_of_nonneg_left hb1 (by norm_num))
        _ = 3 * B := by ring
    have e0 : deriv (fun v : ℝ => q v * v ^ 1) 0 = Q x := by
      rw [e1]
      simp only [hq, zero_div, sub_zero, mul_zero, zero_add]
    have key := MO.mobius_moment_explicit hM hd hz (hGc 1) hB'
    rw [← hLL 1, hGz 1, e0] at key
    have e : LLsum Q y kk d 1 - (-(Q x) * ((d : ℝ) / φ d) + 0 * Mcop d z)
        = LLsum Q y kk d 1 + (d : ℝ) / φ d * Q x := by ring
    rw [e, hzpow] at key
    refine key.trans (MO.final_le hC₀.le hF.le ?_)
    have hQx := (hQb x ⟨hx0, hx1⟩).1
    have h3 : |Q x| * (kk / y) ^ (1 / 32 : ℝ) ≤ B * (kk / y) ^ (1 / 32 : ℝ) :=
      mul_le_mul_of_nonneg_right hQx ht0
    have h4 : 3 * B / ly = 3 * (B * (1 / ly)) := by ring
    have h5 : 0 ≤ B * (kk / y) ^ (1 / 32 : ℝ) := mul_nonneg hB0 ht0
    have h6 : 0 ≤ B * (1 / ly) := mul_nonneg hB0 (by positivity)
    rw [h4, mul_add]
    linarith
  ·
    obtain ⟨e1, e2⟩ := MO.deriv_mul_pow_two h1 h2
    have hB' : ∀ v ∈ Set.Icc 0 (Real.log z),
        |deriv (deriv (fun v : ℝ => q v * v ^ 2)) v| ≤ 7 * B := by
      intro v hv
      obtain ⟨hu, hv0, hv1⟩ := hmem v hv
      obtain ⟨hb0, hb1, hb2⟩ := hQb _ hu
      rw [e2]
      simp only [hq2, hq1, hq]
      have e : deriv (deriv Q) (x - v / ly) / ly ^ 2 * v ^ 2
            + 4 * -(deriv Q (x - v / ly) / ly) * v + 2 * Q (x - v / ly)
          = deriv (deriv Q) (x - v / ly) * (v / ly) ^ 2
            - 4 * deriv Q (x - v / ly) * (v / ly) + 2 * Q (x - v / ly) := by
        field_simp
        ring
      rw [e]
      have hw2 : 0 ≤ (v / ly) ^ 2 := sq_nonneg _
      have hw2' : (v / ly) ^ 2 ≤ 1 := pow_le_one₀ hv0 hv1
      have t1 : |deriv (deriv Q) (x - v / ly) * (v / ly) ^ 2| ≤ B := by
        rw [abs_mul, abs_of_nonneg hw2]
        calc |deriv (deriv Q) (x - v / ly)| * (v / ly) ^ 2 ≤ B * 1 :=
              mul_le_mul hb2 hw2' hw2 hB0
          _ = B := mul_one B
      have t2 : |4 * deriv Q (x - v / ly) * (v / ly)| ≤ 4 * B := by
        rw [abs_mul, abs_mul, abs_of_nonneg hv0, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        calc 4 * |deriv Q (x - v / ly)| * (v / ly) ≤ 4 * B * 1 :=
              mul_le_mul (by linarith) hv1 hv0 (by linarith)
          _ = 4 * B := mul_one _
      have t3 : |2 * Q (x - v / ly)| ≤ 2 * B := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      calc |deriv (deriv Q) (x - v / ly) * (v / ly) ^ 2
              - 4 * deriv Q (x - v / ly) * (v / ly) + 2 * Q (x - v / ly)|
          ≤ |deriv (deriv Q) (x - v / ly) * (v / ly) ^ 2
              - 4 * deriv Q (x - v / ly) * (v / ly)| + |2 * Q (x - v / ly)| := abs_add_le _ _
        _ ≤ |deriv (deriv Q) (x - v / ly) * (v / ly) ^ 2|
              + |4 * deriv Q (x - v / ly) * (v / ly)| + |2 * Q (x - v / ly)| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ 7 * B := by linarith
    have e0 : deriv (fun v : ℝ => q v * v ^ 2) 0 = 0 := by
      rw [e1]
      simp
    have key := MO.mobius_moment_explicit hM hd hz (hGc 2) hB'
    rw [← hLL 2, hGz 2, e0] at key
    have e : LLsum Q y kk d 2 - (-0 * ((d : ℝ) / φ d) + 0 * Mcop d z)
        = LLsum Q y kk d 2 := by ring
    rw [e, abs_zero, zero_mul, zero_add] at key
    calc |LLsum Q y kk d 2| ≤ 1024 * C₀ * mobiusF (1 / 32) d * (7 * B) := key
      _ = 7168 * C₀ * B * mobiusF (1 / 32) d := by ring

end BHB.MT
end
end Src_BHB_MainT1_CommonMobius
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

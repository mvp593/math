/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part60a
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomAS5
open MeasureTheory Polynomial
noncomputable section
namespace Distinct67.WPF.MA
open Distinct67 Distinct67.WPF Distinct67.WPF.Raw Distinct67.WPF.B16
def Bu {n : ℕ} (K' : (Fin n → ℝ) → ℝ) (g : Fin n → ℝ → ℝ) : ℝ :=
  ∫ u in Set.Ici (0 : Fin n → ℝ), (∏ i, u i) * (K' u * ∏ i, g i (u i))
theorem Bu_eq {fw : List ℤ} (hfw : FwOK fw) (tps : List (List (ℕ × List ℤ))) (Kl : List (List ℕ × ℤ))
    (G : List ℕ) (d : ℕ) (hG : G.length = d + 1) (hok : BFok tps Kl G) (K' : (Fin G.length → ℝ) → ℝ) (scK : ℝ)
    (hK : ∀ u : Fin G.length → ℝ, (∀ i, 0 ≤ u i) →
      K' u = if ∑ i, u i ≤ 1 / 2 then scK * kEval Kl (fun i => 20 * u i) else 0)
    (g : Fin G.length → ℝ → ℝ) (sc : Fin G.length → ℝ)
    (hg : ∀ i u, 0 < u → u ≤ 1 / 2 → g i u = sc i * tpEval (tps.getD (G.getD i 0) []) (20 * u)) :
    Bu K' g = scK * (∏ i, sc i) * ((400 : ℝ) ^ G.length)⁻¹ * ((Mom.BF fw tps Kl G : ℝ) / (Nat.factorial 32 : ℝ)) := by
  set H : (Fin G.length → ℝ) → ℝ := fun t => (if ∑ i, t i ≤ 10 then (1 : ℝ) else 0) * kEval Kl t *
    ∏ i, (t i * tpEval (tps.getD (G.getD i 0) []) (t i))
  have hpt : ∀ u ∈ Set.Ici (0 : Fin G.length → ℝ), (∏ i, u i) * (K' u * ∏ i, g i (u i)) =
      scK * (∏ i, sc i) * ((20 : ℝ) ^ G.length)⁻¹ * H (fun i => 20 * u i) := by
    intro u hu
    have hu' : ∀ i, 0 ≤ u i := hu
    by_cases hz : ∃ i, u i = 0
    · obtain ⟨i, hi⟩ := hz
      have h1 : (∏ i, u i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      have h2 : (∏ j, (20 * u j * tpEval (tps.getD (G.getD j 0) []) (20 * u j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; ring)
      simp only [H, h1, h2, zero_mul, mul_zero]
    · push Not at hz
      have hpos : ∀ i, 0 < u i := fun i => lt_of_le_of_ne (hu' i) (hz i).symm
      by_cases hs : ∑ i, u i ≤ 1 / 2
      · have hle : ∀ i, u i ≤ 1 / 2 := fun i =>
          (Finset.single_le_sum (fun j _ => hu' j) (Finset.mem_univ i)).trans hs
        have h20 : ∑ i, 20 * u i ≤ 10 := by rw [← Finset.mul_sum]; linarith
        rw [hK u hu', if_pos hs]
        simp only [H, if_pos h20, one_mul]
        rw [Finset.prod_congr rfl fun i _ => hg i (u i) (hpos i) (hle i)]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        field_simp
      · have h20 : ¬ ∑ i, 20 * u i ≤ 10 := by rw [← Finset.mul_sum]; intro h; exact hs (by linarith)
        rw [hK u hu', if_neg hs]
        simp only [H, if_neg h20, zero_mul, mul_zero]
  have hBt : ∫ t in Set.Ici (0 : Fin G.length → ℝ), H t = Bt tps Kl G := rfl
  unfold Bu
  rw [setIntegral_congr_fun measurableSet_Ici hpt, integral_const_mul, scale_integral, hBt,
    BF_sound hfw tps Kl d G hG hok]
  have hF : (Nat.factorial 32 : ℝ) ≠ 0 := by positivity
  rw [show (400 : ℝ) = 20 * 20 by norm_num, mul_pow]
  field_simp
theorem tpEval_nil (t : ℝ) : tpEval [] t = 0 := rfl
theorem tpEval_cons (k : ℕ) (D : List ℤ) (T : List (ℕ × List ℤ)) (t : ℝ) :
    tpEval ((k, D) :: T) t = (if (k : ℝ) ≤ t then (toPoly D).eval (t - k) else 0) + tpEval T t := rfl
theorem hat_tp (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    max 0 (1 - |t - m|) = tpEval [(m - 1, [0, 1]), (m, [0, -2]), (m + 1, [0, 1])] t := by
  simp only [tpEval_cons, tpEval_nil, toPoly_cons, toPoly_nil, eval_add, eval_C, eval_mul, eval_X,
    mul_zero, add_zero, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_add, one_mul]
  have hm' : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; simp
  rw [hm']
  push_cast
  by_cases h1 : (m : ℝ) - 1 ≤ t
  · by_cases h2 : (m : ℝ) ≤ t
    · by_cases h3 : (m : ℝ) + 1 ≤ t
      · rw [if_pos h1, if_pos h2, if_pos h3, abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring
      · rw [if_pos h1, if_pos h2, if_neg h3, abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    · rw [if_pos h1, if_neg h2, if_neg (by linarith), abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
  · rw [if_neg h1, if_neg (by linarith), if_neg (by linarith), abs_of_neg (by linarith),
      max_eq_left (by linarith)]; ring
def JL (c : ℕ) : Prop := c < 4 ∨ (8 ≤ c ∧ c < 27)
theorem hatJ (c : ℕ) (hc : 8 ≤ c ∧ c < 27) : jfun c = hat 20 (hm (c - 8)) := by
  obtain ⟨h1, h2⟩ := hc
  interval_cases c <;> rfl
theorem tps_hat (m : ℕ) (hm : 1 ≤ m ∧ m ≤ 8) :
    Mom.tps.getD (m + 4) [] = [(m - 1, [0, 1]), (m, [0, -2]), (m + 1, [0, 1])] := by
  obtain ⟨h1, h2⟩ := hm
  interval_cases m <;> decide
theorem jfun_tp (c : ℕ) (hc : JL c) (u : ℝ) (h0 : 0 < u) (h1 : u ≤ 1 / 2) :
    jfun c u = (pfScale c : ℝ) * tpEval (Mom.tps.getD (pfIdx c) []) (20 * u) := by
  have hon : 0 < u ∧ u ≤ 1 / 2 := ⟨h0, h1⟩
  have h20 : (0 : ℝ) ≤ 20 * u := by linarith
  rcases hc with hc | hc
  · interval_cases c
    · show onHalf (fun _ => 1) u = _
      rw [onHalf, if_pos hon, show pfIdx 0 = 0 from rfl, show Mom.tps.getD 0 [] = [(0, [1])] by decide]
      simp [pfScale, tpEval_cons, tpEval_nil, h20]
    · show onHalf (fun u => u) u = _
      rw [onHalf, if_pos hon, show pfIdx 1 = 1 from rfl, show Mom.tps.getD 1 [] = [(0, [0, 1])] by decide]
      simp [pfScale, tpEval_cons, tpEval_nil, h20]
    · show onHalf (fun u => 1 + 2 * u / 3 - 4 * u ^ 2 / 3) u = _
      rw [onHalf, if_pos hon, show pfIdx 2 = 2 from rfl,
        show Mom.tps.getD 2 [] = [(0, [300, 10, -1])] by decide]
      simp [pfScale, tpEval_cons, tpEval_nil, h20]
      ring
    · show onHalf (fun u => u ^ 3) u = _
      rw [onHalf, if_pos hon, show pfIdx 3 = 3 from rfl,
        show Mom.tps.getD 3 [] = [(0, [0, 0, 0, 1])] by decide]
      simp [pfScale, tpEval_cons, tpEval_nil, h20]
      ring
  · rw [hatJ c hc]
    have hsc : (pfScale c : ℝ) = 1 := by
      unfold pfScale
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
    have hidx : pfIdx c = c - 4 := by unfold pfIdx; rw [if_neg (by omega)]
    rw [hsc, one_mul, hidx]
    obtain ⟨hc1, hc2⟩ := hc
    by_cases hc8 : c = 8
    · subst hc8
      show hat 20 0 u = tpEval (Mom.tps.getD 4 []) (20 * u)
      rw [show Mom.tps.getD 4 [] = [(0, [1, -1]), (1, [0, 1])] by decide]
      simp only [hat, if_pos rfl, tpEval_cons, tpEval_nil, toPoly_cons, toPoly_nil, eval_add, eval_C,
        eval_mul, eval_X, mul_zero, add_zero]
      push_cast
      by_cases hu : u ≤ 1 / 20
      · rw [if_pos ⟨h0, by simpa using hu⟩, if_pos h20]
        by_cases hu1 : (1 : ℝ) ≤ 20 * u
        · rw [if_pos hu1]; have : u = 1 / 20 := by linarith
          subst this; norm_num
        · rw [if_neg hu1]; ring
      · rw [if_neg (fun h => hu (by simpa using h.2)), if_pos h20, if_pos (by linarith)]; ring
    have hm1 : 1 ≤ hm (c - 8) := by unfold hm; split_ifs <;> omega
    have hhat : ∀ m, 1 ≤ m → hat 20 m u = max 0 (1 - |20 * u - m|) := by
      intro m hm; unfold hat; rw [if_neg (by omega)]; push_cast; rfl
    rw [hhat _ hm1]
    by_cases hc16 : c ≤ 16
    · have hmv : hm (c - 8) = c - 8 := by unfold hm; rw [if_pos (by omega)]
      rw [hmv, show c - 4 = (c - 8) + 4 by omega, tps_hat (c - 8) ⟨by omega, by omega⟩]
      exact hat_tp _ (by omega) _
    · have hmv : hm (c - 8) = c - 7 := by unfold hm; rw [if_neg (by omega)]; omega
      rw [hmv]
      have h10 : 20 * u ≤ 10 := by linarith
      by_cases hc17 : c = 17
      · subst hc17
        rw [show Mom.tps.getD (17 - 4) [] = [(9, [0, 1])] by decide]
        simp only [tpEval_cons, tpEval_nil, toPoly_cons, toPoly_nil, eval_add, eval_C, eval_mul, eval_X,
          mul_zero, add_zero]
        push_cast
        by_cases h9 : (9 : ℝ) ≤ 20 * u
        · rw [if_pos h9, abs_of_nonpos (by norm_num; linarith), max_eq_right (by norm_num; linarith)]; ring
        · rw [if_neg h9, max_eq_left (by norm_num; rw [abs_of_neg (by linarith)]; linarith)]
      · have hnil : Mom.tps.getD (c - 4) [] = [] := by
          interval_cases c <;> first | omega | decide
        rw [hnil, tpEval_nil]
        have hc' : (11 : ℝ) ≤ ((c - 7 : ℕ) : ℝ) := by
          have : 11 ≤ c - 7 := by omega
          exact_mod_cast this
        rw [max_eq_left (by rw [abs_of_neg (by linarith)]; linarith)]
theorem tps_one (t : ℝ) (ht : 0 ≤ t) : tpEval (Mom.tps.getD 24 []) t = 1 := by
  rw [show Mom.tps.getD 24 [] = [(0, [1])] by decide]
  simp [tpEval_cons, tpEval_nil, ht]
theorem kEval_S (t : Fin 2 → ℝ) : kEval (Mom.kers.getD 0 []) t = 1 := by
  rw [show Mom.kers.getD 0 [] = [([0, 0], 1)] by decide]
  simp [kEval]
theorem kEval_V (t : Fin 2 → ℝ) : kEval (Mom.kers.getD 1 []) t = t 0 + t 1 := by
  rw [show Mom.kers.getD 1 [] = [([0, 1], 1), ([1, 0], 1)] by decide]
  simp [kEval, Fin.prod_univ_two]; ring
theorem kEval_T (t : Fin 3 → ℝ) : kEval (Mom.kers.getD 2 []) t = 1 := by
  rw [show Mom.kers.getD 2 [] = [([0, 0, 0], 1)] by decide]
  simp [kEval, Fin.prod_univ_three]
theorem kEval_A (t : Fin 3 → ℝ) : kEval (Mom.kers.getD 3 []) t = t 0 + t 1 + t 2 := by
  rw [show Mom.kers.getD 3 [] = [([0, 0, 1], 1), ([0, 1, 0], 1), ([1, 0, 0], 1)] by decide]
  simp [kEval, Fin.prod_univ_three]; ring
def kIdx (a : ℕ) : ℕ := if a = 4 then 0 else if a = 5 then 2 else if a = 6 then 1 else 3
def scK (a : ℕ) : ℚ := if a = 4 ∨ a = 5 then 1 else if a = 6 then 1 / 40 else 1 / 60
theorem onSimplex_eq {d : ℕ} (K : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) (hu : ∀ i, 0 ≤ u i) :
    onSimplex K u = if ∑ i, u i ≤ 1 / 2 then K u else 0 := by
  unfold onSimplex
  by_cases h : ∑ i, u i ≤ 1 / 2
  · rw [if_pos ⟨hu, h⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.2), if_neg h]
theorem kerS (u : Fin 2 → ℝ) (hu : ∀ i, 0 ≤ u i) :
    onSimplex (fun _ => (1 : ℝ)) u =
      if ∑ i, u i ≤ 1 / 2 then (scK 4 : ℝ) * kEval (Mom.kers.getD (kIdx 4) []) (fun i => 20 * u i) else 0 := by
  rw [onSimplex_eq _ u hu, show kIdx 4 = 0 from rfl, kEval_S]; simp [scK]
theorem kerT (u : Fin 3 → ℝ) (hu : ∀ i, 0 ≤ u i) :
    onSimplex (fun _ => (1 : ℝ)) u =
      if ∑ i, u i ≤ 1 / 2 then (scK 5 : ℝ) * kEval (Mom.kers.getD (kIdx 5) []) (fun i => 20 * u i) else 0 := by
  rw [onSimplex_eq _ u hu, show kIdx 5 = 2 from rfl, kEval_T]; simp [scK]
theorem kerV (u : Fin 2 → ℝ) (hu : ∀ i, 0 ≤ u i) :
    onSimplex (fun u : Fin 2 → ℝ => (u 0 + u 1) / 2) u =
      if ∑ i, u i ≤ 1 / 2 then (scK 6 : ℝ) * kEval (Mom.kers.getD (kIdx 6) []) (fun i => 20 * u i) else 0 := by
  rw [onSimplex_eq _ u hu, show kIdx 6 = 1 from rfl, kEval_V]
  simp only [scK]; norm_num; split_ifs <;> ring
theorem kerA (u : Fin 3 → ℝ) (hu : ∀ i, 0 ≤ u i) :
    onSimplex (fun u : Fin 3 → ℝ => (u 0 + u 1 + u 2) / 3) u =
      if ∑ i, u i ≤ 1 / 2 then (scK 7 : ℝ) * kEval (Mom.kers.getD (kIdx 7) []) (fun i => 20 * u i) else 0 := by
  rw [onSimplex_eq _ u hu, show kIdx 7 = 3 from rfl, kEval_A]
  simp only [scK]; norm_num; split_ifs <;> ring
end Distinct67.WPF.MA
end
end Src_Distinct67_WPF_MomAS5
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

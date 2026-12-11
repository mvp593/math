/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Record.OneNinthAdaptiveMesh
import Submission.Record.ShortPeriodEvents

namespace OAI.QuantitativeVanDerWaerden

open Filter

/-- The geometric incidence estimate for the third (short-run) event family,
instantiated on the actual one-ninth mesh and an interval extending to 2k. -/
theorem eventually_oneNinth_mesh_third_family_incidence :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      (((2 * k + 1) * (2 * k) ^ s.D * k *
        ShortPeriodIncidence.coordinateBudget s.mesh (2 * k) k ^
          (2 * s.D) : ℕ) : ℝ) ≤
        Real.exp ((shortRunCodeScale k : ℝ) / 45035996273704960000) := by
  have hlabels := OneNinthPrimeScale.eventually_mesh_label_card_le
  have hmargin := eventually_oneNinth_third_family_incidence_margin
  filter_upwards [hlabels, hmargin, eventually_ge_atTop (10 : ℕ)]
    with k hlabels hmargin hk10
  intro s
  have h0pos : 0 < 2 * k := by omega
  have hpow : 2 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left (by omega : 2 ≤ k) 3
  have hpow' : 2 ≤ k ^ 3 := by norm_num at hpow ⊢; omega
  have h0le : 2 * k ≤ k ^ 4 := by
    calc
      2 * k ≤ k ^ 3 * k := Nat.mul_le_mul_right k hpow'
      _ = k ^ 4 := by rw [pow_succ]; rfl
  have hlabel := hlabels s
  have hcoord : ShortPeriodIncidence.coordinateBudget s.mesh (2 * k) k ≤ k ^ 42 :=
    ShortPeriodIncidence.coordinateBudget_le_pow42 s.mesh _ k hk10 h0le hlabel
  have hcoordpow : ShortPeriodIncidence.coordinateBudget s.mesh (2 * k) k ^ (2 * s.D) ≤
      (k ^ 42) ^ (2 * s.D) := Nat.pow_le_pow_left hcoord _
  have hprod : (2 * k + 1) * (2 * k) ^ s.D * k *
      ShortPeriodIncidence.coordinateBudget s.mesh (2 * k) k ^ (2 * s.D) ≤
      (2 * k + 1) * (2 * k) ^ s.D * k * (k ^ 42) ^ (2 * s.D) :=
    Nat.mul_le_mul_left _ hcoordpow
  have hmargin' := hmargin (2 * k) s.D h0pos h0le (by
    have hk3 : 3 ≤ k := s.k_lower
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hpow : 1 ≤ (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) :=
      Real.one_le_rpow hk1 (by norm_num)
    have hceil : (s.D : ℝ) < (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) + 1 := by
      rw [s.hD]
      exact Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    linarith)
  have hprodR :
      (((2 * k + 1) * (2 * k) ^ s.D * k *
        ShortPeriodIncidence.coordinateBudget s.mesh (2 * k) k ^ (2 * s.D) : ℕ) : ℝ) ≤
      (((2 * k + 1) * (2 * k) ^ s.D * k *
        (k ^ 42) ^ (2 * s.D) : ℕ) : ℝ) := by exact_mod_cast hprod
  exact hprodR.trans hmargin'

/-- For the actual one-ninth prime scale and adaptive mesh, the complete
third asymmetric local-lemma family can be avoided for every eligible short
return word with period at most `2k`. -/
theorem eventually_oneNinth_mesh_third_family_avoids :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k, ∀ (n : ℕ) (hn : 0 < n),
      ∃ ω : FullLabel s.D (Fin n) s.mesh.Label → Bool,
        ∀ w : Fin k → FullLabel s.D (Fin n) s.mesh.Label,
          IsEligibleActualShortWord s.mesh (n := n)
            (M := k) (Ms := shortRunCodeScale k)
            (D := s.D) (k := k) (h₀ := 2 * k)
            (hn := hn) (δ := (1 / 2 : ℝ)) w →
          ω ∉ shortBad w (shortRunCodeScale k) (1 / 3355443200 : ℝ) := by
  have hinc := eventually_oneNinth_mesh_third_family_incidence
  have hscalar := eventually_oneNinth_third_family_scalar_margins
  filter_upwards [hinc, hscalar] with k hinc hscalar
  intro s n hn
  have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
  have hMsReal : (0 : ℝ) < shortRunCodeScale k := by
    have hA : 1 + Real.log 2 ≤
        (1 / 3355443200 : ℝ) ^ 2 * (1 / 2 : ℝ) * shortRunCodeScale k := by
      calc
        _ ≤ (shortRunCodeScale k : ℝ) / 22517998136852480000 := hscalar.1
        _ = (1 / 3355443200 : ℝ) ^ 2 * (1 / 2 : ℝ) * shortRunCodeScale k := by norm_num; ring
    have hleft : (0 : ℝ) < 1 + Real.log 2 := by positivity
    have hcoef : (0 : ℝ) < (1 / 3355443200 : ℝ) ^ 2 * (1 / 2 : ℝ) := by positivity
    have hprod : 0 < ((1 / 3355443200 : ℝ) ^ 2 * (1 / 2 : ℝ)) * shortRunCodeScale k :=
      lt_of_lt_of_le hleft hA
    exact (mul_pos_iff_of_pos_left hcoef).mp hprod
  have hMs : 0 < shortRunCodeScale k := by exact_mod_cast hMsReal
  have hA : 1 + Real.log 2 ≤
      (1 / 3355443200 : ℝ) ^ 2 * (1 / 2 : ℝ) * shortRunCodeScale k := by
    calc
      _ ≤ (shortRunCodeScale k : ℝ) / 22517998136852480000 := hscalar.1
      _ = (1 / 3355443200 : ℝ) ^ 2 * (1 / 2 : ℝ) * shortRunCodeScale k := by norm_num; ring
  have hneighbor : 2 * (k : ℝ) * Real.exp
      (-((1 / 3355443200 : ℝ) ^ 2 * (1 / 2 : ℝ) * shortRunCodeScale k) / 2) ≤ 1 := by
    have hexp : -(((1 / 3355443200 : ℝ) ^ 2) * (1 / 2 : ℝ) * shortRunCodeScale k) / 2 =
        -(shortRunCodeScale k : ℝ) / 45035996273704960000 := by norm_num; ring
    rw [hexp]
    nlinarith [hscalar.2]
  have hT : (((2 * k + 1) * (2 * k) ^ s.D * k *
      ShortPeriodIncidence.coordinateBudget s.mesh (2 * k) k ^ (2 * s.D) : ℕ) : ℝ) ≤
      Real.exp ((shortRunCodeScale k : ℝ) / 45035996273704960000) := hinc s
  have hAsT : Real.exp ((shortRunCodeScale k : ℝ) / 45035996273704960000) =
      Real.exp ((1 / 3355443200 : ℝ) ^ 2 * (1 / 2 : ℝ) * shortRunCodeScale k / 2) := by
    congr 1
    norm_num
    ring
  rw [hAsT] at hT
  exact all_eligible_actual_short_words_avoids_of_log_slack
    (mesh := s.mesh) (n := n) (M := k)
    (Ms := shortRunCodeScale k) (D := s.D) (k := k)
    (h₀ := 2 * k) (hn := hn) hMs hk
    (1 / 3355443200) (1 / 2) (by norm_num) hT hA hneighbor

end OAI.QuantitativeVanDerWaerden
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

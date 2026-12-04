import Artin.MarkedSource
import ArtinPrimitiveRoots.TypeII.Rough
import RoughDiscrepancyBridge
import RoughCoefficientBoundBridge

open ArtinPrimitiveRoots.TypeII

namespace PrimitiveRootPrimes

set_option maxHeartbeats 5000000 in
theorem discrepancy_scaleCancellation_of_Xu
    (γ sLo sHi δ c₁ c₂ : ℝ)
    (hγ : 0 < γ) (hγLo : γ < sLo) (hLoHi : sLo < sHi) (hHi1 : sHi < 1)
    (hδ : 0 < δ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {J : Type} (Hm Hn : ℝ → J → ℝ) (active : ℝ → J → Prop)
    (hscales : Artin.MarkedSource.ScaleFamily δ c₁ c₂ Hm Hn active)
    (hwindow : ∀ᶠ x : ℝ in Filter.atTop, ∀ j, active x j →
      sLo ≤ Real.log (Hm x j) / Real.log x ∧
      Real.log (2 * Hm x j) / Real.log x ≤ sHi) :
    Artin.MarkedSource.ScaleCancellation (fun x (_ : J) =>
      Artin.MarkedSource.discrepancy γ x) active Hm
      (fun x j => Hm x j * Hn x j) := by
  intro A₀ B A hA₀ hB hA
  obtain ⟨B₂, C_hi, x_hi, hB₂, hChi, hxhi, hhigh⟩ :=
    ArtinPrimitiveRoots.TypeII.Rough.high_frequency_upper_scale γ sLo sHi δ A₀ A c₂
      hγ hγLo hLoHi hHi1 hδ hA₀ hA hc₂ B hB
  obtain ⟨C_lo, x_lo, hClo, hxlo, hlow⟩ :=
    ArtinPrimitiveRoots.TypeII.Rough.low_frequency γ sLo sHi A₀ δ
      hγ hγLo hLoHi hδ hA₀ A₀ A B₂ hA₀ hA hB₂
  refine ⟨max C_lo C_hi, lt_of_lt_of_le hClo (le_max_left C_lo C_hi), ?_⟩
  unfold Artin.MarkedSource.ScaleFamily at hscales
  have hboth : ∀ᶠ x : ℝ in Filter.atTop,
      (∀ j, active x j → 1 ≤ Hm x j ∧ 1 ≤ Hn x j ∧ x ^ δ ≤ Hm x j ∧
        x ^ δ ≤ Hn x j ∧ c₁ * x ≤ Hm x j * Hn x j ∧ Hm x j * Hn x j ≤ c₂ * x) ∧
      (∀ j, active x j → sLo ≤ Real.log (Hm x j) / Real.log x ∧
        Real.log (2 * Hm x j) / Real.log x ≤ sHi) :=
    Filter.Eventually.and hscales
      (show ∀ᶠ x : ℝ in Filter.atTop, ∀ j, active x j →
        sLo ≤ Real.log (Hm x j) / Real.log x ∧
        Real.log (2 * Hm x j) / Real.log x ≤ sHi from hwindow)
  have hlarge : ∀ᶠ x : ℝ in Filter.atTop, max x_lo x_hi ≤ x :=
    Filter.eventually_ge_atTop (max x_lo x_hi)
  filter_upwards [hboth.and hlarge] with x hx
  rcases hx with ⟨⟨hs, hw⟩, hx⟩
  intro j hj lo hi k hlo hhi hk hklog χ t ht
  by_cases hlohi : lo ≤ hi
  ·
    rcases hs j hj with ⟨hHm1, hHn1, hHmδ, hHnδ, hprod0, hprod1⟩
    have hxlo' : x_lo ≤ x := (le_max_left x_lo x_hi).trans hx
    have hxhi' : x_hi ≤ x := (le_max_right x_lo x_hi).trans hx
    have hx₂ : 2 ≤ x := hxlo.trans hxlo'
    have hxpos : 0 < x := by linarith
    have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
    have hHmpos : 0 < Hm x j := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos δ) hHmδ
    have hlogHmLo : sLo ≤ Real.log (Hm x j) / Real.log x := (hw j hj).1
    have hlog2HmHi : Real.log (2 * Hm x j) / Real.log x ≤ sHi := (hw j hj).2
    have hlogHmLe : Real.log (Hm x j) ≤ Real.log (2 * Hm x j) :=
      Real.log_le_log hHmpos (by nlinarith)
    have hlogHmHi : Real.log (Hm x j) / Real.log x ≤ sHi := by
      apply (div_le_iff₀ hlogpos).2
      calc
        Real.log (Hm x j) ≤ Real.log (2 * Hm x j) := hlogHmLe
        _ ≤ sHi * Real.log x := (div_le_iff₀ hlogpos).1 hlog2HmHi
    have hlog2HmLo : sLo ≤ Real.log (2 * Hm x j) / Real.log x := by
      apply (le_div_iff₀ hlogpos).2
      calc
        sLo * Real.log x ≤ Real.log (Hm x j) := (le_div_iff₀ hlogpos).1 hlogHmLo
        _ ≤ Real.log (2 * Hm x j) := hlogHmLe
    have hwindowHm : Real.log (Hm x j) / Real.log x ∈ Set.Icc sLo sHi :=
      ⟨hlogHmLo, hlogHmHi⟩
    have hwindow2Hm : Real.log (2 * Hm x j) / Real.log x ∈ Set.Icc sLo sHi :=
      ⟨hlog2HmLo, hlog2HmHi⟩
    have hMpow : Real.rpow x δ ≤ Hm x j := hHmδ
    have hlowBound (htlo : |t| ≤ Real.rpow (Real.log x) B₂) :
        ‖(∑ n ∈ Finset.Icc lo hi,
            Artin.MarkedSource.discrepancy γ x n * χ (n : ZMod k) *
              Artin.MarkedReplacement.archimedeanPhase t n) / (Hm x j : ℂ)‖ ≤
          C_lo * Real.rpow (Real.log x) (-A) := by
      have hb := hlow x hxlo' (Hm x j) hMpow hwindowHm
        (lo : ℝ) (hi : ℝ) (by exact_mod_cast hlo) (by exact_mod_cast hlohi) (by exact_mod_cast hhi)
        0 t (by
          simp
          exact le_of_lt (Real.rpow_pos_of_pos hlogpos A₀)) htlo k hk
        (by exact_mod_cast hklog) χ
      have hsum :
          (∑ m ∈ (Finset.range (⌊(hi : ℝ)⌋₊ + 1)).filter
            (fun m : ℕ => (lo : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ hi),
            ArtinPrimitiveRoots.TypeII.Rough.roughCoefficient x γ 0 m *
              χ (m : ZMod k) * Complex.exp (Complex.I * t * Real.log (m : ℝ))) =
          ∑ n ∈ Finset.Icc lo hi,
            Artin.MarkedSource.discrepancy γ x n * χ (n : ZMod k) *
              Artin.MarkedReplacement.archimedeanPhase t n := by
        have hset : (Finset.range (⌊(hi : ℝ)⌋₊ + 1)).filter
            (fun m : ℕ => (lo : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ hi) =
            Finset.Icc lo hi := by
          ext m
          simp [Nat.floor_natCast]
        rw [hset]
        apply Finset.sum_congr rfl
        intro n hn
        rw [← archived_discrepancy_eq_roughCoefficient]
        congr 2
        simp [Artin.MarkedReplacement.archimedeanPhase]
        push_cast
        ring
      rw [← hsum]
      simpa [Complex.norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hHmpos] using hb
    have hhighBound (htlo : Real.rpow (Real.log x) B₂ ≤ |t|) :
        ‖(∑ n ∈ Finset.Icc lo hi,
            Artin.MarkedSource.discrepancy γ x n * χ (n : ZMod k) *
              Artin.MarkedReplacement.archimedeanPhase t n) / (Hm x j : ℂ)‖ ≤
          C_hi * Real.rpow (Real.log x) (-A) := by
      have hXpos : 0 < Hm x j * Hn x j := mul_pos hHmpos (by positivity)
      have hb := hhigh x hxhi' (Hm x j) (Hm x j * Hn x j) hHmδ hXpos hprod1
        hwindowHm hwindow2Hm k hk (by exact_mod_cast hklog) χ 0 t htlo ht
        (by
          simp
          exact le_of_lt (Real.rpow_pos_of_pos hlogpos A₀))
        (lo : ℝ) (hi : ℝ) (by exact_mod_cast hlo)
        (by exact_mod_cast hlohi) (by exact_mod_cast hhi)
      have hsum :
          (∑ m ∈ (Finset.range (⌊(hi : ℝ)⌋₊ + 1)).filter
            (fun m : ℕ => (lo : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ hi),
            ArtinPrimitiveRoots.TypeII.Rough.roughCoefficient x γ 0 m *
              χ (m : ZMod k) * Complex.exp (Complex.I * t * Real.log (m : ℝ))) =
          ∑ n ∈ Finset.Icc lo hi,
            Artin.MarkedSource.discrepancy γ x n * χ (n : ZMod k) *
              Artin.MarkedReplacement.archimedeanPhase t n := by
        have hset : (Finset.range (⌊(hi : ℝ)⌋₊ + 1)).filter
            (fun m : ℕ => (lo : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ hi) =
            Finset.Icc lo hi := by
          ext m
          simp [Nat.floor_natCast]
        rw [hset]
        apply Finset.sum_congr rfl
        intro n hn
        rw [← archived_discrepancy_eq_roughCoefficient]
        congr 2
        simp [Artin.MarkedReplacement.archimedeanPhase]
        push_cast
        ring
      rw [← hsum]
      simpa [Complex.norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hHmpos] using hb
    have hnorm :
        ‖(∑ n ∈ Finset.Icc lo hi,
            Artin.MarkedSource.discrepancy γ x n * χ (n : ZMod k) *
              Artin.MarkedReplacement.archimedeanPhase t n) / (Hm x j : ℂ)‖ ≤
          max C_lo C_hi * Real.rpow (Real.log x) (-A) := by
      rcases le_total |t| (Real.rpow (Real.log x) B₂) with h | h
      · exact (hlowBound h).trans (mul_le_mul_of_nonneg_right
          (le_max_left C_lo C_hi) (Real.rpow_nonneg (le_of_lt hlogpos) _))
      · exact (hhighBound h).trans (mul_le_mul_of_nonneg_right
          (le_max_right C_lo C_hi) (Real.rpow_nonneg (le_of_lt hlogpos) _))
    have hnorm' :
        ‖∑ n ∈ Finset.Icc lo hi,
            Artin.MarkedSource.discrepancy γ x n * χ (n : ZMod k) *
              Artin.MarkedReplacement.archimedeanPhase t n‖ / Hm x j ≤
          max C_lo C_hi * Real.rpow (Real.log x) (-A) := by
      simpa [Complex.norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hHmpos] using hnorm
    have hmul := (div_le_iff₀ hHmpos).1 hnorm'
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  ·
    have hIcc : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty_iff.mpr hlohi
    rw [hIcc]
    simp
    rcases hs j hj with ⟨hHm1, hHn1, hHmδ, hHnδ, hprod0, hprod1⟩
    have hxlo' : x_lo ≤ x := (le_max_left x_lo x_hi).trans hx
    have hx₂ : 2 ≤ x := hxlo.trans hxlo'
    have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
    have hCpos : 0 < max C_lo C_hi :=
      lt_of_lt_of_le hClo (le_max_left C_lo C_hi)
    positivity

/-- Both conclusions required by the manuscript's Source Proposition 10.3 follow
from Xu's checked low/high-frequency estimates and the uniform coefficient bound. -/
theorem sourceProposition10_3_of_Xu
    (γ sLo sHi δ c₁ c₂ : ℝ)
    (hγ : 0 < γ) (hγLo : γ < sLo) (hLoHi : sLo < sHi) (hHi1 : sHi < 1)
    (hδ : 0 < δ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {J : Type} (Hm Hn : ℝ → J → ℝ) (active : ℝ → J → Prop)
    (hscales : Artin.MarkedSource.ScaleFamily δ c₁ c₂ Hm Hn active)
    (hwindow : ∀ᶠ x : ℝ in Filter.atTop, ∀ j, active x j →
      sLo ≤ Real.log (Hm x j) / Real.log x ∧
      Real.log (2 * Hm x j) / Real.log x ≤ sHi) :
    Artin.MarkedSource.ScaleCancellation (fun x (_ : J) =>
      Artin.MarkedSource.discrepancy γ x) active Hm
      (fun x j => Hm x j * Hn x j) ∧
    (∀ᶠ x : ℝ in Filter.atTop, ∀ j, active x j → ∀ n : ℕ,
      Hm x j ≤ n → (n : ℝ) ≤ 2 * Hm x j →
      ‖Artin.MarkedSource.discrepancy γ x n‖ ≤ (Real.log x) ^ (2 : ℝ)) := by
  have hcancel := discrepancy_scaleCancellation_of_Xu γ sLo sHi δ c₁ c₂
    hγ hγLo hLoHi hHi1 hδ hc₁ hc₂ Hm Hn active hscales hwindow
  obtain ⟨T, hT2, hcoeff⟩ := roughCoefficient_log_bound γ sLo sHi 2
    hγ hγLo hLoHi (by norm_num)
  refine ⟨hcancel, ?_⟩
  unfold Artin.MarkedSource.ScaleFamily at hscales
  have hlarge : ∀ᶠ x : ℝ in Filter.atTop, T ≤ x :=
    Filter.eventually_ge_atTop T
  filter_upwards [hscales, hwindow, hlarge] with x hx hw hTx
  have hs := hx
  intro j hj n hmn hn2
  have hx₂ : 2 ≤ x := hT2.trans hTx
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  rcases hs j hj with ⟨hHm1, hHn1, hHmδ, hHnδ, hprod0, hprod1⟩
  have hHmpos : 0 < Hm x j := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) hHm1
  have hnpos : 0 < (n : ℝ) := lt_of_lt_of_le hHmpos (by exact_mod_cast hmn)
  have hlogHmLe : Real.log (Hm x j) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hHmpos (by exact_mod_cast hmn)
  have hlognLe : Real.log (n : ℝ) ≤ Real.log (2 * Hm x j) :=
    Real.log_le_log hnpos (by exact_mod_cast hn2)
  have hlogLo : sLo ≤ Real.log (n : ℝ) / Real.log x := by
    apply (le_div_iff₀ hlogpos).2
    calc
      sLo * Real.log x ≤ Real.log (Hm x j) :=
        (le_div_iff₀ hlogpos).1 (hw j hj).1
      _ ≤ Real.log (n : ℝ) := hlogHmLe
  have hlogHi : Real.log (n : ℝ) / Real.log x ≤ sHi := by
    apply (div_le_iff₀ hlogpos).2
    calc
      Real.log (n : ℝ) ≤ Real.log (2 * Hm x j) := hlognLe
      _ ≤ sHi * Real.log x := (div_le_iff₀ hlogpos).1 (hw j hj).2
  have hnorm := hcoeff x hTx 0 n ⟨hlogLo, hlogHi⟩
  rw [archived_discrepancy_eq_roughCoefficient]
  simpa using hnorm

/-- Discharge the source field itself, preserving its original quantifier order. -/
theorem archived_SourceProposition10_3 :
    Artin.MarkedSource.SourceProposition10_3 := by
  intro γ sLo sHi hγ hγLo hLoHi hHi1 δ c₁ c₂ hδ hc₁ hc₂
    J Hm Hn active hscales hwindow
  exact sourceProposition10_3_of_Xu γ sLo sHi δ c₁ c₂
    hγ hγLo hLoHi hHi1 hδ hc₁ hc₂ Hm Hn active hscales hwindow

end PrimitiveRootPrimes

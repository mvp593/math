/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.BHBFull
import Submission.CriticalLineZerosStatement

/-! Adapter from the independently formalized Bui–Heath-Brown theorem to the exact
Mathlib-only counting definitions used by the leaderboard challenge. -/

open Filter Set

private theorem challenge_Ncount_eq_Zeta23 (a b : ℝ) :
    Ncount a b = Zeta23.Ncount a b := by
  simp [Ncount, Zeta23.Ncount, zerosIn, Zeta23.zerosIn, zeroMult, Zeta23.zeroMult,
    IsNontrivialZero, Zeta23.IsNontrivialZero]

private theorem challenge_N0simple_eq_Zeta23 (a b : ℝ) :
    N0simple a b = Zeta23.N0simple a b := by
  simp [N0simple, Zeta23.N0simple, zerosIn, Zeta23.zerosIn, zeroMult,
    Zeta23.zeroMult, IsNontrivialZero, Zeta23.IsNontrivialZero]

private theorem Zeta23.Nsimple_eq_N0simple_of_RH
    (hRH : RiemannHypothesis) (a b : ℝ) :
    Zeta23.Nsimple a b = Zeta23.N0simple a b := by
  have hsets :
      Zeta23.zerosIn a b ∩ {ρ | Zeta23.zeroMult ρ = 1} =
        Zeta23.zerosIn a b ∩ {ρ | ρ.re = 1 / 2} ∩ {ρ | Zeta23.zeroMult ρ = 1} := by
    ext ρ
    constructor
    · rintro ⟨hz, hm⟩
      refine ⟨⟨hz, Zeta23.RH_implies_on_line hRH hz.1⟩, hm⟩
    · rintro ⟨⟨hz, _hline⟩, hm⟩
      exact ⟨hz, hm⟩
  unfold Zeta23.Nsimple Zeta23.N0simple
  rw [hsets]

/-- The exact cumulative Bui–Heath-Brown 19/27 theorem, under RH, in the
leaderboard's `ChallengeDeps` counting conventions. -/
theorem simple_zeta_zeros_19_27_cumulative_of_RH
    (hRH : RiemannHypothesis) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (19 / 27 - ε) * (Ncount 0 T : ℝ) ≤ N0simple 0 T := by
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := BHB.simple_cumulative_of_RH hRH ε hε
  refine ⟨T₀, ?_⟩
  intro T hT
  have h := hT₀ T hT
  simpa only [challenge_Ncount_eq_Zeta23, challenge_N0simple_eq_Zeta23,
    Zeta23.Nsimple_eq_N0simple_of_RH hRH 0 T] using h

/-- The trusted cumulative ε-form is equivalent to the usual liminf of the ratio. -/
theorem simple_zeta_zeros_cumulative_iff_liminf (c : ℝ) :
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (c - ε) * (Ncount 0 T : ℝ) ≤ (N0simple 0 T : ℝ)) ↔
    c ≤ liminf (fun T : ℝ => (N0simple 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop := by
  have hpos : ∀ᶠ T : ℝ in atTop, 0 < (Ncount 0 T : ℝ) := by
    have h := Zeta23.tendsto_Ncount_zero_atTop Zeta23.zetaSeam Zeta23.riemannVonMangoldt_zeta
    simpa only [← challenge_Ncount_eq_Zeta23] using h.eventually_gt_atTop (0 : ℝ)
  let r (T : ℝ) := (N0simple 0 T : ℝ) / (Ncount 0 T : ℝ)
  have hr₀ (T : ℝ) : 0 ≤ r T := by dsimp [r]; positivity
  have hr₁ : ∀ᶠ T in atTop, r T ≤ 1 := hpos.mono fun T hT => by
    have h := (Zeta23.trivial_chain Zeta23.zetaSeam 0 T)
    have hb := h.1.trans (h.2.1.trans h.2.2.1)
    rw [← challenge_N0simple_eq_Zeta23, ← challenge_Ncount_eq_Zeta23] at hb
    exact (div_le_one₀ hT).2 (by exact_mod_cast hb)
  change _ ↔ c ≤ liminf r atTop
  rw [le_liminf_iff' (isCoboundedUnder_ge_of_eventually_le _ hr₁)
    (isBoundedUnder_of_eventually_ge (.of_forall hr₀))]
  constructor
  · intro h y hy
    obtain ⟨T₀, hT₀⟩ := h (c - y) (sub_pos.mpr hy)
    filter_upwards [hpos, eventually_ge_atTop T₀] with T hT hT₀'
    apply (le_div_iff₀ hT).2
    simpa only [sub_sub_cancel] using hT₀ T hT₀'
  · intro h ε hε
    have hy : c - ε < c := sub_lt_self c hε
    apply eventually_atTop.mp
    filter_upwards [hpos, h _ hy] with T hT hb
    exact (le_div_iff₀ hT).1 hb

#print simple_zeta_zeros_19_27_cumulative_of_RH
#print axioms simple_zeta_zeros_19_27_cumulative_of_RH
#print axioms simple_zeta_zeros_cumulative_iff_liminf
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard
import Submission.CriticalLineZerosStatement

/-!
# Wiring the public `0.71338` certificate to the challenge definitions

`Submission.PublicKnausgard` proves (under the Riemann hypothesis, which is
discharged unconditionally by `Submission.GRH.Main.riemannHypothesis`) that
eventually at least `71338/100000` of the nontrivial zeros of `ζ` are simple,
counted against all zeros with multiplicity.  Since `71338/100000 > 276640/392159`,
this gives the improved `276640/392159` simple-zero bound of the challenge.

The first three lemmas are the standard comparison between the challenge
counting functions in `Submission.CriticalLineZerosStatement` and the identically-defined ones in the
vendored `Zeta23` development; the last lemma converts simple zeros into simple
zeros on the critical line using the Riemann hypothesis.
-/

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

/-- Unconditional cumulative improved bound: eventually at least
`276640/392159 - ε` of all nontrivial zeros of `ζ` (with multiplicity) are
simple and on the critical line. -/
theorem simple_zeta_zeros_improved_cumulative :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ((276640 : ℝ) / 392159 - ε) * (Ncount 0 T : ℝ) ≤ (N0simple 0 T : ℝ) := by
  intro ε hε
  have hgap : (0 : ℝ) < 71338 / 100000 - 276640 / 392159 := by norm_num
  obtain ⟨T₀, hT₀⟩ :=
    candidate_critical_line_bound_cumulative (71338 / 100000 - 276640 / 392159 + ε)
      (by linarith)
  refine ⟨T₀, fun T hT => ?_⟩
  have hb := hT₀ T hT
  have hN : Zeta23.Nsimple 0 T = Zeta23.N0simple 0 T :=
    Zeta23.Nsimple_eq_N0simple_of_RH _root_.riemannHypothesis 0 T
  rw [challenge_Ncount_eq_Zeta23, challenge_N0simple_eq_Zeta23, ← hN]
  unfold candidateKappa at hb
  convert hb using 1 <;> ring

#print axioms simple_zeta_zeros_improved_cumulative
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

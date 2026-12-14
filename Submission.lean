/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Final
import Submission.PublicKnausgard.Part16b
import Submission.CriticalLineZerosStatement
import Submission.GRH.Main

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

namespace Race

theorem bound : BigOSpeedrun.CriticalLineZeros.Bound ((715120912444453 : ℚ) / 1000000000000000) := by
  intro ε hε
  obtain ⟨T₀, h⟩ := (Distinct67.record _root_.riemannHypothesis).2 (ε / 2) (by positivity)
  refine ⟨T₀, fun T hT => ?_⟩
  rw [challenge_Ncount_eq_Zeta23, challenge_N0simple_eq_Zeta23,
    ← Zeta23.Nsimple_eq_N0simple_of_RH _root_.riemannHypothesis]
  have hd := h T hT
  have hs := ThirdMoment.two_N0star_le 0 T
  push_cast
  linarith only [hd, hs]

end Race

#print axioms Race.bound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

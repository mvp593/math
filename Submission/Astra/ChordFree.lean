/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.FastPair
import Submission.Astra.ChordRow
import Submission.Astra.ChordFullP
import Submission.Astra.ChordFullN
import Submission.Astra.LiftCap
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2600000
set_option Elab.async false
namespace Astra.Chord
open Set CatalanMeasure.GenD.Signed.RouteI OrdHf RowCert T4Instance FreeRowCap0 CapFields CapSourceData
  CatalanMeasure.Signed.ChebSquare RowCertMoved
noncomputable section
open MarkedPilot MarkedSourceTail

theorem free0 : ∀ x ∈ CapSource.rowDom, capSource.freeRow Trunc.exact 0 x +
    ((hMov0 x + Astra.Lift.mv x) + reward x) ≤ (-2579740254/1000000000 - 6590/100000000 - 7/2000000 : ℝ) := by
  refine join_bonus (fun x => hMov0 x + Astra.Lift.mv x) (use_bonus Astra.Lift.liftP0 (fastDirP preP esumP hVP) ?_)
    (use_bonus Astra.Lift.liftN0 (fastDirN preN esumN hVN) ?_)
  · intro t ht
    change capSource.radialA (Trunc.finite 384) Sign.pos (sgOf Sign.pos * t) + reward (sgOf Sign.pos * t) -
      39 / 29 * Real.log (1 + t ^ 2) + (((0 : ℚ) : ℝ)) * Real.log t ≤
      rawSum clP 0 (2 * t - 1) / ((dPc:ℕ):ℝ) + (7/125000000)
    rw [show reward (sgOf Sign.pos * t) = reward t by simp [sgOf]]
    refine (paidP t ht).trans ?_
    have e := (Rat.cast_le (K := ℝ)).2 eRP0
    push_cast at e ⊢
    linarith
  · intro t ht
    change capSource.radialA (Trunc.finite 384) Sign.neg (sgOf Sign.neg * t) + reward (sgOf Sign.neg * t) -
      39 / 29 * Real.log (1 + t ^ 2) + (((0 : ℚ) : ℝ)) * Real.log t ≤
      rawSum clN 0 (2 * t - 1) / ((dPc:ℕ):ℝ) + (19/10000000)
    rw [show reward (sgOf Sign.neg * t) = reward (-t) by simp [sgOf]]
    refine (paidN t ht).trans ?_
    have e := (Rat.cast_le (K := ℝ)).2 eRN0
    push_cast at e ⊢
    linarith
#print axioms free0

theorem free1 : ∀ x ∈ CapSource.rowDom, capSource.freeRow Trunc.exact 0 x +
    ((hMov1 x + Astra.Lift.mv x) + reward x) ≤ (-2574009165/1000000000 - 6590/100000000 - 7/2000000 : ℝ) := by
  refine join_bonus (fun x => hMov1 x + Astra.Lift.mv x) (use_bonus Astra.Lift.liftP1 (fastDirP preP esumP hVP) ?_)
    (use_bonus Astra.Lift.liftN1 (fastDirN preN esumN hVN) ?_)
  · intro t ht
    change capSource.radialA (Trunc.finite 384) Sign.pos (sgOf Sign.pos * t) + reward (sgOf Sign.pos * t) -
      39 / 29 * Real.log (1 + t ^ 2) + (((0 : ℚ) : ℝ)) * Real.log t ≤
      rawSum clP 0 (2 * t - 1) / ((dPc:ℕ):ℝ) + (7/125000000)
    rw [show reward (sgOf Sign.pos * t) = reward t by simp [sgOf]]
    refine (paidP t ht).trans ?_
    have e := (Rat.cast_le (K := ℝ)).2 eRP1
    push_cast at e ⊢
    linarith
  · intro t ht
    change capSource.radialA (Trunc.finite 384) Sign.neg (sgOf Sign.neg * t) + reward (sgOf Sign.neg * t) -
      39 / 29 * Real.log (1 + t ^ 2) + (((0 : ℚ) : ℝ)) * Real.log t ≤
      rawSum clN 0 (2 * t - 1) / ((dPc:ℕ):ℝ) + (19/10000000)
    rw [show reward (sgOf Sign.neg * t) = reward (-t) by simp [sgOf]]
    refine (paidN t ht).trans ?_
    have e := (Rat.cast_le (K := ℝ)).2 eRN1
    push_cast at e ⊢
    linarith
#print axioms free1
end
end Astra.Chord
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

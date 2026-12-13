/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitFunding
import AdaptiveWalshPerDegreeGenerated

namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical Filter
noncomputable section
set_option maxHeartbeats 520000

/-- The actual generated coefficients (including list framing) and setup
clock together occupy at most one live volume, independently of the
positions of the records in the bank. -/
theorem stroke_setup (C d : ℕ) : ∀ᶠ k : ℕ in atTop,
    ∀ p : Parent, p.k = k → 2^(p.k/2) ≤ count (A p.k) p.s →
    C*(walshWireScale k+1)^d + size (walshPerDegreeGenerated k) ≤ p.volume := by
  have kd : Dom walshWireScale id := (Dom.base _).mono (by intro k; simp [walshWireScale])
  have q : Dom walshWireScale (fun k => size (walshPerDegreeGenerated k)) :=
    walshPerDegreeScale_task.length (by
      apply (((Dom.const _ 2).mul kd).add (Dom.const _ 1)).mono
      intro k; change size (tally k) ≤ 2*k+1
      rw [size_tally,tally_length])
  have clock : Dom walshWireScale (fun k => C*(walshWireScale k+1)^d) := ⟨d,C,fun _ => le_rfl⟩
  obtain ⟨e,K,h⟩ := clock.add q
  filter_upwards [eventually_poly_compactBound_le_pow_half K e] with k hk p eq low
  subst k
  have hw : walshWireScale p.k + 1 ≤ compactBound p.k + 1 := by
    have hW := walshBatchWidth_le p.k
    unfold walshWireScale compactBound
    omega
  exact ((h p.k).trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hw e))).trans
    ((hk.trans low).trans ((Nat.le_mul_of_pos_right _ (show 0 < 384*p.k+24 by omega)).trans (Nat.le_succ _)))

#print axioms stroke_setup
end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

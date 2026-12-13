/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeTwins
import AdaptiveWalshStrokeWire

namespace AdaptiveTape.NativeSite.AstraMint.StrokeCols
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space FixedPoint PhysicalWalshNode
open AdaptiveTape.SharedExecution.AstraWeighted
open AdaptiveTape.SharedExecution.VisitSplice Filter
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

/-- Both inverse banks enter directly from the serial conversion together
with the original wire. Only the width and the reached node's volume range
are used; there is no auxiliary input to the ordinary shift command. -/
theorem wireShifts : ∃ cut : ℕ, ∀ {I : Type} (P : I → Parent)
    (u v : ∀ i, (P i).Bank)
    (_ : ∀ i, cut ≤ (P i).k) (_ : ∀ i, walshShiftCount (P i).k ≤ (P i).k)
    (_ : ∀ i, (P i).s.w = componentBits (P i).k)
    (_ : ∀ i, 2^((P i).k/2) ≤ extent (P i)) (_ : ∀ i, extent (P i) ≤ 2^(2*(P i).k)),
    BoundedTask (fun i => t (P i)) (fun i => (P i).volume)
      (fun i => send (((P i).words (u i),(P i).words (v i)),StrokeWire.wire (P i)))
      (fun i => send ((P i).words (shifted (u i)),(P i).words (shifted (v i)))) := by
  obtain ⟨d,C,h⟩ := StrokeWire.mint.bounded
  obtain ⟨cut,hcut⟩ := eventually_atTop.mp (eventually_poly_compactBound_le_pow_half C d)
  refine ⟨cut,?_⟩
  intro I P u v large small width lo hi
  let q (i : I) : StrokeWire.Active := ⟨P i,width i,hi i⟩
  have build : BoundedTask (fun i => (P i).volume) (fun i => (P i).volume)
      (fun i => send (StrokeWire.wire (P i))) (fun i => send (controls (P i))) := by
    refine (h.on q).bound 42 42 ?_ ?_ <;> intro i
    all_goals
      have hv : 2^((P i).k/2) ≤ (P i).volume := (lo i).trans
        ((Nat.le_mul_of_pos_right (extent (P i)) (by omega : 0 < 384*(P i).k+24)).trans (Nat.le_succ _))
      have h₁ := (hcut (P i).k (large i)).trans hv
      have h₂ := ctrl_size (P i) (small i)
      change C * (compactBound (P i).k + 1)^d + size (controls (P i)) + 1 ≤ _
      omega
  have prep := build.right (fun i => send ((P i).words (u i),(P i).words (v i)))
  refine (prep.compose (pair P u v small)).bound 6 6 ?_ ?_
  all_goals
    intro i
    have h₁ := (P i).words_le (u i)
    have h₂ := (P i).words_le (v i)
    have hs : (send ((P i).words (u i),(P i).words (v i))).count =
        size ((P i).words (u i)) + size ((P i).words (v i)) + 1 := rfl
    have hv : (P i).volume ≤ t (P i) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega

#print axioms wireShifts
end
end AdaptiveTape.NativeSite.AstraMint.StrokeCols
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

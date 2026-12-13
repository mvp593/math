/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraAgendaRows

namespace AdaptiveTape.SharedExecution.AstraWeighted.Script
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open VisitSplice VisitSplice.Root WalshGeneratedPhysical Filter PhysicalWalsh
noncomputable section
set_option maxHeartbeats 180000
set_option maxRecDepth 4096

variable {k σ : ℕ} {ok : Node → Prop}

/-- This is a pointwise property of a single response. No uniformity in the
segment witness, branch bound, gain, or nesting depth is needed. -/
structure Responds (ok : Node → Prop) (j : Pos k σ) (x : Bank k (M j))
    (t : WalshTrajectorySegment (M j)) : Prop where
  accepted : ok ⟨k,item j,root_dvd (belongs j),x,useSeg t x⟩
  budget : ∃ w B d, Budget k w B d ∧ Certified t w B d
  exactRow : ∀ (z : EuclideanSpace ℂ (Fin (M j))) (y : ℕ → ℂ), (∀ i, y i.val = z i) →
      ∀ i, op t z i = FlatWalshNode.idealRow (A k) (item j) y i.val

/-- Only bounded inputs demand a segment. The dummy empty segment on all
other arguments is unreachable by `Works.fold` for every admitted input. -/
theorem works_iff :
    (∃ g : Script k σ, g.Works ok) ↔ ∀ j : Pos k σ, ∀ x : Bank k (M j),
      ‖recordArray x‖ ≤ (2:ℝ)^(14*k) → ∃ t, Responds ok j x t := by
  constructor
  · rintro ⟨g,h⟩ j x hx
    exact ⟨g.seg j x,h.pass j x hx,h.cert j x hx,h.act j x hx⟩
  · intro each
    have full (j : Pos k σ) (x : Bank k (M j)) :
        ∃ t : WalshTrajectorySegment (M j), (∀ n, n < t.1 → ∀ i, (t.2 n i).Valid) ∧
          (‖recordArray x‖ ≤ (2:ℝ)^(14*k) → Responds ok j x t) := by
      by_cases hx : ‖recordArray x‖ ≤ (2:ℝ)^(14*k)
      · obtain ⟨t,h⟩ := each j x hx
        obtain ⟨w,B,d,_,hc⟩ := h.budget
        exact ⟨t,hc.valid,fun _ => h⟩
      · exact ⟨⟨0,fun _ i => .copy i⟩,fun n hn => (Nat.not_lt_zero n hn).elim,
          fun h => (hx h).elim⟩
    choose seg valid good using full
    exact ⟨⟨seg,valid⟩,fun j x h => (good j x h).accepted,fun j x h => (good j x h).budget,
      fun j x h => (good j x h).exactRow⟩

theorem available_iff : Available ok ↔ ∀ᶠ k : ℕ in atTop, ∀ σ ≤ k/2,
    ∀ j : Pos k σ, ∀ x : Bank k (M j),
    ‖recordArray x‖ ≤ (2:ℝ)^(14*k) → ∃ t, Responds ok j x t :=
  ⟨fun h => h.mono (fun _ a σ hs => works_iff.mp (a σ hs)),
   fun h => h.mono (fun _ a σ hs => works_iff.mpr (a σ hs))⟩

#print axioms available_iff
end
end AdaptiveTape.SharedExecution.AstraWeighted.Script
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

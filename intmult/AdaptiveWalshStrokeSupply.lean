/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeGraph

namespace AdaptiveTape.SharedExecution.VisitSplice.Root
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
open AstraPredict AstraWeighted Filter
noncomputable section
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 1024
variable {op : Cmd} {L k σ : ℕ}

def SegmentAt (op : Cmd) (L k : ℕ) (s : Shape) (hd : W k ^ s.level ∣ s.pref)
    (x : Bank k (count (A k) s)) :=
  ∃ t : WalshTrajectorySegment (count (A k) s), Played op L ⟨k,s,hd,x,useSeg t x⟩ ∧
    (∃ w B d, Budget k w B d ∧ Certified t w B d) ∧
    ∀ (z : EuclideanSpace ℂ (Fin (count (A k) s))) (y : ℕ → ℂ), (∀ i, y i.val = z i) →
      ∀ i, AstraWeighted.op t z i = FlatWalshNode.idealRow (A k) s y i.val

theorem Played.leafSegment (hσ : σ ≤ k/2) (hb : Budget k 2 3 0)
    (s : Shape) (hs : s ∈ agenda k σ) (hz : s.level = 0) (x : Bank k (count (A k) s))
    (hx : ‖recordArray x‖ ≤ (2:ℝ)^(14*k)) : SegmentAt op L k s (root_dvd hs) x := by
  refine ⟨AstraWeighted.leaf (A k) k s hz,?_,⟨2,3,0,hb,leaf_certified (A k) k s hz⟩,?_⟩
  · refine Played.leaf _ hz ⟨σ,hσ,rfl,s,0,hs,.refl⟩ ?_ (leaf_finish (a := A k) hz x)
    intro i
    exact grain_bound hb.positive (x i) (((PiLp.norm_apply_le (recordArray x) i).trans hx).trans
      (pow_le_pow_right₀ (by norm_num) (by omega)))
  · exact leaf_action (A k) k s hz

theorem SegmentAt.responds (j : Pos k σ) (x : Bank k (M j))
    (h : SegmentAt op L k (item j) (root_dvd (belongs j)) x) :
    ∃ t, Script.Responds (Played op L) j x t := by
  obtain ⟨t,ok,budget,act⟩ := h
  exact ⟨t,ok,budget,act⟩

def BranchSupply (op : Cmd) (L : ℕ) := ∀ᶠ k : ℕ in atTop, ∀ σ ≤ k/2,
  ∀ j : Pos k σ, 0 < (item j).level → ∀ x : Bank k (M j),
    ‖recordArray x‖ ≤ (2:ℝ)^(14*k) → ∃ t, Script.Responds (Played op L) j x t

theorem Played.available (pos : BranchSupply op L) : Script.Available (Played op L) := by
  apply Script.available_iff.mpr
  filter_upwards [pos,budget_eventually 1 25 1] with k hp hb σ hs j x hx
  rcases Nat.eq_zero_or_pos (item j).level with hz|hl
  · have h := hb 2 3 0 (by rw [pow_one]; exact W_two k) (by decide) (leaf_branch k)
      (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (VisitDescent.walshW_pos k)))
    exact SegmentAt.responds j x (Played.leafSegment hs h _ (belongs j) hz x hx)
  · exact hp σ hs j hl x hx

theorem Played.build (point : PointMachine) (pos : ∃ op L, BranchSupply op L) : Nonempty Routes := by
  obtain ⟨op,L,h⟩ := pos
  exact Played.routes point (Played.available h)

#print axioms Played.build
end
end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

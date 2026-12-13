/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedLane
import AdaptiveWalshAstraWeightedCertificate

/-! Complete-child contraction, never contraction of arbitrary prefixes. The
actual order is the physical label-major, degree-minor serial program. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode Filter
open WalshGeneratedPhysical LevelRecursion VisitSplice
open private lanePlan_valid_aux from AdaptiveWalshVisitSegment
noncomputable section
set_option maxHeartbeats 1000000

def chain {n : ℕ} (ss : List (WalshTrajectorySegment n)) : WalshTrajectorySegment n :=
  ⟨concatSegmentsLen ss, concatSegmentsPlan ss⟩

variable {n w B d k : ℕ}

theorem certified_chain (ss : List (WalshTrajectorySegment n)) (hlen : ss.length ≤ B)
    (hc : ∀ s ∈ ss, Certified s w B d) : Certified (chain ss) w B (d+1) :=
  ⟨concatSegments_valid ss (fun s hs => (hc s hs).valid),
   segOfLevel_schedule ss _ _ _ hlen (fun s hs => (hc s hs).contract)
     (fun s hs => (hc s hs).schedule),
   exactInterval_concatSegments_le_one ss (fun s hs => (hc s hs).contract)⟩

variable {p : Parent} {prog : p.Plans} {vs : List (CoreVisit p.k)}

theorem certified_lift (v : CoreVisit p.k) (hc : Certified (prog v) w B d) :
    Certified (p.liftedVisitSegment prog v) w B d :=
  ⟨lanePlan_valid_aux _ _ hc.valid,
   visit_lane_schedule _ (one_le_pow₀ (by norm_num)) hc.schedule,
   exactInterval_lanePlan_le_one _ _ _ hc.contract⟩

theorem certified_visits (hlen : vs.length ≤ B)
    (hc : ∀ v ∈ vs, Certified (prog v) w B d) :
    Certified (chain (p.visitSegments prog vs)) w B (d+1) := by
  apply certified_chain _ (by simpa only [Parent.visitSegments,List.length_map] using hlen)
  intro s hs
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
  exact certified_lift v (hc v hv)

theorem budget_eventually (a m e : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ w B d : ℕ,
      w ≤ W k ^ a → 1 ≤ B → B ≤ W k ^ m →
      d+1 ≤ (Nat.log 2 k+1)*W k^e → Budget k w B d := by
  filter_upwards [joint_budget a m e, eventually_ge_atTop (1:ℕ)] with k hj hk w B d hw hb hB hd
  exact ⟨hk,hb,hj w B d hw hB hd⟩

/-- Directly on the records used by `p.jobs`, for any prefix of concrete
visits with certified children. The argument never needs a fictitious
schedule for unused visits or a branch that runs on ideal data. -/
theorem visits_output (hlen : vs.length ≤ B) (hc : ∀ v ∈ vs, Certified (prog v) w B d)
    (hb : Budget p.k w B (d+1)) (vol : count (A p.k) p.s ≤ 2^(2*p.k))
    (x : p.Bank) (hx : ‖recordArray x‖ ≤ (2:ℝ)^(17*p.k)) :
    let y := recordArray (vs.foldl (p.advance (p.actions prog)) x)
    ‖y‖ ≤ (2:ℝ)^(19*p.k) ∧
      ‖y - op (chain (p.visitSegments prog vs)) (recordArray x)‖ ≤ eps p.k ∧
      ‖y‖ ≤ ‖recordArray x‖ + eps p.k := by
  have h := certified_output (certified_visits hlen hc) hb vol x hx
  dsimp only [chain] at h
  rw [walshArrayRecords_concatSegments, p.visitSegments_foldl prog vs x] at h
  exact h

#print axioms certified_chain
#print axioms certified_lift
#print axioms budget_eventually
#print axioms certified_output
#print axioms visits_output
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

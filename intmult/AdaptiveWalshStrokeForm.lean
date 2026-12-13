/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeForward
import AdaptiveWalshAstraWeightedRulers

namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space FixedPoint
open VisitSplice WalshGeneratedPhysical Filter
open NativeSite.AstraMint.WalshStrokeThinBits
open private packedBank from AdaptiveWalshMomentSweep
open private degree from AdaptiveWalshScheduledChecks
open private markSlice from AdaptiveWalshMomentFold
noncomputable section
set_option maxHeartbeats 750000

theorem routePrice_le_forward (p : Parent) : routePrice p ≤ forwardTime p := by
  apply Nat.mul_le_mul_right
  exact (Nat.succ_le_succ (shiftCount_le_batchWidth p.k)).trans
    (Nat.le_self_pow (by decide : 9 ≠ 0) _)

def SweepOn (k₀ : ℕ) := ∀ {I : Type} (P : I → Parent) (x : (i : I) → (P i).Bank),
    (∀ i, k₀ ≤ (P i).k) → (∀ i, 2^((P i).k/2) ≤ count (A (P i).k) (P i).s) →
    BoundedTask (fun i => forwardTime (P i)) (fun i => (P i).volume)
      (fun i => send (seedInput (P i),tally (P i).k,packedBank (gather (P i) (x i))))
      (fun i => send (List.ofFn fun l : Check (P i).k =>
        markSlice (gather (P i) (formed (x i)) (degree l))))

variable {I : Type} {cut k₀ : ℕ} (s : SweepOn k₀) (P : I → Parent)
    (hP : ∀ i, WireReady cut (P i)) (h₀ : ∀ i, k₀ ≤ (P i).k) (u v : (i : I) → (P i).Bank)

include s hP h₀ in
theorem strokePack : BoundedTask (fun i => forwardTime (P i)) (fun i => (P i).volume)
    (fun i => send (input₀ (u i))) (fun i => send (packedBank (gather (P i) (formed (u i))))) := by
  have sweep := s P u h₀ (fun i => (hP i).lo)
  have prep := ((gather_task P u).right (fun i => send (tally (P i).k))).right
    (fun i => send (seedInput (P i)))
  have run := ((prep.compose sweep).left (fun i => send (padCtl (P i)))).compose (pad_task P u)
  refine run.bound 16 32 ?_ ?_
  all_goals
    intro i
    obtain ⟨hs,ht,hc,hv⟩ := seed_controls (P i)
    have hr := routePrice_le_forward (P i)
  · change size (seedInput (P i))+(size (tally (P i).k)+routePrice (P i))+
      forwardTime (P i) + (P i).volume + 1 ≤ _
    omega
  · change max (max ((P i).volume + size (tally (P i).k) + size (seedInput (P i)))
      (P i).volume + size (padCtl (P i))) (P i).volume + 1 ≤ _
    omega

include s hP h₀ in
theorem strokeForm : BoundedTask (fun i => forwardTime (P i)) (fun i => (P i).volume)
    (fun i => send (formInput (u i))) (fun i => send ((P i).words (formed (u i)))) := by
  have run := strokePack s P hP h₀ u
  have prep := ((run.right (fun i => send (ctrl₃ (P i)))).right
    (fun i => send (ctrl₂ (P i)))).right (fun i => send (ctrl₁ (P i)))
  refine (prep.compose (scatter_task P (fun i => formed (u i)))).bound 28 28 ?_ ?_
  all_goals
    intro i
    have hc := scatter_controls (P i)
    have hv := (seed_controls (P i)).2.2.2
    have hr := routePrice_le_forward (P i)
  · change size (ctrl₁ (P i)) + (size (ctrl₂ (P i)) + (size (ctrl₃ (P i)) +
      forwardTime (P i)))+routePrice (P i)+1 ≤ _
    omega
  · change max ((P i).volume + size (ctrl₃ (P i))+size (ctrl₂ (P i))+size (ctrl₁ (P i)))
      (P i).volume + 1 ≤ _
    omega

#print axioms strokeForm
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

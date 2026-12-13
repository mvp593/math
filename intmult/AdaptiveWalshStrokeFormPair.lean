/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeForm
import AdaptiveWalshAstraWeightedPrepare

namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space FixedPoint
open VisitSplice WalshGeneratedPhysical Filter
noncomputable section
set_option maxHeartbeats 750000
variable {I : Type} {cut k₀ : ℕ} (s : SweepOn k₀) (m : Minted cut) (P : I → Parent)
    (hP : ∀ i, WireReady cut (P i)) (h₀ : ∀ i, k₀ ≤ (P i).k) (u v : (i : I) → (P i).Bank)

include s m hP h₀ in
theorem strokeWire : BoundedTask (fun i => forwardTime (P i)) (fun i => (P i).volume)
    (fun i => send (single (u i))) (fun i => send (single (formed (u i)))) := by
  have run := strokeForm s P hP h₀ u
  have prep := m.apply P hP (fun i => (P i).words (u i))
    (fun i => ((P i).words_le (u i)).trans (by omega)) toForm toForm_easy
  have attach : Easy (fun q : PacketIn => (q.1,q)) := Easy.fst.pair Easy.identity
  have a := (BoundedTask.of_time attach).on fun i => single (u i)
  have b := (prep.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => congrArg send (toForm_eq (u i)))).compose run
  refine (a.compose (b.right (fun i => send (wire (P i))))).bound 8 8 ?_ ?_
  all_goals
    intro i
    have hw := (m.sizes _ (hP i)).1
    have hs := single_size m P hP u i
    have hr := (seed_controls (P i)).2.2.2.trans (routePrice_le_forward (P i))
  · change size (single (u i))+(size (wire (P i))+((P i).volume+forwardTime (P i)))+1 ≤ _
    omega
  · change max (size (single (u i))+size (single (u i)))
      (max (P i).volume (P i).volume+size (wire (P i))) + 1 ≤ _
    omega

include s m hP h₀ in
theorem strokePair : BoundedTask (fun i => forwardTime (P i)) (fun i => (P i).volume)
    (fun i => send (pair (u i) (v i)))
    (fun i => send (pairInput (u i) (v i),wire (P i))) := by
  let f (q : I × Bool) : (P q.1).Bank := if q.2 then u q.1 else v q.1
  have one := strokeWire s m (fun q : I × Bool => P q.1) (fun q => hP q.1) (fun q => h₀ q.1) f
  have dup := (BoundedTask.of_time split_easy).on (fun i => pair (u i) (v i))
  have a := (one.on (fun i => (i,true))).left (fun i => send (single (v i)))
  have b := (one.on (fun i => (i,false))).right (fun i => send (single (formed (u i))))
  refine (dup.compose ((a.compose b).left (fun i => send (wire (P i))))).bound 12 12 ?_ ?_
  all_goals
    intro i
    have hp := pair_size m P hP u v i
    have ha := single_size m P hP (fun i => formed (u i)) i
    have hb := single_size m P hP v i
    have hw := (m.sizes _ (hP i)).1
    have hr := (seed_controls (P i)).2.2.2.trans (routePrice_le_forward (P i))
  · change size (pair (u i) (v i)) + (forwardTime (P i)+(size (single (formed (u i)))+forwardTime (P i)))+1 ≤ _
    omega
  · change max (size (pair (u i) (v i))+size (pair (u i) (v i)))
      (max ((P i).volume+size (single (v i))) ((P i).volume+size (single (formed (u i))))+size (wire (P i)))+1 ≤ _
    omega

#print axioms strokePair
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

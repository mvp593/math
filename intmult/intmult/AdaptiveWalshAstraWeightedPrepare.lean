/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedRulers
import AdaptiveWalshAstraWeightedPair

/-! Whole physical front end from one compact wire and two incoming banks.
Keep the old wire as the final spectator for the post-conversion command. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space FixedPoint
open VisitSplice WalshGeneratedPhysical Filter
noncomputable section
set_option maxHeartbeats 1250000

abbrev Marks := List Dusk.Pair
abbrev PacketIn := Wire × Marks
abbrev PairIn := Wire × Marks × Marks

def toGather (r : Rulers) (x : Marks) :=
  (r.2.1.1,(r.2.1.2.1,r.2.1.1),(r.2.1.2.2.1,r.2.1.2.2.2),x)

def toForm (q : Rulers × Marks) :=
  let r := q.1
  (r.2.1.2.1,(r.2.1.1,r.2.1.2.1),(r.2.1.2.2.1,r.2.1.2.2.2),
    ((r.1.1,r.1.2.1,toGather r q.2),r.1.2.2.2,r.1.1))

theorem toForm_easy : Easy toForm := by unfold toForm toGather; fun_prop

variable {p : Parent}

theorem toForm_eq (x : p.Bank) : toForm (rulers p,p.words x) = formInput x := by
  unfold formInput ctrl₃
  rw [Nat.mul_comm (walshShiftCount p.k) (slabs p)]
  rfl

abbrev single (x : p.Bank) : PacketIn := (wire p,p.words x)
abbrev pair (u v : p.Bank) : PairIn := (wire p,p.words u,p.words v)

def splitInput (q : PairIn) := (((q.1,q.2.1),(q.1,q.2.2)),q.1)

theorem split_easy : Easy splitInput := by unfold splitInput; fun_prop

variable {I : Type} {cut : ℕ} (m : Minted cut) (P : I → Parent)
    (hP : ∀ i, WireReady cut (P i)) (u v : (i : I) → (P i).Bank)

include m hP in
theorem single_size (i : I) : size (single (u i)) ≤ 3*(P i).volume := by
  have h := (m.sizes _ (hP i)).1
  have hw := (P i).words_le (u i)
  have hv := (vol_dims (P i)).2.1
  have he : size (single (u i)) = size (wire (P i))+size ((P i).words (u i))+1 := size_prod _
  omega

include m hP in
theorem pair_size (i : I) : size (pair (u i) (v i)) ≤ 5*(P i).volume := by
  have h := (m.sizes _ (hP i)).1
  have hu := (P i).words_le (u i)
  have hw := (P i).words_le (v i)
  have hv := (vol_dims (P i)).2.1
  have he : size (pair (u i) (v i)) = size (wire (P i))+
      (size ((P i).words (u i))+size ((P i).words (v i))+1)+1 := by simp only [pair,size_prod]
  omega

include m hP in
theorem form_wire (hlog : ∀ i, 4076863488 ≤ Nat.clog 2 (2+(P i).k)) :
    ∃ C d D e : ℕ,
      BoundedTask (fun i => routePrice (P i)+(sweepBudget C d D e (P i)).1)
        (fun i => (P i).volume+(sweepBudget C d D e (P i)).2)
        (fun i => send (single (u i))) (fun i => send (single (formed (u i)))) := by
  obtain ⟨C,d,D,e,run⟩ := form_task P u hlog
  refine ⟨C,d,D,e,?_⟩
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
    have hr := (seed_controls (P i)).2.2.2
  · change size (single (u i))+(size (wire (P i))+((P i).volume+
      (routePrice (P i)+(sweepBudget C d D e (P i)).1)))+1 ≤ _
    omega
  · change max (size (single (u i))+size (single (u i)))
      (max (P i).volume ((P i).volume+(sweepBudget C d D e (P i)).2)+size (wire (P i))) + 1 ≤ _
    omega

structure SweepRate where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def SweepRate.budget (z : SweepRate) (p : Parent) := sweepBudget z.a z.b z.c z.d p

include m hP in
theorem prepare (hlog : ∀ i, 4076863488 ≤ Nat.clog 2 (2+(P i).k)) :
    ∃ z : SweepRate,
      BoundedTask (fun i => routePrice (P i)+(z.budget (P i)).1)
        (fun i => (P i).volume+(z.budget (P i)).2)
        (fun i => send (pair (u i) (v i)))
        (fun i => send (pairInput (u i) (v i),wire (P i))) := by
  let f (q : I × Bool) : (P q.1).Bank := if q.2 then u q.1 else v q.1
  obtain ⟨C,d,D,e,one⟩ := form_wire m (fun q : I × Bool => P q.1) (fun q => hP q.1) f (fun q => hlog q.1)
  refine ⟨⟨C,d,D,e⟩,?_⟩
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
    have hr := (seed_controls (P i)).2.2.2
  · let T := routePrice (P i)+(sweepBudget C d D e (P i)).1
    change size (pair (u i) (v i)) + (T+(size (single (formed (u i)))+T))+1 ≤ 12*(T+1)
    unfold T; omega
  · let V := (P i).volume+(sweepBudget C d D e (P i)).2
    change max (size (pair (u i) (v i))+size (pair (u i) (v i)))
      (max (V+size (single (v i))) (V+size (single (formed (u i))))+size (wire (P i)))+1 ≤ 12*(V+1)
    unfold V; omega

#print axioms form_wire
#print axioms prepare
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

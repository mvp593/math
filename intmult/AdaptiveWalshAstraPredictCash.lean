/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictTender
import AdaptiveWalshAstraPredictInvoice
import AdaptiveWalshVisitSpace

/-! The only local-work premise is a single ordinary command on the
actually reached (marker,state) pairs. Its linear bound automatically pays
for the immutable context and both end states. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Tape.Credit
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint InterchangeBatch
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical VisitSplice AdaptiveWalshVisitOverhead AdaptiveWalshVisitSpace
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

namespace Ticket
variable {p : Parent} {op : Cmd} {U V : ℕ} {m : Mark} {x y : Tree}

theorem counts (h : Ticket p op U m x y) : x.count ≤ U ∧ y.count ≤ U := by
  obtain ⟨_,_,run⟩ := h [] (fun _ => []) 0 (fun _ => le_rfl)
  have a := run.start 0; have b := run.finish 0
  rw [letters_here] at a b
  simp only [Tree.spell_length,letters,List.flatMap_nil,List.append_nil,Nat.zero_add,Tree.count] at a b
  omega

theorem mono (h : Ticket p op U m x y) (hu : U ≤ V) : Ticket p op V m x y :=
  fun env a b ha => (h env a b ha).mono (Nat.mul_le_mul_left _ hu) (Nat.add_le_add_left hu _) hu
end Ticket

variable (p : Parent) (d : Driver p) (src : CoreSource)

def Locals (op : Cmd) (L : ℕ) (x : State p) : Prop :=
  ∀ u ∈ log p d src x, Ticket p op (L*p.volume) (mark p u.1)
    (packed p u.2) (packed p (d.work u.1 u.2))

private theorem turns_append (bs cs : List (Block p.k)) (x : State p) :
    turns p d src (bs ++ cs) x = turns p d src bs x ++ turns p d src cs (bs.foldl (next p d src) x) := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append,turns,ih,List.foldl_cons]

variable {p d src} {x : State p} {op : Cmd} {L : ℕ}

theorem Locals.endpoints (h : Locals p d src op L x) :
    (packed p x).count ≤ L*p.volume ∧ (packed p (result p d src x)).count ≤ L*p.volume := by
  have left (b : Block p.k) (bs : List (Block p.k)) :
      (b,x) ∈ turns p d src (b::bs) x := by rw [turns]; exact List.mem_cons_self ..
  have right (b : Block p.k) (bs : List (Block p.k)) :
      (b,bs.foldl (next p d src) x) ∈ turns p d src (bs++[b]) x := by
    rw [turns_append,turns]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have end_eq (xs : List (Block p.k)) :
      (xs ++ [(0,Kind.finish (k := p.k))]).foldl (next p d src) x = d.work (0,Kind.finish (k := p.k)) (xs.foldl (next p d src) x) := by
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    simp only [next,visits,req,List.map_nil,List.foldl_nil,Prod.mk.eta]
  constructor
  · have a : ((walshWindowDegree p.k,.start),x) ∈ log p d src x := by
      rw [log,plan,List.cons_append,List.cons_append]
      apply left
    have u := (h _ a).counts.1
    exact u
  · let bs : List (Block p.k) := [(walshWindowDegree p.k,.start)] ++
      (scheduledDescending (walshWindowDegree p.k)).flatMap (pass p.k)
    have a : ((0,Kind.finish (k := p.k)),bs.foldl (next p d src) x) ∈ log p d src x := by
      rw [log,plan]; exact right _ bs
    have u := (h _ a).counts.2
    dsimp only at u
    rw [result,plan,end_eq bs]
    exact u

theorem ready {body : Cmd} {env : Env} {time : Projected → ℕ} {S i C K : ℕ}
    (hw : p.s.w = componentBits p.k) (hcnt : count (A p.k) p.s ≤ 2^(2*p.k))
    (hprice : priceBracket p i C ≤ 4*p.volume)
    (m : Locals p d src op L x)
    (child : ∀ j ∈ reachedJobs p d src x, Port.Permit body env time S (reached j)) :
    ∀ e ∈ events p d src x,
      e.input.count ≤ (L+2)*p.volume ∧ Valid p op body env time i C K ((L+2)*p.volume) S e := by
  have hv := volume_pos p
  have pos : p.volume ≤ (L+2)*p.volume := Nat.le_mul_of_pos_left _ (by omega)
  have up : L*p.volume ≤ (L+2)*p.volume := Nat.mul_le_mul_right _ (by omega)
  intro e he
  obtain ⟨u,hu,he⟩ := List.mem_flatMap.mp he
  have w := m u hu
  rcases List.mem_cons.mp he with rfl|h
  · exact ⟨w.counts.1.trans up,w.mono up⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  have a := actual p d src x body env time S child u hu j hj
  have o := job_overhead_le_actual (K := K) p (d.prog u.1) (visits src (canonical p.k) u.1)
    (d.work u.1 u.2).1 hw hcnt hprice j hj
  have s := job_side_le p (d.prog u.1) (visits src (canonical p.k) u.1) (d.work u.1 u.2).1 j hj
  have r := p.jobs_row_le (d.prog u.1) (visits src (canonical p.k) u.1) (d.work u.1 u.2).1 j hj
  refine ⟨?_,o.trans (Nat.mul_le_mul_left _ pos),s.trans (Nat.mul_le_mul_left _ pos),a⟩
  have b := w.counts.2
  change (send j.row).count ≤ _ at r
  simp only [packed,Event.input,Tree.count,Nat.add_mul] at b ⊢
  omega

#print axioms Locals.endpoints
#print axioms ready
end
end AdaptiveTape.SharedExecution.AstraPredict.Tape.Credit
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

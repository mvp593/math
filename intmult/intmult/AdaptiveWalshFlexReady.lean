/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexDispatch
import AdaptiveWalshAstraPredictCash

namespace AdaptiveTape.SharedExecution.AstraPredict.Tape.SplitCost
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint InterchangeBatch
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical VisitSplice AdaptiveWalshVisitOverhead AdaptiveWalshVisitSpace
open private turns_append from AdaptiveWalshAstraPredictCash
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 1024

variable {p : Parent} {op : Cmd} {T U : ℕ} {m : Mark} {x y : Tree}

theorem Ticket.counts (h : Ticket p op T U m x y) : x.count ≤ U ∧ y.count ≤ U := by
  obtain ⟨_,_,run⟩ := h [] (fun _ => []) 0 (fun _ => le_rfl)
  have a := run.start 0; have b := run.finish 0
  rw [letters_here] at a b
  simp only [Tree.spell_length,letters,List.flatMap_nil,List.append_nil,Nat.zero_add,Tree.count] at a b
  omega

theorem Ticket.mono {V R : ℕ} (h : Ticket p op T U m x y) (ht : T ≤ V) (hu : U ≤ R) :
    Ticket p op V R m x y := fun env a b ha =>
  (h env a b ha).mono (Nat.mul_le_mul_left _ ht) (Nat.add_le_add_left hu _) hu

def Locals (p : Parent) (d : Driver p) (src : CoreSource) (op : Cmd) (T U : ℕ) (x : State p) :=
  ∀ u ∈ log p d src x, Ticket p op T U (mark p u.1) (packed p u.2) (packed p (d.work u.1 u.2))

variable {d : Driver p} {src : CoreSource} {z : State p}

theorem Locals.ends (h : Locals p d src op T U z) :
    (packed p z).count ≤ U ∧ (packed p (result p d src z)).count ≤ U := by
  let bs : List (Block p.k) := [(walshWindowDegree p.k,.start)] ++
      (scheduledDescending (walshWindowDegree p.k)).flatMap (pass p.k)
  have left (b : Block p.k) (cs : List (Block p.k)) :
      (b,z) ∈ turns p d src (b::cs) z := by rw [turns]; exact List.mem_cons_self ..
  have right (b : Block p.k) (cs : List (Block p.k)) :
      (b,cs.foldl (next p d src) z) ∈ turns p d src (cs++[b]) z := by
    rw [turns_append,turns]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have a : ((walshWindowDegree p.k,.start),z) ∈ log p d src z := by
    rw [log,plan,List.cons_append,List.cons_append]; apply left
  have b : ((0,Kind.finish (k := p.k)),bs.foldl (next p d src) z) ∈ log p d src z := by
    rw [log,plan]; exact right _ bs
  have end_eq (xs : List (Block p.k)) :
      (xs ++ [(0,Kind.finish (k := p.k))]).foldl (next p d src) z =
        d.work (0,Kind.finish (k := p.k)) (xs.foldl (next p d src) z) := by
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    simp only [next,visits,req,List.map_nil,List.foldl_nil,Prod.mk.eta]
  refine ⟨(h _ a).counts.1,?_⟩
  have out := (h _ b).counts.2
  dsimp only at out
  rw [result,plan,end_eq bs]
  exact out

theorem ready {body : Cmd} {env : Env} {time : Projected → ℕ} {S i C K R V : ℕ}
    (hw : p.s.w = componentBits p.k) (hcnt : count (A p.k) p.s ≤ 2^(2*p.k))
    (hprice : priceBracket p i C ≤ 4*p.volume) (ht : T ≤ V) (hu : U + 2*p.volume ≤ R)
    (loc : Locals p d src op T U z)
    (child : ∀ j ∈ reachedJobs p d src z, Port.Permit body env time S (reached j)) :
    ∀ e ∈ events p d src z,
      e.input.count ≤ R ∧ Valid p op body env time i C K V R S e := by
  have hv := volume_pos p
  have pos : p.volume ≤ R := by omega
  intro e he
  obtain ⟨u,hu',he⟩ := List.mem_flatMap.mp he
  have w := loc u hu'
  rcases List.mem_cons.mp he with rfl|h
  · exact ⟨w.counts.1.trans (by omega),w.mono ht (by omega)⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  have a := actual p d src z body env time S child u hu' j hj
  have o := job_overhead_le_actual (K := K) p (d.prog u.1) (visits src (canonical p.k) u.1)
    (d.work u.1 u.2).1 hw hcnt hprice j hj
  have s := job_side_le p (d.prog u.1) (visits src (canonical p.k) u.1) (d.work u.1 u.2).1 j hj
  have r := p.jobs_row_le (d.prog u.1) (visits src (canonical p.k) u.1) (d.work u.1 u.2).1 j hj
  refine ⟨?_,o.trans (Nat.mul_le_mul_left _ pos),s.trans (Nat.mul_le_mul_left _ pos),a⟩
  have b := w.counts.2
  change (send j.row).count ≤ _ at r
  simp only [packed,Event.input,Tree.count] at b ⊢
  omega

#print axioms Locals.ends
#print axioms ready
end
end AdaptiveTape.SharedExecution.AstraPredict.Tape.SplitCost
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

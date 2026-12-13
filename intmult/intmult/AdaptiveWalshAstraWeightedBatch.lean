/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedRequests

/-! A single command for all checks of the reached pair. The clock pays
one actual solver charge per physical site and the peak pays it only once.
No preassembled counters or solve packet is an input. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space
open VisitSplice WalshGeneratedPhysical
noncomputable section
set_option maxHeartbeats 1150000
variable {p : Parent}

abbrev batchInput (s : Signs p) (u v : p.Bank) :=
  ((tally (sites p),tally p.k),signList s,columnInput u,columnInput v)

theorem column_input_size (x : p.Bank) : size (columnInput x) ≤ 28*p.volume := by
  have hx := p.words_le x
  have hv := scatter_controls p
  obtain ⟨_,hp,hm,hr,hc,_⟩ := vol_dims p
  simp only [ctrl₁,ctrl₂,ctrl₃,size_prod,size_tally,tally_length,
    Nat.mul_comm (walshShiftCount p.k) (slabs p)] at hv
  have hge := (physical_positive p).1
  have hi := (physical_positive p).2.2
  have ht := Nat.le_mul_of_pos_right (slabs p) hi
  have hh := Nat.le_mul_of_pos_left (cells p) hge
  have he := dimensions p
  have h₁ := Nat.le_mul_of_pos_right (slabs p*walshShiftCount p.k) hi
  have h₂ := Nat.le_mul_of_pos_right (extent p) (show 0 < 384*p.k+24 by omega)
  have h₃ : extent p*(384*p.k+24)+1 = p.volume := rfl
  change slabs p ≤ sites p at ht
  change cells p ≤ sites p at hh
  simp only [columnInput,gatherInput,routeInput,size_prod,size_tally,tally_length]
  omega

theorem batch_input_size (s : Signs p) (u v : p.Bank) : size (batchInput s u v) ≤ 72*p.volume := by
  have hs := sign_size s
  have hu := column_input_size u
  have hv := column_input_size v
  have ht : size (tally (sites p)) ≤ 3*p.volume := by
    have hm := (vol_dims p).2.2.1
    have hp := (vol_dims p).2.1
    rw [size_tally,tally_length]; omega
  have hk := (seed_controls p).2.1
  have hp := (vol_dims p).2.1
  have e : size (batchInput s u v) = size (tally (sites p)) + size (tally p.k) +
      size (signList s) + size (columnInput u) + size (columnInput v)+4 := by
    simp only [batchInput,size_prod]; ring
  omega

variable {I : Type} (P : I → Parent) (s : (i : I) → Signs (P i))
    (u v : (i : I) → (P i).Bank)

theorem feed_task : BoundedTask (fun i => routePrice (P i)) (fun i => (P i).volume)
    (fun i => send (batchInput (s i) (u i) (v i))) (fun i => send (feed (s i) (u i) (v i))) := by
  let h i := (tally (sites (P i)),tally (P i).k)
  let d i := (signList (s i),columnInput (u i),columnInput (v i))
  have dup := ((BoundedTask.of_time generate).on h).left (fun i => send (d i))
  have a := (columns_task P u).left (fun i => send (columnInput (v i)))
  have b := (columns_task P v).right (fun i => send (columns (u i)))
  have pair := ((a.compose b).right (fun i => send (signList (s i)))).right
    (fun i => send (widths (P i)))
  have first : BoundedTask (fun i => (sites (P i)+1)*size (tally (P i).k))
      (fun i => size (h i)+(sites (P i)+1)*size (tally (P i).k)+size (d i))
      (fun i => send (batchInput (s i) (u i) (v i)))
      (fun i => send (widths (P i),d i)) := by
    refine dup.conform ?_ ?_ (fun _ => rfl) ?_
    · intro i; simp [h,tally_length]
    · intro i; simp only [h,tally_length]; rfl
    · intro i; simp only [h,tally_length,widths,List.ofFn_const]; rfl
  refine (first.compose pair).bound 32 80 ?_ ?_
  all_goals
    intro i
    have hp := (seed_controls (P i)).2.2.2
    have hv := (vol_dims (P i)).2.1
    have ht := widths_size (P i)
    have hx := columns_size (u i)
    have hy := column_input_size (v i)
    have hz := sign_size (s i)
    have hd := batch_input_size (s i) (u i) (v i)
    have he : size (batchInput (s i) (u i) (v i)) = size (h i)+size (d i)+1 := size_prod _
  · change (sites (P i)+1)*size (tally (P i).k) + (size (widths (P i)) + (size (signList (s i))+
      (routePrice (P i)+(size (columns (u i))+routePrice (P i)))))+1 ≤ _
    omega
  · change max (size (h i)+(sites (P i)+1)*size (tally (P i).k)+size (d i))
      (max ((P i).volume+size (columnInput (v i))) ((P i).volume+size (columns (u i))) +
        size (signList (s i))+size (widths (P i)))+1 ≤ _
    omega

theorem requests_task : BoundedTask (fun i => routePrice (P i)) (fun i => (P i).volume)
    (fun i => send (batchInput (s i) (u i) (v i)))
    (fun i => send ((requests (s i) (u i) (v i)).map packet)) := by
  have prep := (BoundedTask.of_time pack_easy).on (fun i => feed (s i) (u i) (v i))
  refine (((feed_task P s u v).compose prep).conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun i => congrArg send (pack_eq _ _ _))).bound 20 38 ?_ ?_
  all_goals
    intro i
    have h := feed_size (s i) (u i) (v i)
    have hp := (seed_controls (P i)).2.2.2
  · change routePrice (P i)+size (feed (s i) (u i) (v i))+1 ≤ _; omega
  · change max (P i).volume (size (feed (s i) (u i) (v i))+size (feed (s i) (u i) (v i)))+1 ≤ _; omega

theorem batch_task (part : Bool) : ∃ z : Price,
    let privateCost i := peakPay z (requests (s i) (u i) (v i))
    let stored i := size (replies part (s i) (u i) (v i))
    BoundedTask (fun i => routePrice (P i)+stored i+sites (P i)*privateCost i)
      (fun i => (P i).volume+stored i+privateCost i)
      (fun i => send (batchInput (s i) (u i) (v i)))
      (fun i => send (replies part (s i) (u i) (v i))) := by
  obtain ⟨z,task⟩ := stream part
  refine ⟨z,?_⟩
  intro privateCost stored
  have run := (requests_task P s u v).compose (task.on fun i => requests (s i) (u i) (v i))
  refine (run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => congrArg send (answers part _ _ _))).bound 20 20 ?_ ?_
  all_goals
    intro i
    have ht := feed_size (s i) (u i) (v i)
    have hs := pack_size (s i) (u i) (v i)
    have hp := (seed_controls (P i)).2.2.2
    have len : (requests (s i) (u i) (v i)).length = sites (P i) := List.length_ofFn
    simp only [answers,len,privateCost,stored]
    omega

#print axioms batch_input_size
#print axioms feed_task
#print axioms requests_task
#print axioms batch_task
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

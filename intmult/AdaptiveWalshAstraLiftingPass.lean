/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraLiftingTicket

/-! Evaluate one more shift *without duplicating the column on the
input tape*. The already completed output records are parked. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted.Lift.Site
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space FixedPoint
noncomputable section
set_option maxHeartbeats 500000

abbrev Base := Tally × List Dusk.Pair
abbrev Hold := Base × List Dusk.Pair
variable (s : Site)

def compute (d : Word) (x : Base) :=
  let a : Carry := (Dusk.mark (0 : Record x.1.length), ((false,d),[true]))
  scale (tally (9*x.1.length),(runStages act x.2.reverse a).1)

theorem compute_eq (b : s.Idx) : compute (s.key b) s.base = s.result b := by
  have h : b.val < 2 ^ bits s.k := b.isLt.trans_le (Nat.le_pow_clog (by decide) _)
  have z : Dusk.mark (0 : Record (tally s.k).length) = Dusk.mark (0 : Record s.k) :=
    congrArg (fun n => Dusk.mark (0 : Record n)) (tally_length s.k)
  have rev : s.marks.reverse = (List.finRange (walshRepairChecks s.k)).reverse.map
      (fun i => Dusk.mark (s.f i)) := (s.row b).reverse_eq
  unfold compute base
  dsimp only
  rw [z,tally_length,rev]
  change scale (_, (runStages act _ (state (bits s.k) b.val (0 : Record s.k))).1) = _
  rw [stream_output]
  exact (scale_mark _ _).trans (congrArg Dusk.mark ((s.row b).output_exact h))

def visit (d : Word) (a : Hold) : Hold := (a.1,compute d a.1 :: a.2)
def ok (d : Word) (a : Hold) := (∃ b, d = s.key b) ∧ a.1 = s.base ∧ size a.2 ≤ 400*s.ticket

theorem base_size : size s.base ≤ 400*s.ticket := by
  have hs : size s.marks = walshRepairChecks s.k * (384*s.k+24)+1 :=
    (Row.words_size ⟨s.k,walshRepairChecks s.k,bits s.k,0,s.f⟩)
  have h : walshRepairChecks s.k ≤ walshShiftCount s.k := Nat.div_le_self ..
  have y := Nat.mul_le_mul h (show 384*s.k+24 ≤ 384*(s.k+1) by omega)
  rw [Nat.mul_left_comm] at y
  rw [base,size_prod,size_tally,tally_length,hs,ticket,Nat.add_mul,Nat.one_mul,Nat.mul_add 400 (_*_)]
  omega

theorem least : s.k+1 ≤ s.ticket := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem key_size (b : s.Idx) : size (s.key b) ≤ 2*s.ticket := by
  rw [key,size_word,phrase_length]; have := s.least; have := s.bit_bound; omega

theorem result_size (b : s.Idx) : size (s.result b) = 384*s.k+23 := record_size _ _

theorem visit_task :
    let I := {p : Site × Word × Hold // ok p.1 p.2.1 p.2.2}
    BoundedTask (fun i : I => i.val.1.ticket) (fun i => i.val.1.ticket)
      (fun i => send i.val.2) (fun i => send (visit i.val.2.1 i.val.2.2)) := by
  intro I
  let b (i : I) := Classical.choose i.property.1
  let a (i : I) := i.val.2.2
  have hb (i : I) : i.val.2.1 = i.val.1.key (b i) := Classical.choose_spec i.property.1
  have ha (i : I) : (a i).1 = i.val.1.base := i.property.2.1
  have prep : Easy (fun p : Word × Hold => ((p.2.1.1,p.1,p.2.1.2),p.2)) := by fun_prop
  have post : Easy (fun p : Dusk.Pair × Hold => (p.2.1,p.1 :: p.2.2)) := by fun_prop
  let mid (i : I) := (i.val.1.result (b i), a i)
  have main : BoundedTask (fun i : I => i.val.1.ticket) (fun i => i.val.1.ticket + size (a i))
      (fun i => send (((a i).1.1,i.val.2.1,(a i).1.2),a i)) (fun i => send (mid i)) := by
    have call := (one.on (fun i : I => ⟨i.val.1,b i⟩)).left (fun i => send (a i))
    refine call.conform (fun _ => rfl) (fun _ => rfl) ?_ (fun _ => rfl)
    intro i; rw [ha,hb]; rfl
  have run := ((BoundedTask.of_time (prep.on (fun i : I => i.val.2))).compose main).compose
    (BoundedTask.of_time (post.on mid))
  refine (run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_).bound 5000 5000 ?_ ?_
  · intro i
    change send ((a i).1,i.val.1.result (b i) :: (a i).2) = send ((a i).1,compute i.val.2.1 (a i).1 :: (a i).2)
    rw [hb,ha,compute_eq]
  all_goals
    intro i
    have u := i.val.1.least
    have v := i.val.1.base_size
    have w : size (a i).2 ≤ 400*i.val.1.ticket := i.property.2.2
    have y : size (a i) ≤ 801*i.val.1.ticket := by rw [size_prod,ha]; omega
    have h : size i.val.2 ≤ 804*i.val.1.ticket := by
      rw [size_prod,hb]; have := i.val.1.key_size (b i); unfold a at y; omega
    have z : size (mid i) ≤ 1200*i.val.1.ticket := by unfold mid; rw [size_prod,result_size]; dsimp only; omega
    have e : (send i.val.2).count = size i.val.2 := rfl
    have f : (send (mid i)).count = size (mid i) := rfl
    omega

#print axioms compute_eq
#print axioms visit_task
end
end AdaptiveTape.SharedExecution.AstraWeighted.Lift.Site
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraLiftingBank

/-! From physical columns and one pair of unary rulers to complete,
ascending, marked shift rows at every place. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted.Lift.Rack
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space FixedPoint
noncomputable section
set_option maxHeartbeats 500000
variable (r : Rack)

def header := (tally (bits r.k),tally r.k)
def columns := r.rows.map Site.marks
def input := (r.header,r.columns)

theorem header_bound : size r.header ≤ 4*r.rate := by
  have h : bits r.k ≤ r.k := (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans r.narrow
  have y : r.k+1 ≤ r.rate := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [header,size_prod,size_tally,size_tally,tally_length,tally_length]; omega

theorem columns_bound : size r.columns ≤ 405*r.peak := by
  apply r.mass
  intro s
  have := s.base_size
  unfold Site.base at this; rw [size_prod] at this; dsimp only at this; omega

theorem broadcast : BoundedTask peak peak (fun r => send r.input) (fun r => send r.request) := by
  have start := BoundedTask.of_time ((Cartesian.broadcastLeft (X := Tally × Tally)
    (Y := List Dusk.Pair)).on input)
  refine (start.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_).bound 420 900 ?_ ?_
  · intro r
    simp only [input,columns,request,rows,List.map_map,List.map_ofFn]; rfl
  all_goals
    intro r
    have h : (r.m+1)*size r.header ≤ 4*r.peak := by
      rw [peak,Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ r.header_bound
    have := r.header_bound
    have := r.columns_bound
    have := r.bounds.2.1
    have e : (send r.input).count = size r.header + size r.columns + 1 := size_prod _
    have u : r.columns.length = r.m := by rw [columns,List.length_map,count]
    change (send (r.header,r.columns)).count = _ at e
    simp only [input,u]
    omega

theorem execute : BoundedTask time peak (fun r => send r.input) (fun r => send r.output) := by
  refine (broadcast.compose scan).bound 2 2 ?_ ?_ <;> intro r
  all_goals have := r.bounds.2.2; omega

theorem concrete {I : Type} (k m : I → ℕ) (small : ∀ i, walshShiftCount (k i) ≤ k i)
    (f : (i : I) → Fin (m i) → Fin (walshRepairChecks (k i)) → Record (k i)) :
    let volume i := (m i+1)*((walshShiftCount (k i)+1)*(k i+1))
    BoundedTask (fun i => (walshShiftCount (k i)+1)*volume i) volume
      (fun i => send ((tally (bits (k i)),tally (k i)),
        List.ofFn fun j => List.ofFn fun l => Dusk.mark (f i j l)))
      (fun i => send (List.ofFn fun j : Fin (m i) => List.ofFn fun b : Fin (walshShiftCount (k i)) =>
        Dusk.mark (realLeg b.val (f i j)))) := by
  intro volume
  have run := execute.on (fun i => (⟨k i,small i,m i,f i⟩ : Rack))
  refine run.conform (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro i; simp only [input,columns,rows,List.map_ofFn]; rfl
  · intro i; simp only [output,rows,List.map_ofFn]; rfl

#print axioms broadcast
#print axioms execute
#print axioms concrete
end
end AdaptiveTape.SharedExecution.AstraWeighted.Lift.Rack
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

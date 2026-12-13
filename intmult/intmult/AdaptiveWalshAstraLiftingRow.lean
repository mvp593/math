/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraLiftingFold

/-! Ordinary tape row, from one marked column in ascending check order,
its shift ordinal and unary k. No initial carry or arithmetic films. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted.Lift
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space FixedPoint
open private exactFraction exactFraction_spec from AdaptiveWalshGeneratedNodeIdentity
noncomputable section
set_option maxHeartbeats 500000

private theorem multiple_easy (m : ℕ) : Easy (fun u : Tally => tally (m*u.length)) := by
  induction m with
  | zero => simp only [Nat.zero_mul]; exact Easy.const _
  | succ m ih =>
    have z (u : Tally) : tally ((m+1)*u.length) = tally (m*u.length) ++ u := by
      rw [Nat.succ_mul, tally,List.replicate_add]; exact congrArg (List.replicate _ () ++ ·) (recover_tally u)
    simp only [z]; fun_prop

private def seed (u : Tally) := Dusk.mark (0 : Record u.length)

private theorem seed_easy : Easy seed := by
  have h (n : ℕ) : phrase n 0 = List.replicate n false := by
    induction n with
    | zero => rfl
    | succ n ih => simp [phrase,ih,List.replicate_succ]
  have y (u : Tally) : Dusk.mark (0 : Record u.length) =
      (fill false (tally (96*u.length) ++ tally 5),fill false (tally (96*u.length) ++ tally 5)) := by
    simp [Dusk.mark,Dusk.trip,h]
    simp [componentBits,fill,tally]
    rw [List.replicate_add, List.replicate_add,List.append_assoc]; rfl
  unfold seed
  simp only [y]
  have a := multiple_easy 96
  fun_prop

namespace Row
variable (r : Row)

abbrev Input := Tally × Word × List Dusk.Pair

def input : Input := (tally r.k,phrase r.m r.b,r.words)
def prepared := ((r.words.reverse,r.register),tally (9*r.k))
def done := (state r.m r.b r.answer,tally (9*r.k))
def output := walshGrainMulAdd (compact (9*r.k+1) (2^(9*r.k))) r.answer 0

theorem input_size : size r.input = r.dataSize + 2*r.k + 2*r.m + 4 := by
  rw [input,size_prod,size_prod,words_size,size_tally,size_word,tally_length,phrase_length]; omega

theorem done_size : size r.done = 402*r.k + 2*r.m + 33 := by
  rw [done,size_prod,state_size,size_tally,tally_length]; omega

theorem input_task : BoundedTask (fun r : Row => size r.input) (fun r => size r.input + size r.input)
    (fun r => send r.input) (fun r => send r.prepared) := by
  have prep : Easy (fun p : Input => ((p.2.2.reverse, seed p.1,
      ((false,p.2.1),[true])),tally (9*p.1.length))) := by
    exact (Easy.pair (by fun_prop) ((Easy.fst.compose seed_easy).pair (by fun_prop))).pair
      (Easy.fst.compose (multiple_easy 9))
  refine (BoundedTask.of_time (prep.on input)).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
  intro r
  have s (k : ℕ) : seed (tally k) = Dusk.mark (0 : Record k) :=
    congrArg (fun n => Dusk.mark (0 : Record n)) (tally_length k)
  simp only [input,s,tally_length]; rfl

theorem output_task : BoundedTask (fun r : Row => size r.done) (fun r => size r.done + size r.done)
    (fun r => send r.done) (fun r => send (Dusk.mark r.output)) := by
  have finish : Easy (fun p : Carry × Tally => scale (p.2,p.1.1)) :=
    (by fun_prop : Easy (fun p : Carry × Tally => (p.2,p.1.1))).compose scale_easy
  refine (BoundedTask.of_time (finish.on done)).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
  intro r; exact congrArg send (scale_mark _ _)

theorem output_exact (hb : r.b < 2^r.m) : r.output = realLeg r.b r.f := by
  have h : 2^(9*r.k) < (2:ℕ)^(9*r.k+1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have e : hermiteFractionValue (compact (9*r.k+1) (2^(9*r.k))) = (2:ℚ)^(9*r.k) := by
    rw [compact_value h]; push_cast; rfl
  have c : (fun (a : Record r.k) (l : Fin r.n) => walshGrainMulAdd (compact r.m r.b) a (r.f l)) =
      fun a l => walshGrainMulAdd (exactFraction r.b) a (r.f l) := by
    funext a l; exact AstraPredict.Mac.substitute (compact_valid _ _) (compact_value hb) _ _
  unfold output answer realLeg go
  rw [c,AstraPredict.Mac.substitute (compact_valid _ _) e]

#print axioms input_task
#print axioms output_task
#print axioms output_exact
end Row
end
end AdaptiveTape.SharedExecution.AstraWeighted.Lift
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

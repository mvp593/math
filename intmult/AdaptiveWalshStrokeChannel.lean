/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeFold
import AdaptiveWalshStrokeDivide

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Channel
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space
open AstraPredict.Mac
open private pull_length from AdaptiveWalshPackedRational
noncomputable section
set_option maxHeartbeats 600000
abbrev Row := Grid.Coef × Dusk.Pair × Dusk.Pair
abbrev Job := Tally × Tally × Word × List Row

def decode (b : Bool) (x : Dusk.Pair) := Grid.pull (bif b then x.1 else x.2)
def unpack (b : Bool) (e : Row) : List TermPair :=
  [(e.1.1,decode b e.2.1),(e.1.2,decode b e.2.2)]
def data (b : Bool) (p : Job) := p.2.2.2.flatMap (unpack b)
def init (p : Job) : Grid.S := (false,fill false (p.1 ++ [()]))
def header (p : Job) := (p.1,p.2.1,p.2.2.1)
def arg (b : Bool) (p : Job) : DivideIn := (p.1,p.2.1,p.2.2.1,total (data b p) (init p))
def price (p : Job) (m : ℕ) := (size p+1)*(m+2)*(2*p.2.2.2.length+1)
def Short (p : Job) (m : ℕ) := p.2.2.1.length ≤ m ∧ ∀ e ∈ p.2.2.2,
  e.1.1.2.length ≤ m ∧ e.1.2.2.length ≤ m

private theorem terms_easy (b : Bool) : Easy (unpack b) := by
  have h : Easy (decode b) := by
    cases b
    · exact Easy.snd.compose Grid.facile_pull
    · exact Easy.fst.compose Grid.facile_pull
  unfold unpack
  fun_prop

private theorem data_bounds (b : Bool) (p : Job) :
    size (data b p,init p)+1 ≤ 4*(size p+1) ∧ (data b p).length = 2*p.2.2.2.length := by
  have h (l : List Row) : size (l.flatMap (unpack b)) ≤ 2*size l ∧ (l.flatMap (unpack b)).length = 2*l.length := by
    induction l with
    | nil => simp [size_nil]
    | cons e l ih =>
      rw [List.flatMap_cons]
      cases b <;> simp only [unpack,List.cons_append,List.nil_append,size_cons,size_prod,
        size_word,size_bit,decode,Bool.cond_false,Bool.cond_true,pull_length,List.length_cons] at ih ⊢ <;> omega
  refine ⟨?_,(h _).2⟩
  have hl := (h p.2.2.2).1
  simp only [data,init,size_prod,size_word,size_bit,size_tally,fill,List.length_map,List.length_append,
    List.length_cons,List.length_nil] at hl ⊢
  omega

private theorem narrow (b : Bool) {p : Job} {m : ℕ} (h : Short p m) :
    ∀ d ∈ data b p, d.1.2.length ≤ m := by
  intro d hd
  obtain ⟨e,he,hmem⟩ := List.mem_flatMap.mp hd
  simp only [unpack,List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl|rfl
  · exact (h.2 e he).1
  · exact (h.2 e he).2

private theorem prep (b : Bool) : Easy (fun p : Job => (header p,data b p,init p)) := by
  have h : Easy (data b) := Easy.snd.sndCompose.sndCompose.compose ((terms_easy b).mapping.compose Easy.flatten)
  unfold init header
  fun_prop

private def put (q : (Tally × Tally × Word) × Grid.S) : DivideIn := (q.1.1,q.1.2.1,q.1.2.2,q.2)
private def mid (b : Bool) (p : Job) := (header p,total (data b p) (init p))

theorem lower (p : Job) (m : ℕ) : (size p+1)*(m+2) ≤ price p m := Nat.le_mul_of_pos_right _ (by omega)
theorem base (p : Job) (m : ℕ) : size p+1 ≤ price p m :=
  (Nat.le_mul_of_pos_right _ (by omega : 0 < m+2)).trans (lower p m)

private theorem light (b : Bool) {p : Job} {m : ℕ} (h : Short p m) :
    size (header p) ≤ size p ∧ size (mid b p)+1 ≤ 6*(size p+1) ∧ size (arg b p)+1 ≤ 6*(size p+1) := by
  have hs : size (header p) ≤ size p := by simp only [header,size_prod]; omega
  have ht := total_size _ (init p) _ (narrow b h)
  have hd := (data_bounds b p).1
  have hm : size (mid b p) = size (header p)+size (total (data b p) (init p))+1 := rfl
  have ha : size (arg b p) = size (mid b p) := by simp only [arg,mid,header,size_prod]; omega
  omega

variable {I : Type} (p : I → Job) (m : I → ℕ) (h : ∀ i, Short (p i) (m i))
include h in
theorem run (b : Bool) : BoundedTask (fun i => price (p i) (m i)) (fun i => size (p i))
    (fun i => send (p i)) (fun i => send (shiftDivide (arg b (p i)))) := by
  have a := (BoundedTask.of_time (prep b)).on p
  have t := total_task (fun i => data b (p i)) (fun i => init (p i)) m (fun i => narrow b (h i))
  have c := (BoundedTask.of_time (show Easy put by unfold put; fun_prop)).on (fun i => mid b (p i))
  have d := shiftDivide_task.on (fun i => arg b (p i))
  refine (((a.compose (t.right (fun i => send (header (p i))))).compose c).compose d).bound 34000 34000 ?_ ?_
  all_goals
    intro i
    obtain ⟨hh,hm,ha⟩ := light b (h i)
    obtain ⟨hs,hl⟩ := data_bounds b (p i)
  · change size (p i) + (size (header (p i)) + 8210*((size (data b (p i),init (p i))+1)*(m i+2))*
      ((data b (p i)).length+1)) + size (mid b (p i)) + 40*((size (arg b (p i))+1)*( (p i).2.2.1.length+1))+1 ≤ _
    rw [hl,Nat.mul_assoc 8210]
    have hx := Nat.mul_le_mul_right (2*(p i).2.2.2.length+1) (Nat.mul_le_mul_right (m i+2) hs)
    rw [Nat.mul_assoc 4,Nat.mul_assoc 4] at hx
    have hy := Nat.mul_le_mul ha (show (p i).2.2.1.length+1 ≤ m i+2 by have := (h i).1; omega)
    rw [Nat.mul_assoc 6] at hy
    have hv := base (p i) (m i)
    have hw := lower (p i) (m i)
    unfold price at *
    omega
  · change max (max (max (size (p i)+size (p i)) (8210*(size (data b (p i),init (p i))+1)+size (header (p i))))
      (size (mid b (p i))+size (mid b (p i)))) (40*(size (arg b (p i))+1))+1 ≤ _
    omega

def response (b : Bool) (q : Job) := shiftDivide (arg b q)
def close (z : Grid.S) : Grid.S := (z.1,z.2 ++ [false])
def pack (z : Grid.Coef) := Grid.spell (close z.1,close z.2)
def answer (q : Job) := pack (response true q,response false q)

theorem count (q : Job) (b : Bool) : size (response b q) ≤ size q+2 := by
  simp only [response,shiftDivide,arg,size_prod,size_tally,size_word,size_bit,streamingCoefficientQuotient_length]
  omega

include h in
theorem both : BoundedTask (fun i => price (p i) (m i)) (fun i => size (p i))
    (fun i => send (p i)) (fun i => send (answer (p i))) := by
  have dup : Easy (fun q : Job => (q,q)) := Easy.identity.pair Easy.identity
  have a := (BoundedTask.of_time dup).on p
  have x := (run p m h true).left (fun i => send (p i))
  have y := (run p m h false).right (fun i => send (response true (p i)))
  have easy : Easy pack := by unfold pack close; fun_prop
  let z i := (response true (p i),response false (p i))
  have f := (BoundedTask.of_time easy).on z
  refine (((a.compose x).compose y).compose f).bound 16 16 ?_ ?_
  all_goals
    intro i
    have ht := count (p i) true
    have hf := count (p i) false
    have he : size (z i) = size (response true (p i))+size (response false (p i))+1 := rfl
    have hp := base (p i) (m i)
  · change size (p i)+price (p i) (m i)+(size (response true (p i))+price (p i) (m i))+size (z i)+1 ≤ _
    omega
  · change max (max (max (size (p i)+size (p i)) (size (p i)+size (p i)))
      (size (p i)+size (response true (p i)))) (size (z i)+size (z i))+1 ≤ _
    omega

#print axioms both
#print axioms run
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Channel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

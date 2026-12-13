/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeChannel
import AdaptiveWalshStrokeEvaluate

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint Space
open WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 580000
variable {p : Parent} {k : ℕ}

structure Table (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (m : ℕ) where
  d : Word
  c : Bool → Check k → Check k → Grid.Coef
  denom : value d = divisor k
  fit : ∀ r i, Fits sign r i (c r i)
  denWidth : d.length ≤ m
  coeffWidth : ∀ r i j, (c r i j).1.2.length ≤ m ∧ (c r i j).2.2.length ≤ m

variable {m : ℕ} (u v : p.Bank) (a : Place p) (t : Table p.k (nodeSigns p a) m) (r : Bool) (i : Check p.k)

def job : Channel.Job := (tally (componentBits p.k),tally (9*p.k),t.d,rows u v a (t.c r i))

theorem job_short : Channel.Short (job u v a t r i) m := by
  refine ⟨t.denWidth,?_⟩
  intro e he
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
  exact t.coeffWidth r i j

theorem job_correct (width : p.s.w = componentBits p.k) :
    Channel.answer (job u v a t r i) = Dusk.mark (inverseInput p (results u v) r (checkSlot a i)) :=
  evaluate_cell width u v a r i _ (t.fit r i) _ t.denom

def jobSpace (k : ℕ) := 2048*(k+1)*(walshRepairChecks k+1)
def jobTime (k m : ℕ) := jobSpace k*(m+2)*(2*walshRepairChecks k+1)

theorem job_size (hm : m ≤ p.k+1) : size (job u v a t r i)+1 ≤ jobSpace p.k := by
  let f := fun j => (t.c r i j,Dusk.mark (u (checkSlot a j)),Dusk.mark (v (checkSlot a j)))
  have hf (j : Check p.k) : size (f j) ≤ 1024*(p.k+1) := by
    obtain ⟨h,h'⟩ := t.coeffWidth r i j
    simp only [f,size_prod,size_word,size_bit,componentBits,Dusk.mark,Dusk.trip_length]
    omega
  have hs : size (rows u v a (t.c r i)) ≤ walshRepairChecks p.k * (1024*(p.k+1)) + walshRepairChecks p.k + 1 := by
    change size (List.ofFn f) ≤ _
    rw [size_list,List.map_ofFn,List.sum_ofFn,List.length_ofFn]
    have he := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hf j)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    exact Nat.add_le_add_right (Nat.add_le_add_right he _) _
  have hd := t.denWidth
  simp only [job,size_prod,size_tally,tally_length,componentBits,size_word]
  unfold jobSpace
  nlinarith

theorem job_price (hm : m ≤ p.k+1) : Channel.price (job u v a t r i) m ≤ jobTime p.k m := by
  unfold Channel.price jobTime
  apply Nat.mul_le_mul (Nat.mul_le_mul_right _ (job_size u v a t r i hm))
  simp [job,rows]

#print axioms job_correct
#print axioms job_price
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

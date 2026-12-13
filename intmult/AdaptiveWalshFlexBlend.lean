/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexSlots

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot KernelPass FixedPoint PhysicalWalshNode Space
open Controlled.PositionProgram.FlexStream (safeTarget)
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice AstraWeighted
open scoped Classical
noncomputable section
set_option maxHeartbeats 420000
variable {P : Parent}

def axesFor (k : ℕ) (ha : 4 ≤ predecessor k) (q : Gate k) :=
  (safeTarget ha (index q.2.1) (index q.2.2),index q.2.2)

def fetch (x : P.Bank) (n : ℕ) : Record P.k := if h : n < extent P then x ⟨n,h⟩ else 0

def global (ha : 4 ≤ predecessor P.k) (q : Gate P.k) (x : P.Bank) : P.Bank := fun i =>
  fetch (P:=P) x (xorIndex (predecessor P.k) (axesFor P.k ha q) P.s i.val)

def enabled (P : Parent) (q : Gate P.k) (i : Fin (extent P)) : Bool :=
  let a := (placeRank P).symm ((physical P).symm i).2
  decide (a.1.2 = q.1 ∧ q.2.1 ≠ q.2.2)

def flags (P : Parent) (q : Gate P.k) := List.ofFn (enabled P q)

theorem blend (ha : 4 ≤ predecessor P.k) (q : Gate P.k) (x : P.Bank) (i : Fin (extent P)) :
    pass x q i = bif enabled P q i then global ha q x i else x i := by
  obtain ⟨⟨b,j⟩,rfl⟩ := (physical P).surjective i
  obtain ⟨⟨⟨g,l⟩,z,t⟩,rfl⟩ := (placeRank P).surjective j
  simp only [enabled,pass,liftRows,write,Equiv.symm_apply_apply,read]
  rw [physical_slot]
  by_cases e : l = q.1
  · by_cases ne : q.2.1 ≠ q.2.2
    · have different : index q.2.1 ≠ index q.2.2 := fun h => ne (Fin.ext (congrArg (@Fin.val (predecessor P.k+1)) h))
      simp only [e,ne,ne_eq,not_false_eq_true,and_self,decide_true,ite_true,Bool.cond_true,global,
        axesFor,safeTarget,different,ite_false,slot_xor,fetch,Fin.isLt,↓reduceDIte,Fin.eta]
    · have diag : xorColumn q.2 ∘ z = z := by
        funext k u v; simp only [Function.comp_apply,xorColumn,ne,false_and,ite_false]
      simp [e,not_not.mp ne,diag]
  · simp [e]

private def pairUp := lock id (([],[]) : Dusk.Pair) (([],[]) : Dusk.Pair)
private def feed := lock id false ((([],[]),([],[])) : Dusk.Pair × Dusk.Pair)
private def chooseRow (z : Bool × Dusk.Pair × Dusk.Pair) := bif z.1 then z.2.2 else z.2.1
private def selectRows (z : List Bool × List Dusk.Pair × List Dusk.Pair) :=
  (feed (z.1,pairUp z.2)).map chooseRow

private theorem compiled : Easy selectRows :=
  (Easy.fst.pair (Easy.snd.compose (easy_lock id Easy.identity ([],[]) ([],[])))).compose
    ((easy_lock id Easy.identity false (([],[]),([],[]))).compose
      (show Easy chooseRow from Easy.ifst Easy.fst Easy.snd).mapping)

private theorem chosen (ha : 4 ≤ predecessor P.k) (q : Gate P.k) (x : P.Bank) :
    selectRows (flags P q,P.words x,P.words (global ha q x)) = P.words (pass x q) := by
  simp only [flags,Parent.words,selectRows,pairUp,feed,lock,List.ofFn_eq_map,fair,List.map_map,Function.comp_def,id_eq]
  apply List.map_congr_left
  intro i _
  rw [blend ha]
  cases enabled P q i <;> simp [chooseRow]

theorem selectTask {I : Type} (p : I → Parent) (ha : ∀ i, 4 ≤ predecessor (p i).k)
    (q : (i : I) → Gate (p i).k) (x : (i : I) → (p i).Bank) :
    BoundedTask (fun i => (p i).volume) (fun i => (p i).volume)
      (fun i => .fork (send (flags (p i) (q i))) (.fork (bank (x i)) (bank (global (ha i) (q i) (x i)))))
      (fun i => bank (pass (x i) (q i))) := by
  let input i := (flags (p i) (q i),(p i).words (x i),(p i).words (global (ha i) (q i) (x i)))
  have h i : size (input i) ≤ 4*(p i).volume+2 := by
    have h₁ : size (flags (p i) (q i)) ≤ 2 * (p i).volume := by
      simp only [flags,Bits.size_word,List.length_ofFn,extent,Parent.volume]
      ring_nf; omega
    have := (p i).words_le (x i)
    have := (p i).words_le (global (ha i) (q i) (x i))
    simp only [input,size_prod]; omega
  have run : BoundedTask (fun i => size (input i)) (fun i => size (input i)+size (input i))
      (fun i => send (input i)) (fun i => bank (pass (x i) (q i))) :=
    (BoundedTask.of_time (compiled.on input)).conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun i => congrArg send (chosen (ha i) (q i) (x i)))
  exact run.bound 4 8 (fun i => by have := h i; omega) (fun i => by have := h i; omega)

#print axioms selectTask
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

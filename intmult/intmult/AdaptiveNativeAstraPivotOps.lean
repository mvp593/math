/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotMeter
import AdaptiveNativeAstraPivotStage

/-! # Compile the actual aligned stage tables to sequential coefficient rows

The arguments are the routed registers of each `StageRoute` instruction,
not arbitrary ideal sums. For mixing we sweep the singleton and all
incident rectangle terms in common order. For scattering a final packet
subtracts the saved rectangle in its original local order, including the
case when no selected column is incident. -/
namespace AdaptiveTape.AstraPivot.Rows
open OAI.Computability.NearSquareRoot.Interchange StageLedger StageRoute StageScript
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512
variable {p n : ℕ} [Fact p.Prime]

/-- Monad-free list of the precise row inputs, including zero and
negative slots. The same `Row.task` is used irrespective of index type. -/
def linear {T : Type} [Fintype T] (a : T → ZMod p) (x z : T → Data p n) (y : Data p n) : Row :=
  let e := (Fintype.equivFin T).symm
  ⟨p,Fact.out,n,Fintype.card T,a ∘ e,x ∘ e,z ∘ e,y⟩

theorem linear_result {T : Type} [Fintype T] (a : T → ZMod p)
    (x z : T → Data p n) (y : Data p n) :
    (linear a x z y).result = y + ∑ i, (a i • x i - z i) := by
  exact congrArg (y + ·) (Equiv.sum_comp (Fintype.equivFin T).symm (fun i => a i • x i - z i))

def dense {T : Type} [Fintype T] (a : T → ZMod p) (x : T → Data p n) : Row :=
  linear a x 0 0

theorem dense_result {T : Type} [Fintype T] (a : T → ZMod p) (x : T → Data p n) :
    (dense a x).result = ∑ i, a i • x i := by simp [dense,linear_result]; rfl

def subtract {T : Type} [Fintype T] (x : T → Data p n) (z : Data p n) : Row :=
  linear (fun _ => (1 : ZMod p)) (fun t : Option T => t.elim 0 x)
    (fun t => t.elim z (fun _ => 0)) 0

theorem subtract_result {T : Type} [Fintype T] (x : T → Data p n) (z : Data p n) :
    (subtract x z).result = ∑ i, x i - z := by
  simp [subtract,linear_result,Fintype.sum_option,sub_eq_add_neg,add_comm]; rfl

section
variable {L B J H : Type} [DecidableEq L] [Fintype B] [Fintype H]
    (r : B → Rectangle L) (I K : H → L)

/-- Compile input to `partialTable` after both alignment moves. -/
def partialRow (D : (L ⊕ J × Endpoint r false) → Data p n) (j : J) (b : B) : Row :=
  dense (fun _ => (1 : ZMod p)) (fun v : (r b).sources => D (.inr (j,⟨v.1,b,v.2⟩)))

theorem partial_result (D : (L ⊕ J × Endpoint r false) → Data p n) (j : J) (b : B) :
    (partialRow r D j b).result = partialTable r D (.inr (j,b)) := by
  simp [partialRow,dense_result,partialTable]; rfl

/-- One coefficient for each of the *routed* rank terms. -/
def mixRow (M : Matrix H H (ZMod p))
    (D : ((L ⊕ J × B) ⊕ J × RankTerm r true I) → Data p n) (j : J) (i : H) : Row :=
  dense (fun t : RankTerm r true I => M i t.1) (fun t => D (.inr (j,t)))

theorem mix_result (M : Matrix H H (ZMod p))
    (D : ((L ⊕ J × B) ⊕ J × RankTerm r true I) → Data p n) (j : J) (i : H) :
    (mixRow r I M D j i).result = mixTable r I M D (.inr (j,i)) := by
  simp only [mixRow,dense_result,mixTable,applyRows,Fintype.sum_sigma,Fintype.sum_option,
    smul_add,Finset.smul_sum]; rfl

/-- Rank columns not incident to b contribute no register read. -/
def rectRow (D : ((L ⊕ J × B) ⊕ J × RankTerm r false K) → Data p n) (j : J) (b : B) : Row :=
  subtract (fun i => if hi : K i ∈ (r b).sources then D (.inr (j,⟨i,some ⟨b,hi⟩⟩)) else 0)
    (D (.inl (.inr (j,b))))

theorem rect_result (D : ((L ⊕ J × B) ⊕ J × RankTerm r false K) → Data p n) (j : J) (b : B) :
    (rectRow r K D j b).result = scatterTable r K D (.inr (j,b)) := by
  simp only [rectRow,subtract_result]; rfl

def singleRow (D : ((L ⊕ J × B) ⊕ J × RankTerm r false K) → Data p n) (j : J) (w : L) : Row :=
  dense (fun i => if w = K i then (1 : ZMod p) else 0) (fun i => D (.inr (j,⟨i,none⟩)))

theorem single_result (D : ((L ⊕ J × B) ⊕ J × RankTerm r false K) → Data p n) (j : J) (w : L) :
    (singleRow r K D j w).result = scatterTable r K D (.inl (.inr (j,w))) := by
  simp [singleRow,dense_result,scatterTable,ite_smul]; rfl

/-- A last sum per label, after the inverse reserve preparation. -/
def finalRow (D : L ⊕ Endpoint r true → Data p n) (w : L) : Row :=
  linear (fun _ => (1 : ZMod p)) (fun b : Incident r true w => D (.inr ⟨w,b⟩)) 0 (D (.inl w))

theorem final_result (D : L ⊕ Endpoint r true → Data p n) (w : L) :
    (finalRow r D w).result = finishTable r D w := by simp [finalRow,linear_result,finishTable]; rfl
end
end
#print axioms partial_result
#print axioms mix_result
#print axioms rect_result
#print axioms single_result
#print axioms final_result
end AdaptiveTape.AstraPivot.Rows
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

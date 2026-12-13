/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeFold
import AdaptiveWalshStrokeCell

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice AstraPredict.Mac
open private querySign from AdaptiveWalshHermite
open private pull_length from AdaptiveWalshPackedRational
open private value_fill_false from LongShortMul
noncomputable section
set_option maxHeartbeats 650000
variable {k : ℕ} {p : Parent}

abbrev Sample := Dusk.Pair × Dusk.Pair
abbrev Entry := Grid.Coef × Sample

def terms (b : Bool) (e : Entry) : List TermPair :=
  [(e.1.1,Grid.pull (walshLiveSampleWord b e.2.1)),(e.1.2,Grid.pull (walshLiveSampleWord b e.2.2))]

def start (w : Tally) : Grid.S := (false,fill false (w ++ [()]))

def rows (u v : p.Bank) (a : Place p) (c : Check p.k → Grid.Coef) :=
  List.ofFn fun j => (c j,Dusk.mark (u (checkSlot a j)),Dusk.mark (v (checkSlot a j)))

def Fits (sign : Fin (walshQueryCount k) → ZMod 2) (right : Bool) (i : Check k)
    (c : Check k → Grid.Coef) : Prop := ∀ j, Grid.whole (c j).1 = numerator sign right i j ∧
      Grid.whole (c j).2 = -(numerator sign right i j * querySign sign)

def accumulate (b : Bool) (w : Tally) (r : List Entry) := total (r.flatMap (terms b)) (start w)

theorem accumulate_whole (width : p.s.w = componentBits p.k) (u v : p.Bank) (a : Place p)
    (right b : Bool) (i : Check p.k) (c : Check p.k → Grid.Coef) (hc : Fits (nodeSigns p a) right i c) :
    Grid.whole (accumulate b (tally (componentBits p.k)) (rows u v a c)) =
    dot (nodeSigns p a) right i (raw b u a) (raw b v a) := by
  rw [accumulate,total_whole]
  · have hz (w) : Grid.whole (start w) = 0 := by simp [start,Grid.whole,value_fill_false]
    rw [hz,zero_add,rows,List.map_flatMap,List.flatMap_def,List.sum_flatten]
    simp only [List.map_map,List.map_ofFn,List.sum_ofFn,dot]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Function.comp_apply,terms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      (hc j).1,(hc j).2,raw]
    ring
  · intro d hd
    obtain ⟨e,he,hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl <;> cases b <;> simp [start,walshLiveSampleWord,pull_length,Dusk.mark,fill]

def pad (s : Grid.S) : Grid.S := (s.1,s.2 ++ [false])
def finish (w n : Tally) (d : Word) (x : Grid.S) := pad (shiftDivide (w,n,d,x))

theorem finish_width (w n : Tally) (d : Word) (x : Grid.S) :
    (finish w n d x).2.length = w.length+1 := by
  simp [finish,pad,shiftDivide,streamingCoefficientQuotient_length]

theorem pad_whole (s : Grid.S) : Grid.whole (pad s) = Grid.whole s := by
  simp [Grid.whole,pad,value_append]

def evaluate (w n : Tally) (d : Word) (r : List Entry) :=
  Grid.spell (finish w n d (accumulate true w r),finish w n d (accumulate false w r))

theorem evaluate_cell (width : p.s.w = componentBits p.k) (u v : p.Bank) (a : Place p)
    (right : Bool) (i : Check p.k) (c : Check p.k → Grid.Coef) (hc : Fits (nodeSigns p a) right i c)
    (d : Word) (hd : Bits.value d = divisor p.k) :
    evaluate (tally (componentBits p.k)) (tally (9*p.k)) d (rows u v a c) =
    Dusk.mark (inverseInput p (results u v) right (checkSlot a i)) := by
  let x b := accumulate b (tally (componentBits p.k)) (rows u v a c)
  have hw b : (finish (tally (componentBits p.k)) (tally (9*p.k)) d (x b)).2.length = componentBits p.k+1 := by
    rw [finish_width,tally_length]
  rw [evaluate,Grid.spellG _ ⟨hw true,hw false⟩,← cell width u v a right i d x hd
    (fun b => accumulate_whole width u v a right b i c hc)]
  unfold Grid.content finish
  simp only [pad_whole]
  rfl

#print axioms evaluate_cell
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

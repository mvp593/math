/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationStreamingDivision
import AdaptiveInterpolationFold

/-! An indexed sweep for division with a growing quotient and short
arithmetic registers. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

open private interpolationForestRangeSend from AdaptiveInterpolationFold
open private value_fill_false from LongShortMul

private theorem streamingDivisionStep_shape (b : Bool) (s : StreamingDivisionState) :
    let next := streamingDivisionStep b s
    next.1.1 = s.1.1 ∧ next.1.2.length = s.1.1.length ∧
      next.2.length = s.2.length + 1 := by
  simp only [streamingDivisionStep, shortDivisionWordStep]
  split <;> simp

private theorem streamingDivisionRun_shape (bits : Word) (s : StreamingDivisionState)
    (h : s.1.2.length = s.1.1.length) :
    let out := runStages streamingDivisionStep bits s
    out.1.1 = s.1.1 ∧ out.1.2.length = s.1.1.length ∧
      out.2.length = s.2.length + bits.length := by
  induction bits generalizing s with
  | nil => exact ⟨rfl, h, by simp [runStages]⟩
  | cons b bs ih =>
    have step := streamingDivisionStep_shape b s
    have tail := ih (streamingDivisionStep b s) (step.2.1.trans (congrArg List.length step.1).symm)
    simp only [runStages,List.length_cons]
    refine ⟨tail.1.trans step.1,tail.2.1.trans (congrArg List.length step.1),?_⟩
    rw [tail.2.2,step.2.2]
    omega

private theorem streamingDivisionRun_append (a b : Word) (s : StreamingDivisionState) :
    runStages streamingDivisionStep (a ++ b) s =
      runStages streamingDivisionStep b (runStages streamingDivisionStep a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (streamingDivisionStep x s)

abbrev StreamingDivisionInput :=
  {p : Word × StreamingDivisionState // p.2.1.2.length = p.2.1.1.length}

private def streamingDivisionPrefix (p : StreamingDivisionInput) (j : ℕ) : StreamingDivisionState :=
  runStages streamingDivisionStep (p.val.1.take j) p.val.2

private def divisionScanRoom (p : StreamingDivisionInput) : ℕ :=
  16 * (p.val.2.1.1.length + p.val.2.2.length + p.val.1.length + 1)

theorem streamingDivisionScan_bounded :
    BoundedTask
      (fun p : StreamingDivisionInput => 12 * (p.val.2.1.1.length + 1) * p.val.1.length + 1)
      divisionScanRoom (fun p => send p.val)
      (fun p => send (runStages streamingDivisionStep p.val.1 p.val.2)) := by
  let I := StreamingDivisionInput
  let n (p : I) := p.val.1.length
  let bit (p : I) (j : ℕ) := p.val.1[j]?.getD false
  let before (p : I) (j : ℕ) := (bit p j, streamingDivisionPrefix p j)
  let cost (p : I) (j : ℕ) :=
    1 + (size ((before p j).1,(before p j).2.1) +
      size (streamingDivisionStep (before p j).1 (before p j).2).1)
  have stateSize (p : I) (j : ℕ) :
      size (streamingDivisionPrefix p j) ≤
        4 * p.val.2.1.1.length + 2 * (p.val.2.2.length + n p) + 5 := by
    obtain ⟨hd,hr,hq⟩ := streamingDivisionRun_shape (p.val.1.take j) p.val.2 p.property
    change (streamingDivisionPrefix p j).1.1 = _ at hd
    change (streamingDivisionPrefix p j).1.2.length = _ at hr
    change (streamingDivisionPrefix p j).2.length = _ at hq
    have htake : (p.val.1.take j).length ≤ n p := by
      rw [List.length_take]
      exact Nat.min_le_right _ _
    simp only [size_prod,size_word,hd,hr,hq]
    omega
  have costSize (p : I) (j : ℕ) : cost p j = 8 * p.val.2.1.1.length + 9 := by
    obtain ⟨hd,hr,_⟩ := streamingDivisionRun_shape (p.val.1.take j) p.val.2 p.property
    change (streamingDivisionPrefix p j).1.1 = _ at hd
    change (streamingDivisionPrefix p j).1.2.length = _ at hr
    obtain ⟨hnextD,hnextR,_⟩ := streamingDivisionStep_shape (bit p j) (streamingDivisionPrefix p j)
    unfold cost before
    simp only [size_prod,size_word,size_bit,hnextD,hnextR,hd,hr]
    omega
  have step : BoundedTask (fun q : (p : I) × Fin (n p) => cost q.1 q.2.val)
      (fun q => size (before q.1 q.2.val) + cost q.1 q.2.val)
      (fun q => .fork (send (bit q.1 q.2.val)) (send (streamingDivisionPrefix q.1 q.2.val)))
      (fun q => send (streamingDivisionPrefix q.1 (q.2.val + 1))) := by
    apply ((streamingDivisionStep_bounded.on
      (fun q : (p : I) × Fin (n p) => before q.1 q.2.val))).conform
      (fun _ => rfl) (fun _ => rfl) (fun q => by simp [before,send_prod])
    intro ⟨p,j⟩
    unfold before bit streamingDivisionPrefix
    rw [List.take_succ_eq_append_getElem j.isLt, streamingDivisionRun_append,
      List.getElem?_eq_getElem j.isLt]
    rfl
  have forest (p : I) : Task.forest (fun j => send (bit p j)) (List.range (n p)) = send p.val.1 :=
    interpolationForestRangeSend p.val.1
  have sweep := BoundedTask.indexedPasses n (fun p j => send (bit p j))
    (fun p j => send (streamingDivisionPrefix p j)) cost
    (fun p j => size (before p j) + cost p j) divisionScanRoom step
    (fun p => by
      rw [forest]
      change size p.val.1 ≤ _
      simp only [size_word,divisionScanRoom]
      omega)
    (fun p j _ => by
      change size (streamingDivisionPrefix p j) ≤ _
      have bound := stateSize p j
      dsimp [n,divisionScanRoom] at *
      omega)
    (fun p j _ => by
      have bound := stateSize p j
      rw [costSize]
      simp only [before,size_prod,size_bit,divisionScanRoom]
      change 1 + size (streamingDivisionPrefix p j) + 1 + _ ≤ _
      dsimp only [n] at bound
      omega)
  refine (sweep.conform (fun _ => rfl) (fun _ => rfl) ?_ ?_).mono ?_ (fun _ => le_rfl)
  · intro p
    rw [forest]
    simp [streamingDivisionPrefix,runStages,send_prod]
  · intro p
    simp [streamingDivisionPrefix,n]
  · intro p
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ _j ∈ Finset.range (n p), 12 * (p.val.2.1.1.length + 1) := by
        apply Finset.sum_le_sum
        intro j _
        rw [costSize]
        change _ + size (bit p j) + 1 ≤ _
        rw [size_bit]
        omega
      _ = _ := by simp [n,Nat.mul_comm]

#print axioms streamingDivisionScan_bounded

abbrev CoefficientDivisionInput := Tally × (Word × Word)

private def prepareCoefficientDivision (p : CoefficientDivisionInput) : StreamingDivisionInput :=
  ⟨(p.2.2.reverse, ((p.2.1,fill false (ruler p.2.1)),[])),by simp [fill_eq]⟩

private def coefficientDivisionFinish (p : StreamingDivisionState × Tally) : Word :=
  resize (p.2,p.1.2)

private def coefficientDivisionState (p : CoefficientDivisionInput) : StreamingDivisionState :=
  runStages streamingDivisionStep (prepareCoefficientDivision p).val.1
    (prepareCoefficientDivision p).val.2

def streamingCoefficientQuotient (p : CoefficientDivisionInput) : Word :=
  coefficientDivisionFinish (coefficientDivisionState p,p.1)

theorem streamingCoefficientQuotient_bounded :
    BoundedTask
      (fun p : CoefficientDivisionInput => 32 * ((size p + 1) * (p.2.1.length + 1)))
      (fun p => 32 * (size p + 1))
      send (fun p => send (streamingCoefficientQuotient p)) := by
  have blank : Easy (fun p : CoefficientDivisionInput => fill false (ruler p.2.1)) := by
    fun_prop
  have setup : Easy (fun p : CoefficientDivisionInput => ((prepareCoefficientDivision p).val,p.1)) := by
    change Easy (fun p : CoefficientDivisionInput =>
      ((p.2.2.reverse,((p.2.1,fill false (ruler p.2.1)),([] : Word))),p.1))
    fun_prop
  have finish : Easy coefficientDivisionFinish := by
    unfold coefficientDivisionFinish
    fun_prop
  have scan := (streamingDivisionScan_bounded.on prepareCoefficientDivision).left
    (fun p => send p.1)
  have run := ((BoundedTask.of_time setup).compose scan).compose
    ((BoundedTask.of_time finish).on fun p : CoefficientDivisionInput => (coefficientDivisionState p,p.1))
  refine run.mono ?_ ?_
  · intro p
    have hshape := streamingDivisionRun_shape (prepareCoefficientDivision p).val.1
      (prepareCoefficientDivision p).val.2 (prepareCoefficientDivision p).property
    have hresult : size (coefficientDivisionState p,p.1) ≤ 2 * (size p + 1) := by
      obtain ⟨hd,hr,hq⟩ := hshape
      change (coefficientDivisionState p).1.1 = p.2.1 at hd
      change (coefficientDivisionState p).1.2.length = p.2.1.length at hr
      change (coefficientDivisionState p).2.length = 0 + p.2.2.reverse.length at hq
      simp only [size_prod,size_word,hd,hr,hq,List.length_reverse,zero_add]
      omega
    have hn : p.2.2.length ≤ size p + 1 := by simp only [size_prod,size_word]; omega
    have hmul := Nat.mul_le_mul_left (12 * (p.2.1.length + 1)) hn
    have hb : size p + 1 ≤ (size p + 1) * (p.2.1.length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    change size p + (12 * (p.2.1.length + 1) * p.2.2.reverse.length + 1) +
      size (coefficientDivisionState p,p.1) ≤ _
    rw [List.length_reverse]
    rw [show 12 * (p.2.1.length + 1) * (size p + 1) =
      12 * ((size p + 1) * (p.2.1.length + 1)) by ring] at hmul
    omega
  · intro p
    have hshape := streamingDivisionRun_shape (prepareCoefficientDivision p).val.1
      (prepareCoefficientDivision p).val.2 (prepareCoefficientDivision p).property
    obtain ⟨hd,hr,hq⟩ := hshape
    change (coefficientDivisionState p).1.1 = p.2.1 at hd
    change (coefficientDivisionState p).1.2.length = p.2.1.length at hr
    change (coefficientDivisionState p).2.length = 0 + p.2.2.reverse.length at hq
    change max (max (size p + size p) (divisionScanRoom (prepareCoefficientDivision p) + size p.1))
      (size (coefficientDivisionState p,p.1) + size (coefficientDivisionState p,p.1)) ≤ _
    apply max_le (max_le (by omega) ?_) ?_
    · change 16 * (p.2.1.length + 0 + p.2.2.reverse.length + 1) + size p.1 ≤ _
      simp only [size_prod,size_word,List.length_reverse]
      omega
    · simp only [size_prod,size_word,hd,hr,hq,List.length_reverse,zero_add]
      omega

private theorem streamingDivisionRun_value (bits : Word) (s : StreamingDivisionState)
    (hw : s.1.2.length = s.1.1.length) (hr : value s.1.2 < value s.1.1) :
    let out := runStages streamingDivisionStep bits s
    2 ^ bits.length * (value s.1.1 * value s.2 + value s.1.2) + backvalue bits =
      value s.1.1 * value out.2 + value out.1.2 ∧ value out.1.2 < value s.1.1 := by
  induction bits generalizing s with
  | nil => simp [runStages,backvalue,hr]
  | cons b bits ih =>
    let next := streamingDivisionStep b s
    have step := shortDivisionWordStep_correct s.1.1 s.1.2 b hw hr
    have div : next.1.1 = s.1.1 := (streamingDivisionStep_shape b s).1
    have width : next.1.2.length = next.1.1.length :=
      (streamingDivisionStep_shape b s).2.1.trans (congrArg List.length div).symm
    have rem : value next.1.2 < value next.1.1 := div ▸ step.2.1
    obtain ⟨eq, bound⟩ := ih next width rem
    rw [div] at eq bound
    have emit : value s.1.1 * value next.2 + value next.1.2 =
        2 * (value s.1.1 * value s.2 + value s.1.2) + digit b := by
      simp only [next,streamingDivisionStep,value_cons]
      nlinarith [step.1]
    have back : backvalue (b :: bits) = backvalue bits + 2 ^ bits.length * digit b := by
      simp [backvalue,value_append,Nat.add_comm]
    refine ⟨?_,bound⟩
    calc
      _ = 2 ^ bits.length * (value s.1.1 * value next.2 + value next.1.2) +
          backvalue bits := by rw [List.length_cons,pow_succ,back,emit]; ring
      _ = _ := eq

theorem streamingCoefficientQuotient_exact (p : CoefficientDivisionInput) (q : ℕ)
    (hd : 0 < value p.2.1) (hnum : value p.2.2 = value p.2.1 * q)
    (hf : q < 2 ^ p.1.length) :
    streamingCoefficientQuotient p = short p.1.length q := by
  let input := prepareCoefficientDivision p
  have hrem : value input.val.2.1.2 < value input.val.2.1.1 := by
    change value (fill false (ruler p.2.1)) < value p.2.1
    rwa [value_fill_false]
  obtain ⟨eq,rem⟩ := streamingDivisionRun_value input.val.1 input.val.2 input.property hrem
  let out := coefficientDivisionState p
  change value out.1.2 < value p.2.1 at rem
  have euclid : value p.2.1 * q = value p.2.1 * value out.2 + value out.1.2 := by
    simpa [input,prepareCoefficientDivision,value_fill_false,backvalue,hnum,out,
      coefficientDivisionState] using eq
  have qword : value out.2 = q := by
    by_contra! h
    rcases lt_or_gt_of_ne h with hl | hg
    · have le := Nat.mul_le_mul_left (value p.2.1) (Nat.succ_le_of_lt hl)
      rw [Nat.mul_succ] at le
      omega
    · have le := Nat.mul_le_mul_left (value p.2.1) (Nat.succ_le_of_lt hg)
      rw [Nat.mul_succ] at le
      omega
  change resize (p.1,out.2) = short p.1.length q
  have form : resize (p.1,out.2) = sized p.1.length out.2 := by
    simp [resize,sized,cutLists,fill]
  rw [form]
  apply word_inject _ _ (by simp)
  rw [sized_low,value_short,qword]

#print axioms streamingCoefficientQuotient_bounded
#print axioms streamingCoefficientQuotient_exact

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

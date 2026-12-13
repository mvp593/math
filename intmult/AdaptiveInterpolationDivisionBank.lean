/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationDivisionScan

/-! Divide the coefficient bank once in order and append the high zero digit. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

open private interpolationFoldAcc interpolationForestRangeSend from AdaptiveInterpolationFold
open private size_mem_le_bank from AdaptiveInterpolationBank
open private list_size_le_of_item_bound from CarrySplit
open private coefficientDivisionFinish from AdaptiveInterpolationDivisionScan

abbrev CoefficientDivisionBankInput := List (Bool × Word) × (Word × Tally)

private def divisionBankWord (header : Word × Tally) (x : Bool × Word) : Word :=
  streamingCoefficientQuotient (header.2,(header.1,x.2))

private theorem divisionBankWord_length (header : Word × Tally) (x : Bool × Word) :
    (divisionBankWord header x).length = header.2.length := by
  unfold divisionBankWord streamingCoefficientQuotient coefficientDivisionFinish
  suffices ∀ w : Word, (resize (header.2,w)).length = header.2.length from this _
  intro w
  have eq : resize (header.2,w) = sized header.2.length w := by
    simp [resize,sized,cutLists,fill]
  rw [eq,sized_length]

def streamingCoefficientBank (p : CoefficientDivisionBankInput) : List Word :=
  p.1.map (divisionBankWord p.2) ++ [fill false p.2.2]

private def divisionBankPush (h : Word × Tally) (x : Bool × Word) (out : List Word) : List Word :=
  divisionBankWord h x :: out

private theorem divisionBankFold (h : Word × Tally) (xs : List (Bool × Word))
    (acc : List Word) :
    interpolationFoldAcc xs h acc divisionBankPush = (xs.map (divisionBankWord h)).reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simpa only [interpolationFoldAcc,List.foldl_cons,List.map_cons,List.reverse_cons,
      List.append_assoc,List.singleton_append,divisionBankPush] using ih (divisionBankPush h x acc)

private abbrev DivisionBankStep := (Bool × Word) × ((Word × Tally) × List Word)

private theorem divisionBankPush_bounded :
    BoundedTask
      (fun p : DivisionBankStep => 64 * (size p + 1) * (p.2.1.1.length + 1))
      (fun p => 64 * (size p + 1))
      (fun p => .fork (send p.1) (send p.2))
      (fun p => send (p.2.1,divisionBankPush p.2.1 p.1 p.2.2)) := by
  let query (p : DivisionBankStep) : CoefficientDivisionInput := (p.2.1.2,(p.2.1.1,p.1.2))
  have prep : Easy (fun p : DivisionBankStep => (query p,p.2)) := by
    unfold query
    fun_prop
  have finish : Easy (fun p : Word × ((Word × Tally) × List Word) => (p.2.1,p.1 :: p.2.2)) := by
    fun_prop
  let ready (p : DivisionBankStep) := (streamingCoefficientQuotient (query p),p.2)
  have invoke := (streamingCoefficientQuotient_bounded.on query).left (fun p => send p.2)
  have run := ((BoundedTask.of_time prep).compose invoke).compose ((BoundedTask.of_time finish).on ready)
  have hquery (p : DivisionBankStep) : size (query p) ≤ size p := by
    simp only [query,size_prod]
    omega
  have hready (p : DivisionBankStep) : size (ready p) ≤ 2 * (size p + 1) := by
    have len := divisionBankWord_length p.2.1 p.1
    change (streamingCoefficientQuotient (query p)).length = p.2.1.2.length at len
    unfold ready
    rw [size_prod,size_word,len,← size_tally]
    simp only [size_prod]
    omega
  refine run.mono ?_ ?_
  · intro p
    have hq := hquery p
    have hr := hready p
    let d := p.2.1.1.length + 1
    have hd : size p + 1 ≤ (size p + 1) * d :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hm := Nat.mul_le_mul_right d (Nat.succ_le_succ hq)
    change (size (query p) + 1) * d ≤ (size p + 1) * d at hm
    change size p + 32 * ((size (query p) + 1) * d) + size (ready p) ≤ 64 * (size p + 1) * d
    rw [Nat.mul_assoc 64]
    omega
  · intro p
    have hq := hquery p
    have hr := hready p
    have hp : size p.2 ≤ size p := by
      have h := size_prod p
      omega
    change max (max (size p + size p) (32 * (size (query p) + 1) + size p.2))
      (size (ready p) + size (ready p)) ≤ _
    exact max_le (max_le (by omega) (by omega)) (by omega)

def divisionBankRoom (p : CoefficientDivisionBankInput) : ℕ :=
  size p + (p.1.length + 1) * (2 * p.2.2.length + 2) + 8

theorem streamingCoefficientBank_bounded :
    BoundedTask
      (fun p : CoefficientDivisionBankInput =>
        256 * ((p.1.length + 1) * (p.2.1.length + 1) * divisionBankRoom p))
      (fun p => 256 * divisionBankRoom p)
      send (fun p => send (streamingCoefficientBank p)) := by
  let I := CoefficientDivisionBankInput
  let atPrefix (p : I) (j : ℕ) :=
    (p.2,interpolationFoldAcc (p.1.take j) p.2 [] divisionBankPush)
  let atStep (p : I) (j : ℕ) := (p.1[j]?.getD default,atPrefix p j)
  let price (p : DivisionBankStep) := 64 * (size p + 1) * (p.2.1.1.length + 1)
  let space (p : DivisionBankStep) := 64 * (size p + 1)
  have head (p : I) : size p ≤ divisionBankRoom p := by unfold divisionBankRoom; omega
  have positive (p : I) : 2 ≤ divisionBankRoom p := by unfold divisionBankRoom; omega
  have prefixSize (p : I) (j : ℕ) : size (atPrefix p j) ≤ divisionBankRoom p := by
    have hout := list_size_le_of_item_bound ((p.1.take j).map (divisionBankWord p.2))
      (2 * p.2.2.length + 1) (fun w hw => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
        rw [size_word,divisionBankWord_length])
    have hmono := Nat.mul_le_mul_right (2 * p.2.2.length + 2)
      (show (p.1.take j).length ≤ p.1.length + 1 from
        (by rw [List.length_take]; exact (Nat.min_le_right _ _).trans (Nat.le_succ _)))
    unfold atPrefix
    rw [divisionBankFold,List.append_nil,size_prod,size_reverse_list_bank]
    rw [List.length_map] at hout
    change size (List.map (divisionBankWord p.2) (p.1.take j)) ≤
      (p.1.take j).length * (2 * p.2.2.length + 2) + 1 at hout
    change size p.2 + size (List.map (divisionBankWord p.2) (p.1.take j)) + 1 ≤ _
    have hp := size_prod p
    unfold divisionBankRoom
    omega
  have wordSize (p : I) (j : ℕ) (hj : j < p.1.length) :
      size (p.1[j]?.getD default) ≤ divisionBankRoom p := by
    rw [List.getElem?_eq_getElem hj]
    change size p.1[j] ≤ divisionBankRoom p
    have h := size_mem_le_bank p.1 p.1[j] (List.getElem_mem hj)
    have hp := head p
    rw [size_prod] at hp
    omega
  have stepSize (p : I) (j : ℕ) (hj : j < p.1.length) :
      size (atStep p j) + 1 ≤ 3 * divisionBankRoom p := by
    have a := prefixSize p j
    have b := wordSize p j hj
    have c := positive p
    change size (p.1[j]?.getD default,atPrefix p j) + 1 ≤ _
    rw [size_prod]
    change size (p.1[j]?.getD default) + size (atPrefix p j) + 1 + 1 ≤ _
    omega
  have fold := sharedInterpolationFold_bounded price space [] divisionBankPush
    divisionBankPush_bounded (fun p => 192 * divisionBankRoom p)
    (fun p => by
      rw [interpolationForestRangeSend]
      change size p.1 ≤ _
      have h := head p
      rw [size_prod] at h
      omega)
    (fun p j _ => by
      change size (atPrefix p j) ≤ _
      have h := prefixSize p j
      omega)
    (fun p j hj => by
      change 64 * (size (atStep p j) + 1) ≤ _
      have h := stepSize p j hj
      omega)
  have init : Easy (fun p : I => (p.1,(p.2,([] : List Word)))) := by fun_prop
  have zero : Easy (fun p : (Word × Tally) × List Word => fill false p.1.2) := by fun_prop
  have finish : Easy (fun p : (Word × Tally) × List Word => p.2.reverse ++ [fill false p.1.2]) := by
    fun_prop
  let ready (p : I) := (p.2,interpolationFoldAcc p.1 p.2 [] divisionBankPush)
  have before := ((BoundedTask.of_time init).compose fold).compose ((BoundedTask.of_time finish).on ready)
  have output (p : I) : send ((ready p).2.reverse ++ [fill false (ready p).1.2]) =
      send (streamingCoefficientBank p) := by simp [ready,divisionBankFold,streamingCoefficientBank]
  have run := before.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) output
  refine run.mono ?_ ?_
  · intro p
    let cap := 256 * ((p.2.1.length + 1) * divisionBankRoom p)
    have hs : (∑ j ∈ Finset.range p.1.length,
        (price (atStep p j) + (send (p.1[j]?.getD (default : Bool × Word))).count + 1)) ≤
        p.1.length * cap := by
      calc
        _ ≤ ∑ _j ∈ Finset.range p.1.length, cap := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_range] at hj
          have hspace := stepSize p j hj
          have node := wordSize p j hj
          have hp := positive p
          have pos := Nat.le_mul_of_pos_left (divisionBankRoom p) (Nat.succ_pos p.2.1.length)
          change divisionBankRoom p ≤ (p.2.1.length + 1) * divisionBankRoom p at pos
          have pay := Nat.mul_le_mul_right (p.2.1.length + 1) hspace
          change price (atStep p j) + size (p.1[j]?.getD (default : Bool × Word)) + 1 ≤ _
          change 64 * (size (atStep p j) + 1) * (p.2.1.length + 1) + _ + 1 ≤ _
          rw [Nat.mul_assoc 64]
          rw [show 3 * divisionBankRoom p * (p.2.1.length + 1) =
            3 * ((p.2.1.length + 1) * divisionBankRoom p) by ring] at pay
          dsimp only [cap]
          omega
        _ = _ := by simp
    have hr : size (ready p) ≤ divisionBankRoom p := by
      simpa only [ready,atPrefix,List.take_length] using prefixSize p p.1.length
    have hh := head p
    have hp := positive p
    have pos := Nat.le_mul_of_pos_left (divisionBankRoom p) (Nat.succ_pos p.2.1.length)
    change divisionBankRoom p ≤ (p.2.1.length + 1) * divisionBankRoom p at pos
    change size p + ((∑ j ∈ Finset.range p.1.length,
      (price (atStep p j) + (send (p.1[j]?.getD (default : Bool × Word))).count + 1)) + 1 +
      size (ready p)) + size (ready p) ≤ _
    rw [show 256 * ((p.1.length + 1) * (p.2.1.length + 1) * divisionBankRoom p) =
      p.1.length * cap + cap by dsimp [cap]; ring]
    dsimp only [cap] at *
    omega
  · intro p
    have hr : size (ready p) ≤ divisionBankRoom p := by
      simpa only [ready,atPrefix,List.take_length] using prefixSize p p.1.length
    have hh := head p
    change max (max (size p + size p) (max (192 * divisionBankRoom p)
      (size (ready p) + size (ready p)))) (size (ready p) + size (ready p)) ≤ _
    exact max_le (max_le (by omega) (max_le (by omega) (by omega))) (by omega)

#print axioms streamingCoefficientBank_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

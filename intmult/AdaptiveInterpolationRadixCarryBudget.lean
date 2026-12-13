/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationRadixCarry

/-! Time and visited-cell budgets for the executable final radix carry. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

open private radixCarryFold_matches_scan from AdaptiveInterpolationRadixCarry
open private interpolationFoldAcc interpolationForestRangeSend
  from AdaptiveInterpolationFold
open private size_mem_le_bank from AdaptiveInterpolationBank

/-- One arena bound for the input table, the live carry and the emitted
digit prefix. The wide coefficients and radix-width outputs are charged
at their respective encoded sizes. -/
def radixCarryRoom (p : List Word × Tally) : ℕ :=
  size p + (p.1.length + 1) * (2 * p.2.length + 2) + 4

private theorem radixCarryHigh_length (width : Tally) (coefficients : List Word)
    (carry : Word) :
    (binaryCarryScan width coefficients carry).2.length ≤ carry.length + size coefficients := by
  induction coefficients generalizing carry with
  | nil => simp [binaryCarryScan]
  | cons a rest ih =>
    have next := binaryCarryStep_high_length_le width a carry
    have tail := ih (binaryCarryStep (width,a,carry)).2
    simpa only [binaryCarryScan, size_cons, size_word] using
      (show (binaryCarryScan width rest (binaryCarryStep (width,a,carry)).2).2.length ≤
        carry.length + (2 * a.length + 1 + size rest + 1) by omega)

private theorem radixCarryPrefix_size (p : List Word × Tally) (j : ℕ) :
    size (p.2,interpolationFoldAcc (p.1.take j) p.2 ([], []) radixCarryUpdate) ≤
      2 * radixCarryRoom p := by
  let taken := p.1.take j
  have agreement := radixCarryFold_matches_scan p.2 taken [] []
  have hprefix : size taken ≤ size p.1 := by
    simpa only [taken,List.map_id] using size_prefix_map_bank p.1 id j
  have high := radixCarryHigh_length p.2 taken []
  have low := binaryCarryScan_output_size_le p.2 taken []
  have hcount : taken.length ≤ p.1.length := by
    change (p.1.take j).length ≤ p.1.length
    rw [List.length_take]
    exact Nat.min_le_right _ _
  have hdigits := Nat.mul_le_mul_right (2 * p.2.length + 2) hcount
  have hroom : p.1.length * (2 * p.2.length + 2) ≤
      (p.1.length + 1) * (2 * p.2.length + 2) :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  change size (p.2,taken.foldl (fun acc node => radixCarryUpdate p.2 node acc) ([],[])) ≤ _
  rw [agreement,List.append_nil,size_prod,size_prod,size_reverse_list_bank,size_word,size_tally]
  unfold radixCarryRoom
  rw [size_prod]
  simp only [size_tally]
  simp only [List.length_nil,zero_add] at high
  omega

theorem radixCarryFlattenedOutput_with_budget :
    BoundedTask
      (fun p : List Word × Tally => (6 * (p.1.length + 1)) * radixCarryRoom p)
      (fun p => 8 * radixCarryRoom p)
      (fun p => send p)
      (fun p => send (radixCarryFoldOutput p.1 p.2).1.flatten) := by
  let A := List Word × Tally
  let stepCost (p : Word × (Tally × (Word × List Word))) := size p
  let stepRoom (p : Word × (Tally × (Word × List Word))) := (send p).count + size p
  have consume : BoundedTask stepCost stepRoom
      (fun p => .fork (send p.1) (send (p.2.1,p.2.2)))
      (fun p => send (p.2.1,radixCarryUpdate p.2.1 p.1 p.2.2)) := by
    have easy : Easy (fun p : Word × (Tally × (Word × List Word)) =>
        (p.2.1,radixCarryUpdate p.2.1 p.1 p.2.2)) := by
      unfold radixCarryUpdate
      fun_prop
    exact (BoundedTask.of_time easy).conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  have head (p : A) : size p ≤ radixCarryRoom p := by unfold radixCarryRoom; omega
  have pos (p : A) : 1 ≤ radixCarryRoom p := by unfold radixCarryRoom; omega
  have node (p : A) (j : ℕ) (hj : j < p.1.length) :
      size (p.1[j]?.getD (default : Word)) ≤ radixCarryRoom p := by
    rw [List.getElem?_eq_getElem hj]
    have h := size_mem_le_bank p.1 p.1[j] (List.getElem_mem hj)
    have s := head p
    rw [size_prod] at s
    simpa using h.trans (by omega)
  have cost (p : A) (j : ℕ) (hj : j < p.1.length) :
      stepCost (p.1[j]?.getD default,
        (p.2,interpolationFoldAcc (p.1.take j) p.2 ([],[]) radixCarryUpdate)) ≤
        3 * radixCarryRoom p + 1 := by
    unfold stepCost
    rw [size_prod]
    exact Nat.add_le_add_right (by
      have hn := node p j hj
      have hs := radixCarryPrefix_size p j
      change size (p.1[j]?.getD (default : Word)) +
        size (p.2,interpolationFoldAcc (p.1.take j) p.2 ([],[]) radixCarryUpdate) ≤ _
      omega) 1
  have final (p : A) :
      size (p.2,interpolationFoldAcc p.1 p.2 ([],[]) radixCarryUpdate) ≤
        2 * radixCarryRoom p := by
    simpa only [List.take_length] using radixCarryPrefix_size p p.1.length
  have fold := sharedInterpolationFold_bounded stepCost stepRoom ([],[]) radixCarryUpdate
    consume (fun p => 8 * radixCarryRoom p)
    (fun p => by
      rw [interpolationForestRangeSend]
      change size p.1 ≤ _
      have s := head p
      rw [size_prod] at s
      omega)
    (fun p j _ => by
      change size (p.2,interpolationFoldAcc (p.1.take j) p.2 ([],[]) radixCarryUpdate) ≤ _
      have s := radixCarryPrefix_size p j
      omega)
    (fun p j hj => by
      let input := (p.1[j]?.getD default,
        (p.2,interpolationFoldAcc (p.1.take j) p.2 ([],[]) radixCarryUpdate))
      have s := cost p j hj
      have h := pos p
      change stepCost input ≤ _ at s
      change stepCost input + stepCost input ≤ _
      omega)
  have setup : Easy (fun p : A => (p.1,(p.2,(([],[]) : Word × List Word)))) := by fun_prop
  have finish : Easy (fun p : Tally × (Word × List Word) => p.2.2.reverse.flatten) := by fun_prop
  have run := ((BoundedTask.of_time setup).compose fold).compose
    ((BoundedTask.of_time finish).on fun p : A =>
      (p.2,interpolationFoldAcc p.1 p.2 ([],[]) radixCarryUpdate))
  refine run.mono ?_ ?_
  · intro p
    have hsum : (∑ j ∈ Finset.range p.1.length,
        (stepCost (p.1[j]?.getD default,
          (p.2,interpolationFoldAcc (p.1.take j) p.2 ([],[]) radixCarryUpdate)) +
          (send (p.1[j]?.getD (default : Word))).count + 1)) ≤
        p.1.length * (6 * radixCarryRoom p) := by
      calc
        _ ≤ ∑ _j ∈ Finset.range p.1.length, (6 * radixCarryRoom p) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_range] at hj
          have hn := node p j hj
          have hc := cost p j hj
          have hp := pos p
          change _ + size (p.1[j]?.getD (default : Word)) + 1 ≤ _
          omega
        _ = _ := by simp
    have hf := final p
    have hh := head p
    have hp := pos p
    change size p + ((_ + 1) + size (p.2,interpolationFoldAcc p.1 p.2 ([],[]) radixCarryUpdate)) +
      size (p.2,interpolationFoldAcc p.1 p.2 ([],[]) radixCarryUpdate) ≤ _
    rw [show (6 * (p.1.length + 1)) * radixCarryRoom p =
      p.1.length * (6 * radixCarryRoom p) + 6 * radixCarryRoom p by ring]
    unfold interpolationFoldAcc at hsum
    omega
  · intro p
    have hf := final p
    have hh := head p
    let frame := (p.2,interpolationFoldAcc p.1 p.2 ([],[]) radixCarryUpdate)
    change size frame ≤ _ at hf
    change max (max (size p + size p) (max (8 * radixCarryRoom p) _)) _ ≤ _
    apply max_le (max_le (by omega) (max_le ?_ ?_)) ?_
    · omega
    · change size frame + size frame ≤ _
      omega
    · change size frame + size frame ≤ _
      omega

#print axioms radixCarryFlattenedOutput_with_budget

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveHermiteTapeDenominator
import AdaptiveHermiteTapeResources
import Mathlib.Data.List.InsertIdx

/-! Execute one restricted inverse row from the pivot and its peers. The
command uses the same integer denominator for every coefficient of the row. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open private interpolationDeleteNodeWord_easy from AdaptiveInterpolationGeneratedWeights

abbrev HermiteBasisRowInput := (Word × List Word) × Tally

def hermiteTapeBasisRow (p : HermiteBasisRowInput) : List HermiteFraction :=
  hermiteTapeWeightRow (hermiteTapeDenominator p.1,
    (interpolationFactorDynamicSequenceFold p.1.2 p.2).map interpolationSignedDecode)

theorem hermiteTapeBasisRow_poly : Poly hermiteTapeBasisRow := by
  let header (p : HermiteBasisRowInput) := (p.1.2,p.2)
  let d (p : HermiteBasisRowInput) := hermiteTapeDenominator p.1
  let stage (p : HermiteBasisRowInput) :=
    ((p.2,interpolationFactorDynamicSequenceFold p.1.2 p.2),d p)
  let prepare (p : (Tally × List Word) × Grid.S) := (p.2,p.1.2.map interpolationSignedDecode)
  have headerEasy : Easy header := by unfold header; fun_prop
  have denPoly : Poly d := (Easy.fst : Easy (fun p : HermiteBasisRowInput => p.1)).poly.compose
    hermiteTapeDenominator_poly
  have integerRow : Poly stage := (headerEasy.poly.compose hermiteFactorSequence_poly).pair denPoly
  have decode : Poly (List.map interpolationSignedDecode) :=
    Poly.maps interpolationSignedDecode interpolationSignedDecode_easy.poly
  have finish : Poly (fun p => hermiteTapeWeightRow (prepare p)) := by
    have get : Easy (fun p : (Tally × List Word) × Grid.S => p.1.2) := by fun_prop
    exact (Easy.snd.poly.pair (get.poly.compose decode)).compose hermiteTapeWeightRow_poly
  exact integerRow.compose finish

theorem hermiteTapeBasisRow_bounded :
    ∃ C e : ℕ,
      let budget (p : HermiteBasisRowInput) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) send
        (fun p => send (hermiteTapeBasisRow p)) := by
  obtain ⟨_, ⟨e,C,bound⟩, task⟩ := hermiteTapeBasisRow_poly
  exact ⟨C,e,BoundedTask.of_time (task.mono bound)⟩

private theorem hermiteSign_agrees (p : Grid.S) : Grid.whole p = signedMagnitudeValue p := by
  rcases p with ⟨sign,word⟩
  cases sign <;> simp [Grid.whole, Grid.tag, signedMagnitudeValue]

/-- A generated rational row represents the first columns of the restricted
inverse. Every denominator encoding is positive. -/
theorem hermiteTapeBasisRow_correct {j s : ℕ} (nodes : Fin j → Word) (i : Fin j)
    (hjs : j ≤ s) (hn : Function.Injective (Bits.value ∘ nodes)) (width : Tally)
    (b : ℕ) (hb : 0 < b) (hsize : b * j + 2 ≤ width.length)
    (hnodes : ∀ t, Bits.value (nodes t) < 2 ^ b) :
    let peers := ((List.finRange j).filter (fun h => h != i)).map nodes
    let rows := hermiteTapeBasisRow ((nodes i,peers),width)
    (∀ q ∈ rows, hermiteFractionValid q) ∧
      rows.map hermiteFractionValue =
        List.ofFn (fun t : Fin j =>
          lagrangeCheckDecode (fun h => (Bits.value (nodes h) : ℚ)) hjs i (t.castLE hjs)) := by
  let peers := ((List.finRange j).filter (fun h => h != i)).map nodes
  let cs := interpolationFactorDynamicSequenceFold peers width
  let d := hermiteTapeDenominator (nodes i,peers)
  have hden : Grid.whole d =
      hermiteBasisDenominator (fun h => (Bits.value (nodes h) : ℤ)) i :=
    hermiteTapeDenominator_correct nodes i
  have hd : Grid.whole d ≠ 0 := by
    rw [hden]
    apply hermiteBasisDenominator_ne_zero
    intro x y hxy
    apply hn
    change Bits.value (nodes x) = Bits.value (nodes y)
    change (Bits.value (nodes x) : ℤ) = (Bits.value (nodes y) : ℤ) at hxy
    exact Int.ofNat.inj hxy
  obtain ⟨hvalid,hdecode⟩ := hermiteTapeWeightRow_correct d (cs.map interpolationSignedDecode) hd
  obtain ⟨hlen,hval⟩ := hermiteNumeratorScan_basis nodes i width b hb hsize hnodes
  change (interpolationFactorRowSignedValues cs).length = j at hlen
  change ∀ t : Fin j, (interpolationFactorRowSignedValues cs)[t.val]? =
    some ((hermiteBasisNumerator (fun h => (Bits.value (nodes h) : ℤ)) i).coeff t.val) at hval
  refine ⟨hvalid, ?_⟩
  change (hermiteTapeWeightRow (d,cs.map interpolationSignedDecode)).map hermiteFractionValue = _
  rw [hdecode]
  have hmap : (cs.map interpolationSignedDecode).map Grid.whole =
      interpolationFactorRowSignedValues cs := by
    simp only [interpolationFactorRowSignedValues, List.map_map]
    congr 1
    funext word
    exact hermiteSign_agrees (interpolationSignedDecode word)
  rw [show (fun c : Grid.S => (Grid.whole c : ℚ) / (Grid.whole d : ℚ)) =
    (fun c : ℤ => (c : ℚ) / (Grid.whole d : ℚ)) ∘ Grid.whole from rfl,
    ← List.map_map, hmap]
  apply List.ext_getElem
  · simp [hlen]
  · intro t h₁ h₂
    have ht : t < j := by simpa using h₂
    have hp : t < (interpolationFactorRowSignedValues cs).length := by simpa [hlen] using ht
    have hv := hval ⟨t,ht⟩
    rw [List.getElem?_eq_getElem hp, Option.some.injEq] at hv
    rw [List.getElem_map, hv, hden, List.getElem_ofFn]
    simpa only [Int.cast_natCast] using
      (hermiteDecodeCoefficient (fun h => (Bits.value (nodes h) : ℤ)) hjs i ⟨t,ht⟩).symm

def hermiteIndexBasisRowInput (p : (List Word × Tally) × Tally) : HermiteBasisRowInput :=
  ((Iter.pick [] p.1, interpolationDeleteNodeWord p.1),p.2)

theorem hermiteIndexBasisRowInput_easy : Easy hermiteIndexBasisRowInput := by
  exact ((Easy.fst.compose (Iter.facile [])).pair
    (Easy.fst.compose interpolationDeleteNodeWord_easy)).pair Easy.snd

theorem hermiteIndexBasisRowInput_eq {j : ℕ} (nodes : Fin j → Word) (i : Fin j)
    (width : Tally) :
    hermiteIndexBasisRowInput (((List.finRange j).map nodes,tally i.val),width) =
      ((nodes i,((List.finRange j).filter (fun h => h != i)).map nodes),width) := by
  have hp : i.val < (List.finRange j).length := by simp
  have hm : i.val < ((List.finRange j).map nodes).length := by simp
  have hidx : (List.finRange j)[i.val] = i := by simp
  have hpick : Iter.pick [] ((List.finRange j).map nodes,tally i.val) = nodes i := by
    simp only [Iter.pick, tally_length, List.headD_eq_head?_getD, List.head?_drop,
      List.getElem?_eq_getElem hm, List.getElem_map, hidx, Option.getD_some]
  have hpeers : interpolationDeleteNodeWord ((List.finRange j).map nodes,tally i.val) =
      ((List.finRange j).filter (fun h => h != i)).map nodes := by
    rw [show interpolationDeleteNodeWord ((List.finRange j).map nodes,tally i.val) =
        ((List.finRange j).map nodes).eraseIdx i.val by
          simp [interpolationDeleteNodeWord, cutLists, tally_length, List.drop_drop,
            List.eraseIdx_eq_take_drop_succ],
      List.eraseIdx_map, ← (List.nodup_finRange j).erase_getElem i.val hp,
      hidx, (List.nodup_finRange j).erase_eq_filter]
  simp only [hermiteIndexBasisRowInput, hpick, hpeers]

#print axioms hermiteTapeBasisRow_bounded
#print axioms hermiteTapeBasisRow_correct
#print axioms hermiteIndexBasisRowInput_easy
#print axioms hermiteIndexBasisRowInput_eq

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

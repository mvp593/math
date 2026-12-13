/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveHermiteTapeNumerator
import AdaptiveInterpolationBank
import OAI.Computability.NearSquareRoot.BoundedProgramForget

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open private resize_eq_sized from CarrySplit
open private sameSignedBit from AdaptiveInterpolationSignedUpdate

private theorem hermiteLongShort_poly : Poly longShortWordMul := by
  refine Poly.of_bound longShortWordMul_bounded.forget ?_
  let d : Dom (size : LongShortInput → ℕ) (fun p => size p + 1) :=
    (Dom.base _).add (Dom.const _ 1)
  apply ((Dom.const _ 8).mul (d.pow 2)).mono
  intro p
  have hl : p.2.2.length ≤ size p := by
    simp only [size_prod, size_word]
    omega
  rw [pow_two, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

private abbrev HermiteFactorEntryInput := (Word × Tally) × (Word × Word)

private theorem hermiteFactorEntry_poly :
    Poly (fun p : HermiteFactorEntryInput =>
      interpolationFactorResult p.1.1 p.1.2 p.2) := by
  have first : Easy (fun p : HermiteFactorEntryInput => interpolationSignedDecode p.2.1) := by fun_prop
  have term : Easy (fun p : HermiteFactorEntryInput => interpolationFactorTerm p.2) := by fun_prop
  have arg : Easy (fun p : HermiteFactorEntryInput =>
    (p.1.2,p.1.1,(interpolationFactorTerm p.2).2)) := by fun_prop
  have mul := arg.poly.compose hermiteLongShort_poly
  have data : Poly (fun p : HermiteFactorEntryInput =>
    (p.1.2, (interpolationSignedDecode p.2.1,
      ((interpolationFactorTerm p.2).1, longShortWordMul
        (p.1.2,p.1.1,(interpolationFactorTerm p.2).2))))) :=
    (show Easy (fun p : HermiteFactorEntryInput => p.1.2) by fun_prop).poly.pair
      (first.poly.pair ((term.compose Easy.fst).poly.pair mul))
  have encode : Easy interpolationSignedEncode := by unfold interpolationSignedEncode; fun_prop
  exact data.compose (easy_signedMagnitudeMerge_dynamic.compose encode).poly

private theorem hermiteFactorNodes_poly : Poly interpolationFactorNodes := by
  have pair : Easy interpolationFactorPairLists := by
    unfold interpolationFactorPairLists interpolationSignedZero interpolationSignedEncode
    fun_prop
  have zip : Task (fun w => size (interpolationFactorPairLists w))
      (fun w => send (interpolationFactorPairLists w))
      (fun w => send (interpolationFactorNodes w)) :=
    zip_spec.on interpolationFactorPairInput
  have prepare : Computes size interpolationFactorPairLists := pair
  exact Poly.of_bound (prepare.compose zip) ((Dom.base _).add pair.poly.length)

private def hermiteFactorStep (p : (Tally × List Word) × Word) : Tally × List Word :=
  (p.1.1, (interpolationFactorNodes p.1.2).map
    (fun node => interpolationFactorResult p.2 p.1.1 node))

private theorem hermiteFactorStep_poly : Poly hermiteFactorStep := by
  have header : Easy (fun p : (Tally × List Word) × Word => (p.2,p.1.1)) := by fun_prop
  have row : Easy (fun p : (Tally × List Word) × Word => p.1.2) := by fun_prop
  have width : Easy (fun p : (Tally × List Word) × Word => p.1.1) := by fun_prop
  exact width.poly.pair ((header.poly.pair (row.poly.compose hermiteFactorNodes_poly)).compose
    (Poly.push ([],[]) ([],[]) hermiteFactorEntry_poly))

private theorem hermiteFactorEntry_length (factor : Word) (width : Tally) (p : Word × Word) :
    (interpolationFactorResult factor width p).length = width.length + 1 := by
  have h (acc term : Bool × Word) : (signedMagnitudeMerge width (acc,term)).2.length = width.length := by
    cases hs : sameSignedBit (acc.1,term.1) <;>
      cases ha : more (acc.2,term.2) <;> cases hb : more (term.2,acc.2) <;>
      simp [signedMagnitudeMerge, hs, ha, hb, resize_eq_sized, sized_length]
  simp [interpolationFactorResult, interpolationSignedEncode, h]

private theorem hermiteFactorFold_shape (l : List Word) (a : Tally × List Word) :
    let result := l.foldl (fun s f => hermiteFactorStep (s,f)) a
    result.1 = a.1 ∧ result.2.length = a.2.length + l.length ∧
      (l = [] ∨ ∀ w ∈ result.2, w.length = a.1.length + 1) := by
  induction l generalizing a with
  | nil => simp
  | cons f l ih =>
    let next := hermiteFactorStep (a,f)
    have hlen : next.2.length = a.2.length + 1 := by simp [next, hermiteFactorStep, interpolationFactorNodes]
    have hn : ∀ w ∈ next.2, w.length = a.1.length + 1 := by
      intro w hw
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hw
      exact hermiteFactorEntry_length f a.1 p
    obtain ⟨hw,hl,he⟩ := ih next
    refine ⟨hw, ?_, Or.inr ?_⟩
    · change (l.foldl (fun s f => hermiteFactorStep (s,f)) next).2.length =
        a.2.length + (f :: l).length
      rw [hl, hlen, List.length_cons]
      omega
    rcases he with h | h
    · subst l
      exact hn
    · exact h

theorem hermiteFactorSequence_poly :
    Poly (fun p : List Word × Tally =>
      (p.2,interpolationFactorDynamicSequenceFold p.1 p.2)) := by
  have prepare : Easy (fun p : List Word × Tally =>
    (p.1, (p.2, interpolationNumeratorInitialRow))) := by fun_prop
  have fold := Poly.fold_left hermiteFactorStep_poly 16 2 (by
    intro s l hp
    obtain ⟨hwidth,hlen,hw⟩ := hermiteFactorFold_shape l s.2
    let out := l.foldl (fun a f => hermiteFactorStep (a,f)) s.2
    change out.1 = s.2.1 at hwidth
    change out.2.length = s.2.2.length + l.length at hlen
    change l = [] ∨ ∀ w ∈ out.2, w.length = s.2.1.length + 1 at hw
    have hs : size s = size s.1 + size s.2.1 + size s.2.2 + 2 := by simp [size_prod]; omega
    have hn : s.2.2.length ≤ size s.2.2 := by have := costSum_le_length_size s.2.2; omega
    have ht : s.2.1.length ≤ size s.2.1 := by rw [size_tally]; omega
    have hp' : l.length ≤ size s.1 := by
      have := hp.length_le
      have := costSum_le_length_size s.1
      omega
    let cap := size s + 1
    have hcap : 0 < cap := by dsimp [cap]; omega
    have houtlen : out.2.length ≤ cap := by dsimp [cap]; omega
    have hb : 2 * (s.2.1.length + 1) + 8 ≤ 10 * cap := by dsimp [cap]; omega
    have hsquare : cap ≤ cap * cap := Nat.le_mul_of_pos_left cap hcap
    rcases hw with rfl | hw
    · change size s.2 ≤ 16 * cap ^ 2
      have hsub : size s.2 ≤ cap := by simp only [cap, size_prod]; omega
      simp only [pow_two]
      omega
    · have hbank := size_wordList_le (s.2.1.length + 1) out.2 (fun _ h => (hw _ h).le)
      have hmul := Nat.mul_le_mul houtlen hb
      change size out ≤ 16 * cap ^ 2
      rw [size_prod, hwidth, pow_two]
      have hhead : size s.2.1 + 1 ≤ cap := by dsimp [cap]; omega
      nlinarith)
  have assemble := prepare.poly.compose fold
  have eval (roots : List Word) (width : Tally) (init : List Word) :
      roots.foldl (fun s f => hermiteFactorStep (s,f)) (width,init) =
        (width,roots.foldl (fun row factor =>
          (interpolationFactorNodes row).map (interpolationFactorResult factor width)) init) := by
    induction roots generalizing init with
    | nil => rfl
    | cons f roots ih => simpa only [List.foldl_cons, hermiteFactorStep] using ih _
  simpa only [eval, interpolationFactorDynamicSequenceFold] using assemble

#print axioms hermiteFactorSequence_poly

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

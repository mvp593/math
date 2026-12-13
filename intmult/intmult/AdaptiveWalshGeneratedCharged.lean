/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshChargedHeaderProducer
import AdaptiveWalshChargedFlatRow

/-! Identify the actual output of the unary charged-table generator with the
pinned rectangle enumeration, including occurrence order. -/
namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

open private walshChargedOnSupport walshChargedSupport walshSupportLetters
  walshRectangleSupports from AdaptiveWalshChargedRectangles
open private supportWeight supportLimit assignmentWidth activeBitsTally_length
  from AdaptiveWalshChargedHeaderProducer

def walshGeneratedChargedHeader (L b t : ℕ) : WalshChargedHeader :=
  (tally L, (tally b, tally t))

private theorem scalingRunWords_ofFn (n : ℕ) :
    scalingRunWords n = List.ofFn (fun j : Fin (2 ^ n) => phrase n j.val) := by
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp [scalingRunWords]

private theorem supportMask_count {L : ℕ} (S : Finset (Fin L)) :
    (walshChargedSupportWord L S).reverse.count true = S.card := by
  rw [← activeBitsTally_length, List.length_map, List.filter_reverse, List.length_reverse]
  unfold walshChargedSupportWord
  rw [List.ofFn_eq_map, List.filter_map, List.length_map]
  change ((List.finRange L).filter (fun i => decide (i ∈ S))).length = S.card
  rw [walshSupportEnumerationBridge, List.length_ofFn]

private theorem supportMask_index {L : ℕ} (j : Fin (2 ^ L)) :
    walshLetterIndex L (fun i => decide (i ∈ Finset.univ.filter
      (fun i => (walshLetterIndex L).symm j i = true))) = j := by
  rw [← (walshLetterIndex L).apply_symm_apply j]
  congr 1
  funext i
  simp

private theorem supportMask_word {L : ℕ} (j : Fin (2 ^ L)) :
    let S := Finset.univ.filter (fun i => (walshLetterIndex L).symm j i = true)
    phrase L j.val = (walshChargedSupportWord L S).reverse := by
  dsimp only
  exact (congrArg (fun x : Fin (2 ^ L) => phrase L x.val) (supportMask_index j)).symm.trans
    (phrase_walshLetterIndex L _)

private theorem runtimePackets_support {L : ℕ} (b t : ℕ) (S : Finset (Fin L)) :
    walshChargedAssignmentsForSupport
        (walshGeneratedChargedHeader L b t, (walshChargedSupportWord L S).reverse) =
      (walshChargedOnSupport b t S).map (fun r => walshChargedWireRuntimePacket (walshChargedWireEncode r)) := by
  unfold walshChargedAssignmentsForSupport supportWeight supportLimit assignmentWidth
  simp only [walshGeneratedChargedHeader, tally_length, supportWeight, supportMask_count]
  by_cases h : S.card ≤ t
  · simp only [h, ite_true, walshChargedOnSupport, dite_true, scalingRunWords_ofFn, List.map_ofFn]
    apply List.ext_getElem
    · simp [pow_mul]
    · intro i hi hj
      simp only [List.getElem_ofFn, Function.comp_apply]
      let j : Fin ((2 ^ b) ^ S.card) := ⟨i, by simpa using hj⟩
      have hv : walshChargedWireEncode
          (⟨⟨S.card, Nat.lt_succ_of_le h⟩, walshChargedSupport S, walshSupportLetters b S j⟩ :
            ChargedRectangle L b t) = ⟨S, j, h⟩ := by
        change (⟨S, (walshChargedWireAssignments b S).symm (walshSupportLetters b S j), h⟩ :
          WalshChargedWireRow L b t) = _
        have e : walshSupportLetters b S j = walshChargedWireAssignments b S j := rfl
        rw [e, Equiv.symm_apply_apply]
      change _ = walshChargedWireRuntimePacket (walshChargedWireEncode
        ⟨⟨S.card, Nat.lt_succ_of_le h⟩, walshChargedSupport S, walshSupportLetters b S j⟩)
      rw [hv]
      simp [walshChargedWireRuntimePacket, phrase_walshChargedWireMaskCode, j]
  · simp [walshChargedOnSupport, h]

theorem walshChargedHeaderProducer_packets (L b t : ℕ) :
    walshChargedHeaderProducer (walshGeneratedChargedHeader L b t) =
      (walshChargedWireRows L b t).map walshChargedWireRuntimePacket := by
  unfold walshChargedHeaderProducer walshChargedWireRows walshChargedRectangles walshRectangleSupports
  simp only [walshGeneratedChargedHeader, tally_length, scalingRunWords_ofFn,
    List.map_map, List.map_flatMap, List.ofFn_eq_map, List.filter_map,
    List.flatMap_map, Function.comp_def]
  generalize List.finRange (2 ^ L) = js
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.filter_cons, List.flatMap_cons]
    have hj := supportMask_word j
    dsimp only at hj
    rw [hj, supportMask_count]
    by_cases h : (Finset.univ.filter fun i => (walshLetterIndex L).symm j i = true).card ≤ t
    · simp only [h, decide_true, ite_true, List.flatMap_cons, ih]
      rw [hj]
      exact congrArg (· ++ _) (runtimePackets_support b t _)
    · simp [h, walshChargedOnSupport, ih]

end AdaptiveTape

#print axioms AdaptiveTape.walshChargedHeaderProducer_packets
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

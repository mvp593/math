/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeShift

/-! Uniform selected binary shift modulus for every query count `m ≥ 2`.

For `d = Nat.clog 2 m`, the selected word is the first word accepted by
`findBinaryShiftModulus d`; interpreting that word as a binary polynomial
gives a monic irreducible polynomial of `natDegree` exactly `d`.  The
existing bounded tape search for the modulus, specialised along
`m ↦ Nat.clog 2 m`, sends `(true, q m)`. -/

namespace AdaptiveTape.NativeGood

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open Polynomial OAI.Computability.NearSquareRoot

/-- The first accepted modulus index for degree `Nat.clog 2 m`
(the dummy index `0` is never used when `2 ≤ m`, by
`findBinaryShiftModulus_spec`). -/
def selectedModulusWord (m : ℕ) : Fin (2 ^ Nat.clog 2 m) :=
  (findBinaryShiftModulus (Nat.clog 2 m)).getD ⟨0, by positivity⟩

/-- The selected monic modulus word for degree `Nat.clog 2 m`. -/
def q (m : ℕ) : Word :=
  binaryMonicWord (Nat.clog 2 m) (selectedModulusWord m)

theorem clog_two_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Nat.clog 2 m :=
  Nat.clog_pos (by norm_num) (by omega)

theorem selectedModulusWord_eq {m : ℕ} (hm : 2 ≤ m) :
    ∃ w : Fin (2 ^ Nat.clog 2 m),
      findBinaryShiftModulus (Nat.clog 2 m) = some w ∧ selectedModulusWord m = w ∧
        Irreducible (binaryMonicPolynomial (Nat.clog 2 m)
          ((KernelComputableAddress.packSig (Nat.clog 2 m)).symm w)) := by
  obtain ⟨w, hw, hi⟩ := findBinaryShiftModulus_spec _ (clog_two_pos hm)
  exact ⟨w, hw, by simp [selectedModulusWord, hw], hi⟩

/-- The binary word polynomial of the selected modulus is the monic
polynomial found by the exhaustive search. -/
theorem binaryWordPolynomial_q {m : ℕ} (_hm : 2 ≤ m) :
    binaryWordPolynomial (q m) =
      binaryMonicPolynomial (Nat.clog 2 m)
        ((KernelComputableAddress.packSig (Nat.clog 2 m)).symm (selectedModulusWord m)) := by
  unfold q binaryMonicWord
  rw [binaryWordPolynomial_encode, binaryModulusCoefficients_polynomial]

/-- Main specification: the selected modulus polynomial is monic,
irreducible, of `natDegree` `Nat.clog 2 m`, and its word has length
`Nat.clog 2 m + 1`.  Uniform in `m`. -/
theorem q_spec {m : ℕ} (hm : 2 ≤ m) :
    (binaryWordPolynomial (q m)).Monic ∧
      Irreducible (binaryWordPolynomial (q m)) ∧
      (binaryWordPolynomial (q m)).natDegree = Nat.clog 2 m ∧
      (q m).length = Nat.clog 2 m + 1 := by
  obtain ⟨w, _hw, hsel, hi⟩ := selectedModulusWord_eq hm
  have hpoly := binaryWordPolynomial_q hm
  rw [hsel] at hpoly
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpoly]; exact binaryMonicPolynomial_monic _ _
  · rw [hpoly]; exact hi
  · rw [hpoly]; exact binaryMonicPolynomial_natDegree _ _
  · exact binaryMonicWord_length _ _

/-- The existing bounded modulus tape search, specialised from the
positive degree to `m ≥ 2` via `d = Nat.clog 2 m`, sends `(true, q m)`. -/
theorem q_tape_bounded :
    ∃ C e : ℕ,
      let budget (m : {m : ℕ // 2 ≤ m}) :=
        C * (binarySearchScale (Nat.clog 2 m.val) + 1) ^ e
      BoundedTask budget
        (fun m => size (tally (Nat.clog 2 m.val), tally (Nat.clog 2 m.val / 2)) + budget m)
        (fun m => send (tally (Nat.clog 2 m.val), tally (Nat.clog 2 m.val / 2)))
        (fun m => send (true, q m.val)) := by
  obtain ⟨C, e, task⟩ := binaryShiftModulusTape_bounded
  refine ⟨C, e, ?_⟩
  have h := task.on (fun m : {m : ℕ // 2 ≤ m} =>
    (⟨Nat.clog 2 m.val, clog_two_pos m.property⟩ : {n : ℕ // 0 < n}))
  refine h.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
  intro m
  obtain ⟨w, hw, hsel, _hi⟩ := selectedModulusWord_eq m.property
  rw [hw]
  simp [q, hsel]

end AdaptiveTape.NativeGood

#print axioms AdaptiveTape.NativeGood.q_spec
#print axioms AdaptiveTape.NativeGood.q_tape_bounded
#print axioms AdaptiveTape.NativeGood.binaryWordPolynomial_q
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

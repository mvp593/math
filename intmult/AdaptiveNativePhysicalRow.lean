/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeShift

/-! Uniform native physical row, adapted from
`AdaptiveTape.binaryWordShiftValue_correct` /
`AdaptiveTape.binaryWordShiftRow_correct` in `AdaptiveWalshTapeShift`.

Uniform across all inputs: arbitrary query count `m`, arbitrary moment
`v`, and arbitrary monic irreducible `g` of degree `d` over `ZMod 2`
(`hd : g.natDegree = d`).  The modulus word `q` is runtime data
satisfying `binaryWordPolynomial q = g` and `q.length = d + 1` (as
produced by the bounded candidate search of `completion-proof`
chapter 03 §1/§3).  The actual `shiftFieldProject` / `shiftFieldNodes` /
`shiftFieldRowOrder` (coefficient digits via `finFunctionFinEquiv`)
are used throughout; no Walsh-specific degree or modulus is hardcoded. -/

namespace AdaptiveTape.NativeGood

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open Polynomial OAI.Computability.NearSquareRoot

open private bitCoefficient from AdaptiveWalshTapeField
open private HornerState binaryHornerStep binaryHornerFold_bounds from AdaptiveWalshTapeField
open private modulusDegreeRuler from AdaptiveWalshTapeRemainder
open private binaryDigit_phrase from AdaptiveWalshTapeModulus
open private binaryWordPolynomial_reduced foldr_horner_eq_sum from AdaptiveWalshTapeShift

variable {g : (ZMod 2)[X]} {d m v : ℕ} {q : Word}

/-- A word of length `d + 1` whose binary polynomial is the monic degree-`d`
polynomial `g` is exactly the enumerated monic word of `g`'s lower
coefficients, and that enumerated polynomial is `g`. -/
private theorem nativeModulusWord_eq (hg : g.Monic) (hd : g.natDegree = d)
    (hq_len : q.length = d + 1) (hq_poly : binaryWordPolynomial q = g) :
    ∃ u : Fin (2 ^ d), q = binaryMonicWord d u ∧
      binaryMonicPolynomial d ((KernelComputableAddress.packSig d).symm u) = g := by
  refine ⟨KernelComputableAddress.packSig d (fun i : Fin d => g.coeff i.val), ?_, ?_⟩
  · have hlower : (KernelComputableAddress.packSig d).symm
        (KernelComputableAddress.packSig d (fun i : Fin d => g.coeff i.val)) =
        (fun i : Fin d => g.coeff i.val) := Equiv.symm_apply_apply _ _
    have hpoly_u : binaryWordPolynomial
        (binaryMonicWord d (KernelComputableAddress.packSig d
          (fun i : Fin d => g.coeff i.val))) = g := by
      have hcovers : binaryMonicPolynomial d (fun i : Fin d => g.coeff i.val) = g := by
        have h := binaryMonicPolynomial_covers hg
        rwa [hd] at h
      rw [binaryMonicWord, binaryWordPolynomial_encode,
        binaryModulusCoefficients_polynomial, hlower]
      exact hcovers
    have hbitinj : Function.Injective bitCoefficient := by
      intro b c h
      cases b <;> cases c <;> simp_all [bitCoefficient]
    apply List.ext_getElem
    · rw [hq_len, binaryMonicWord_length]
    · intro i hi1 hi2
      have hc1 : bitCoefficient q[i] = g.coeff i := by
        have h := congrArg (fun p : (ZMod 2)[X] => p.coeff i) hq_poly
        rw [binaryWordPolynomial_coeff, List.getElem?_eq_getElem hi1, Option.getD_some] at h
        exact h
      have hc2 : bitCoefficient (binaryMonicWord d (KernelComputableAddress.packSig d
            (fun i : Fin d => g.coeff i.val)))[i] = g.coeff i := by
        have h := congrArg (fun p : (ZMod 2)[X] => p.coeff i) hpoly_u
        rw [binaryWordPolynomial_coeff, List.getElem?_eq_getElem hi2, Option.getD_some] at h
        exact h
      exact hbitinj (hc1.trans hc2.symm)
  · have hlower : (KernelComputableAddress.packSig d).symm
        (KernelComputableAddress.packSig d (fun i : Fin d => g.coeff i.val)) =
        (fun i : Fin d => g.coeff i.val) := Equiv.symm_apply_apply _ _
    rw [hlower]
    have h := binaryMonicPolynomial_covers hg
    rwa [hd] at h

/-- The enumerated monic word of a monic degree-`d` polynomial `g` has
binary polynomial `g`. -/
private theorem nativeMonicWord_polynomial (_hg : g.Monic) (_hd : g.natDegree = d)
    (u : Fin (2 ^ d))
    (hu : binaryMonicPolynomial d ((KernelComputableAddress.packSig d).symm u) = g) :
    binaryWordPolynomial (binaryMonicWord d u) = g := by
  rw [binaryMonicWord, binaryWordPolynomial_encode, binaryModulusCoefficients_polynomial, hu]

/-- Binary word multiplication for the runtime modulus word `q` computes
multiplication in `AdjoinRoot g`. -/
private theorem nativeWordMul (hg : g.Monic) (hd : g.natDegree = d)
    (hq_len : q.length = d + 1) (hq_poly : binaryWordPolynomial q = g) (a b : Word) :
    AdjoinRoot.mk g (binaryWordPolynomial (binaryWordFieldMul (q, (a, b)))) =
      AdjoinRoot.mk g (binaryWordPolynomial a) * AdjoinRoot.mk g (binaryWordPolynomial b) := by
  obtain ⟨u, rfl, hg_eq⟩ := nativeModulusWord_eq hg hd hq_len hq_poly
  have h := binaryWordFieldMul_polynomial d u a b
  rw [hg_eq] at h
  rw [h, ← AdjoinRoot.modByMonicHom_mk hg, AdjoinRoot.mk_leftInverse hg, map_mul]

/-- Horner evaluation for the runtime modulus word, at a length-`d` node
with length-`d` coefficients. -/
private theorem nativeWordHorner (hg : g.Monic) (hd : g.natDegree = d)
    (hq_len : q.length = d + 1) (hq_poly : binaryWordPolynomial q = g)
    (node : Word) (coeffs : List Word)
    (hn : node.length = d) (hc : ∀ c ∈ coeffs, c.length = d) :
    AdjoinRoot.mk g (binaryWordPolynomial (binaryWordHorner ((q, node), coeffs))) =
      (coeffs.map (AdjoinRoot.mk g ∘ binaryWordPolynomial)).foldr
        (fun c y => c + AdjoinRoot.mk g (binaryWordPolynomial node) * y) 0 := by
  obtain ⟨u, rfl, hg_eq⟩ := nativeModulusWord_eq hg hd hq_len hq_poly
  have hq_len' : (binaryMonicWord d u).length = d + 1 := binaryMonicWord_length _ _
  have hq_poly' : binaryWordPolynomial (binaryMonicWord d u) = g :=
    nativeMonicWord_polynomial hg hd u hg_eq
  let init : HornerState :=
    ((binaryMonicWord d u, node), fill false (modulusDegreeRuler (binaryMonicWord d u)))
  have zeroInit : binaryWordPolynomial init.2 = 0 := by
    ext i
    rw [binaryWordPolynomial_coeff,
      show init.2 = fill false (modulusDegreeRuler (binaryMonicWord d u)) from rfl,
      fill_eq, List.getElem?_replicate, coeff_zero]
    split <;> rfl
  induction coeffs with
  | nil =>
    change AdjoinRoot.mk g (binaryWordPolynomial init.2) = 0
    rw [zeroInit, map_zero]
  | cons c l ih =>
    let s := l.reverse.foldl (fun s c => binaryHornerStep (s, c)) init
    have hkeep : s.1 = (binaryMonicWord d u, node) :=
      (binaryHornerFold_bounds l.reverse init).1
    have use := ih (fun c h => hc c (List.mem_cons_of_mem _ h))
    have hfit : c.length ≤ (binaryWordFieldMul (binaryMonicWord d u, (node, s.2))).length := by
      rw [binaryWordFieldMul_length d u _ _ hn]
      exact (hc c List.mem_cons_self).le
    change AdjoinRoot.mk g (binaryWordPolynomial
      (binaryWordHorner ((binaryMonicWord d u, node), c :: l))) = _
    unfold binaryWordHorner
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change AdjoinRoot.mk g (binaryWordPolynomial
      (binaryWordFieldAdd (binaryWordFieldMul (s.1.1, (s.1.2, s.2)), c))) = _
    rw [hkeep, binaryWordFieldAdd_polynomial _ _ hfit, map_add]
    have mul := nativeWordMul hg hd hq_len' hq_poly' node s.2
    rw [mul]
    change _ = AdjoinRoot.mk g (binaryWordPolynomial c) +
      AdjoinRoot.mk g (binaryWordPolynomial node) *
        (l.map (AdjoinRoot.mk g ∘ binaryWordPolynomial)).foldr
          (fun c y => c + AdjoinRoot.mk g (binaryWordPolynomial node) * y) 0
    change AdjoinRoot.mk g (binaryWordPolynomial s.2) = _ at use
    rw [use, add_comm]

/-- The field index of a binary word is the word itself: decoding the
coefficient digits of `phrase n k` returns `k`. -/
private theorem nativeShiftFieldIndex_word (hg : g.Monic) (u : Fin (2 ^ g.natDegree)) :
    (shiftFieldIndex hg).symm u =
      AdjoinRoot.mk g (binaryWordPolynomial (phrase g.natDegree u.val)) := by
  apply (shiftFieldIndex hg).injective
  rw [Equiv.apply_symm_apply]
  change u = (KernelComputableAddress.packSig g.natDegree)
    (shiftFieldCoordinates hg (AdjoinRoot.mk g (binaryWordPolynomial (phrase g.natDegree u.val))))
  apply (KernelComputableAddress.packSig g.natDegree).symm.injective
  rw [Equiv.symm_apply_apply]
  funext j
  have hj : j.val < (phrase g.natDegree u.val).length := by simp [phrase_length]
  rw [shiftFieldCoordinates_apply hg, AdjoinRoot.modByMonicHom_mk,
    binaryWordPolynomial_reduced hg _ (by simp [phrase_length]), binaryWordPolynomial_coeff,
    List.getElem?_eq_getElem hj, Option.getD_some]
  apply ZMod.val_injective 2
  rw [show ∀ b : Bool, (bitCoefficient b).val = Bits.digit b from by decide,
    binaryDigit_phrase _ _ _ hj]
  conv_rhs => rw [← (KernelComputableAddress.packSig g.natDegree).apply_symm_apply u,
    KernelComputableAddress.digit_packSig]

/-- One binary shift value for arbitrary `m` and `v`, and any monic
irreducible `g` of degree `d` (`hd`), with runtime modulus word `q`. -/
theorem binaryWordShiftValue_correct_native [Fact (Irreducible g)] (hg : g.Monic)
    (hd : g.natDegree = d) (hpos : 0 < g.natDegree) (hm : m ≤ 2 ^ g.natDegree)
    (hq_len : q.length = d + 1) (hq_poly : binaryWordPolynomial q = g)
    (u : Fin v → Fin (2 ^ g.natDegree)) (j : Fin m) :
    (bif binaryWordShiftValue ((q, phrase g.natDegree j.val),
        List.ofFn (fun i => phrase g.natDegree (u i).val)) then (1 : ZMod 2) else 0) =
      predictorShift (shiftFieldProject hg ⟨0, hpos⟩) (shiftFieldNodes hg hm)
        (fun i => (shiftFieldIndex hg).symm (u i)) j := by
  obtain ⟨uIdx, rfl, hg_eq⟩ := nativeModulusWord_eq hg hd hq_len hq_poly
  have hq_len' : (binaryMonicWord d uIdx).length = d + 1 := binaryMonicWord_length _ _
  have hq_poly' : binaryWordPolynomial (binaryMonicWord d uIdx) = g :=
    nativeMonicWord_polynomial hg hd uIdx hg_eq
  let node := phrase g.natDegree j.val
  let coeffs := List.ofFn (fun i => phrase g.natDegree (u i).val)
  let w := binaryWordHorner ((binaryMonicWord d uIdx, node), coeffs)
  have hn : node.length = g.natDegree := phrase_length _ _
  have hc : ∀ c ∈ coeffs, c.length = g.natDegree := by
    intro c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact phrase_length _ _
  have hw : w.length ≤ g.natDegree := by
    have h := (binaryWordHorner_length d uIdx node coeffs (by rw [← hd]; exact hn)).le
    rw [hd]
    exact h
  have hproj : shiftFieldProject hg ⟨0, hpos⟩ (AdjoinRoot.mk g (binaryWordPolynomial w)) =
      bitCoefficient (Iter.pick false (w, ([] : Tally))) := by
    rw [shiftFieldProject_mk, binaryWordPolynomial_reduced hg w hw, binaryWordPolynomial_coeff]
    congr 1
    cases w <;> rfl
  have hn' : node.length = d := by rw [← hd]; exact hn
  have hc' : ∀ c ∈ coeffs, c.length = d := by
    intro c hc'; rw [← hd]; exact hc c hc'
  have hhorner := nativeWordHorner hg hd hq_len' hq_poly' node coeffs hn' hc'
  change AdjoinRoot.mk g (binaryWordPolynomial w) = _ at hhorner
  change bitCoefficient (Iter.pick false (w, ([] : Tally))) = _
  rw [← hproj, hhorner]
  congr 1
  change _ = ∑ i : Fin v, (shiftFieldIndex hg).symm (u i) * (shiftFieldNodes hg hm j) ^ i.val
  simp only [coeffs, List.map_ofFn]
  rw [foldr_horner_eq_sum]
  simp only [shiftFieldNodes, nativeShiftFieldIndex_word, Fin.val_castLE, node, Function.comp_apply]

/-- One full binary shift row for arbitrary `m` and `v`, and any monic
irreducible `g` of degree `d` (`hd`), with runtime modulus word `q`.
Coefficient digits are decoded by `finFunctionFinEquiv` and the row
order is `shiftFieldRowOrder`. -/
theorem binaryWordShiftRow_correct_native [Fact (Irreducible g)] (hg : g.Monic)
    (hd : g.natDegree = d) (hpos : 0 < g.natDegree) (hm : m ≤ 2 ^ g.natDegree)
    (hq_len : q.length = d + 1) (hq_poly : binaryWordPolynomial q = g)
    (r : Fin ((2 ^ g.natDegree) ^ v)) :
    binaryWordShiftRow
        ((q, List.ofFn (fun i : Fin v => phrase g.natDegree ((finFunctionFinEquiv.symm r) i).val)),
          List.ofFn (fun i : Fin m => phrase g.natDegree i.val)) =
      List.ofFn (fun j =>
        predictorShift (shiftFieldProject hg ⟨0, hpos⟩) (shiftFieldNodes hg hm)
          (shiftFieldRowOrder hg v r) j == 1) := by
  rw [binaryWordShiftRow_eq, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply]
  have h := binaryWordShiftValue_correct_native hg hd hpos hm hq_len hq_poly
    (finFunctionFinEquiv.symm r) j
  have hrow : (shiftFieldRowOrder hg v) r =
      (fun i => (shiftFieldIndex hg).symm (finFunctionFinEquiv.symm r i)) := rfl
  rw [hrow, ← h]
  cases binaryWordShiftValue _ <;> rfl

/-- The packaged tape bounds from `AdaptiveWalshTapeShift` apply to the
same commands for every runtime modulus word. -/
theorem binaryWordShiftValue_bounded_native :
    ∃ C e : ℕ,
      let budget (p : (Word × Word) × List Word) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (binaryWordShiftValue p)) :=
  binaryWordShiftValue_bounded

theorem binaryWordShiftRow_bounded_native :
    ∃ C e : ℕ,
      let budget (p : (Word × List Word) × List Word) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (binaryWordShiftRow p)) :=
  binaryWordShiftRow_bounded

end AdaptiveTape.NativeGood

#print axioms AdaptiveTape.NativeGood.binaryWordShiftValue_correct_native
#print axioms AdaptiveTape.NativeGood.binaryWordShiftRow_correct_native
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

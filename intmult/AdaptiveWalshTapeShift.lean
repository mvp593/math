/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeField
import AdaptivePredictorShifts

/-! Evaluate the exact finite-field predictor shift at one tape-supplied node. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open Polynomial OAI.Computability.NearSquareRoot

open private bitCoefficient binaryWordVector from AdaptiveWalshTapeField
open private binaryDigit_phrase from AdaptiveWalshTapeModulus

private theorem binaryWordPolynomial_reduced {g : (ZMod 2)[X]} (hg : g.Monic)
    (w : Word) (hw : w.length ≤ g.natDegree) :
    binaryWordPolynomial w %ₘ g = binaryWordPolynomial w := by
  apply (modByMonic_eq_self_iff hg).2
  rw [degree_eq_natDegree hg.ne_zero]
  exact (ofFn_degree_lt (fun i : Fin w.length => (binaryWordVector w)[i.val])).trans_le
    (WithBot.coe_le_coe.mpr hw)

theorem shiftFieldIndex_word {g : (ZMod 2)[X]} (hg : g.Monic)
    (u : Fin (2 ^ g.natDegree)) :
    (shiftFieldIndex hg).symm u = AdjoinRoot.mk g (binaryWordPolynomial (phrase g.natDegree u.val)) := by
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

/-- The zero-coordinate projection is the first bit of the Horner result. -/
def binaryWordShiftValue (p : (Word × Word) × List Word) : Bool :=
  Iter.pick false (binaryWordHorner p, ([] : Tally))

theorem binaryWordShiftValue_poly : Poly binaryWordShiftValue := by
  have hpick : Easy (fun w : Word => Iter.pick false (w, ([] : Tally))) := by
    have pack : Easy (fun w : Word => (w, ([] : Tally))) := by fun_prop
    exact pack.compose (Iter.facile false)
  exact binaryWordHorner_poly.compose hpick.poly

theorem binaryWordShiftValue_bounded :
    ∃ C e : ℕ,
      let budget (p : (Word × Word) × List Word) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (binaryWordShiftValue p)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := binaryWordShiftValue_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

private theorem foldr_horner_eq_sum {R : Type*} [CommSemiring R]
    {v : ℕ} (c : Fin v → R) (x : R) :
    (List.ofFn c).foldr (fun a y => a + x * y) 0 = ∑ i : Fin v, c i * x ^ i.val := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ac_rfl)

/-- The same command evaluates every coefficient vector in the field order
used by the predictor and at every node in its prescribed node order. -/
theorem binaryWordShiftValue_correct (k : ℕ) {v : ℕ} :
    let g := walshShiftModulus k
    let hg : g.Monic := (walshShiftModulus_spec k).1
    ∀ (hpos : 0 < g.natDegree) (hm : walshQueryCount k ≤ 2 ^ g.natDegree)
      (u : Fin v → Fin (2 ^ g.natDegree)) (j : Fin (walshQueryCount k)),
    letI : Fact (Irreducible g) := ⟨(walshShiftModulus_spec k).2.1⟩
    let q := binaryMonicWord (walshShiftDegree k) (walshShiftModulusWord k)
    let nodeWord := phrase g.natDegree j.val
    let coeffs := List.ofFn (fun i => phrase g.natDegree (u i).val)
    (bif binaryWordShiftValue ((q,nodeWord),coeffs) then (1 : ZMod 2) else 0) =
      predictorShift (shiftFieldProject hg ⟨0,hpos⟩) (shiftFieldNodes hg hm)
        (fun i => (shiftFieldIndex hg).symm (u i)) j := by
  intro g hg hpos hm u j
  dsimp only
  have hd : g.natDegree = walshShiftDegree k := (walshShiftModulus_spec k).2.2
  let q := binaryMonicWord (walshShiftDegree k) (walshShiftModulusWord k)
  let node := phrase g.natDegree j.val
  let coeffs := List.ofFn (fun i => phrase g.natDegree (u i).val)
  let w := binaryWordHorner ((q,node),coeffs)
  have hn : node.length = walshShiftDegree k := (phrase_length _ _).trans hd
  have hc : ∀ c ∈ coeffs, c.length = walshShiftDegree k := by
    intro c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact (phrase_length _ _).trans hd
  have hw : w.length ≤ g.natDegree :=
    (binaryWordHorner_length _ _ node coeffs hn).trans hd.symm |>.le
  have hproj : shiftFieldProject hg ⟨0,hpos⟩ (AdjoinRoot.mk g (binaryWordPolynomial w)) =
      bitCoefficient (Iter.pick false (w, ([] : Tally))) := by
    rw [shiftFieldProject_mk, binaryWordPolynomial_reduced hg w hw, binaryWordPolynomial_coeff]
    congr 1
    cases w <;> rfl
  have hhorner := walshShiftField_wordHorner k node coeffs hn hc
  change AdjoinRoot.mk g (binaryWordPolynomial w) = _ at hhorner
  change bitCoefficient (Iter.pick false (w, ([] : Tally))) = _
  rw [← hproj, hhorner]
  congr 1
  change _ = ∑ i : Fin v, (shiftFieldIndex hg).symm (u i) * (shiftFieldNodes hg hm j) ^ i.val
  simp only [coeffs, List.map_ofFn]
  rw [foldr_horner_eq_sum]
  simp only [shiftFieldNodes, shiftFieldIndex_word, Fin.val_castLE, node, Function.comp_apply]
  rfl

private abbrev ShiftRowState := (Word × List Word) × Word

private def binaryShiftRowStep (p : ShiftRowState × Word) : ShiftRowState :=
  (p.1.1, binaryWordShiftValue ((p.1.1.1,p.2),p.1.1.2) :: p.1.2)

private theorem binaryShiftRowFold_eq (nodes : List Word) (s : ShiftRowState) :
    nodes.foldl (fun s node => binaryShiftRowStep (s,node)) s =
      (s.1, (nodes.map (fun node => binaryWordShiftValue ((s.1.1,node),s.1.2))).reverse ++ s.2) := by
  induction nodes generalizing s with
  | nil => rfl
  | cons node nodes ih =>
    rw [List.foldl_cons, ih]
    simp [binaryShiftRowStep, List.reverse_cons, List.append_assoc]

/-- The modulus and one row of coefficients are shared across the nodes. -/
def binaryWordShiftRow (p : (Word × List Word) × List Word) : Word :=
  (p.2.reverse.foldl (fun s node => binaryShiftRowStep (s,node)) (p.1,[])).2

theorem binaryWordShiftRow_eq (q : Word) (coeffs nodes : List Word) :
    binaryWordShiftRow ((q,coeffs),nodes) =
      nodes.map (fun node => binaryWordShiftValue ((q,node),coeffs)) := by
  unfold binaryWordShiftRow
  rw [binaryShiftRowFold_eq]
  simp [List.map_reverse]

theorem binaryWordShiftRow_poly : Poly binaryWordShiftRow := by
  have select : Easy (fun p : ShiftRowState × Word => ((p.1.1.1,p.2),p.1.1.2)) := by fun_prop
  have read : Poly (fun p : ShiftRowState × Word => binaryWordShiftValue ((p.1.1.1,p.2),p.1.1.2)) :=
    select.poly.compose binaryWordShiftValue_poly
  have rest : Easy (fun p : ShiftRowState × Word => p.1.2) := by fun_prop
  have keep : Easy (fun p : ShiftRowState × Word => p.1.1) := by fun_prop
  have step : Poly binaryShiftRowStep := keep.poly.pair ((read.pair rest.poly).compose
    (show Easy (fun p : Bool × Word => p.1 :: p.2) by fun_prop).poly)
  have fold := Poly.fold_left step 2 1 (by
    intro s l pre
    have hlen := List.IsPrefix.length_le pre
    have hsize : s.1.length ≤ size s.1 := by have := costSum_le_length_size s.1; omega
    rw [binaryShiftRowFold_eq]
    simp only [size_prod, size_word, List.length_append, List.length_reverse, List.length_map, pow_one]
    omega)
  have prepare : Easy (fun p : (Word × List Word) × List Word => (p.2.reverse,(p.1,([] : Word)))) :=
    by fun_prop
  exact (prepare.poly.compose fold).sndCompose

theorem binaryWordShiftRow_bounded :
    ∃ C e : ℕ,
      let budget (p : (Word × List Word) × List Word) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (binaryWordShiftRow p)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := binaryWordShiftRow_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

/-- Feed the binary blocks from one compact predictor row to the shared command. -/
theorem binaryWordShiftRow_correct (k : ℕ) {v : ℕ} :
    let g := walshShiftModulus k
    let hg : g.Monic := (walshShiftModulus_spec k).1
    letI : Fact (Irreducible g) := ⟨(walshShiftModulus_spec k).2.1⟩
    ∀ (hpos : 0 < g.natDegree) (hm : walshQueryCount k ≤ 2 ^ g.natDegree)
      (r : Fin ((2 ^ g.natDegree) ^ v)),
      let q := binaryMonicWord (walshShiftDegree k) (walshShiftModulusWord k)
      let u := finFunctionFinEquiv.symm r
      let coeffs := List.ofFn (fun i : Fin v => phrase g.natDegree (u i).val)
      let nodes := List.ofFn (fun i : Fin (walshQueryCount k) => phrase g.natDegree i.val)
      binaryWordShiftRow ((q,coeffs),nodes) = List.ofFn (fun j =>
        predictorShift (shiftFieldProject hg ⟨0,hpos⟩) (shiftFieldNodes hg hm)
          (shiftFieldRowOrder hg v r) j == 1) := by
  intro g hg hpos hm r
  letI : Fact (Irreducible g) := ⟨(walshShiftModulus_spec k).2.1⟩
  dsimp only
  rw [binaryWordShiftRow_eq, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply]
  have h := binaryWordShiftValue_correct k hpos hm (finFunctionFinEquiv.symm r) j
  change (bif binaryWordShiftValue _ then (1 : ZMod 2) else 0) =
    predictorShift (shiftFieldProject hg ⟨0,hpos⟩) (shiftFieldNodes hg hm) (shiftFieldRowOrder hg v r) j at h
  rw [← h]
  cases binaryWordShiftValue _ <;> rfl

end AdaptiveTape

#print axioms AdaptiveTape.shiftFieldIndex_word
#print axioms AdaptiveTape.binaryWordShiftValue_bounded
#print axioms AdaptiveTape.binaryWordShiftValue_correct
#print axioms AdaptiveTape.binaryWordShiftRow_bounded
#print axioms AdaptiveTape.binaryWordShiftRow_correct
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

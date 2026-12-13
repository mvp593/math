/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeModulus

/-! Fixed tape arithmetic on the binary coefficient words used by the Walsh
shift field. Addition uses an aligned XOR and multiplication reduces a
schoolbook product using the verified monic remainder command. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open Polynomial OAI.Computability.NearSquareRoot

open private xorPrefix xorPrefix_easy xorPrefix_length xorPrefix_get
  modulusDegreeRuler modulusDegreeRuler_easy modulusDegreeRuler_length
  binaryWordOffsets binaryWordCancelFold_lengths
  from AdaptiveWalshTapeRemainder

open private binaryVectorPolynomial_coeff from AdaptiveWalshBinaryRemainder

private def bitCoefficient (b : Bool) : ZMod 2 := bif b then 1 else 0

private theorem bitCoefficient_xor (b c : Bool) :
    bitCoefficient (b ^^ c) = bitCoefficient b + bitCoefficient c := by decide +revert

private theorem bitCoefficient_encode (x : ZMod 2) : bitCoefficient (x == 1) = x := by
  decide +revert

private def binaryWordVector (w : Word) : Vector (ZMod 2) w.length :=
  Vector.ofFn fun i => bitCoefficient w[i.val]

def binaryWordPolynomial (w : Word) : (ZMod 2)[X] :=
  binaryVectorPolynomial (binaryWordVector w)

theorem binaryWordPolynomial_coeff (w : Word) (i : ℕ) :
    (binaryWordPolynomial w).coeff i = bitCoefficient (w[i]?.getD false) := by
  rw [binaryWordPolynomial, binaryVectorPolynomial_coeff]
  by_cases hi : i < w.length
  · rw [List.getElem?_eq_getElem hi]
    simp [binaryCoeff, binaryWordVector, hi]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    simp [binaryCoeff, hi, bitCoefficient]

private theorem binaryWordVector_encode (w : Word) : binaryCoefficientWord (binaryWordVector w) = w := by
  apply List.ext_getElem
  · simp
  · intro i hleft hright
    rw [binaryCoefficientWord_get]
    rw [binaryCoeff, dite_eq_left hright]
    simp only [binaryWordVector, Vector.getElem_ofFn]
    cases w[i] <;> rfl

theorem binaryWordPolynomial_encode {n : ℕ} (a : Vector (ZMod 2) n) :
    binaryWordPolynomial (binaryCoefficientWord a) = binaryVectorPolynomial a := by
  ext i
  rw [binaryWordPolynomial_coeff, binaryVectorPolynomial_coeff]
  by_cases hi : i < n
  · have hin : i < (binaryCoefficientWord a).length := by simpa using hi
    rw [List.getElem?_eq_getElem hin, Option.getD_some, binaryCoefficientWord_get,
      bitCoefficient_encode]
  · have hlarge : (binaryCoefficientWord a).length ≤ i := by simpa using Nat.le_of_not_lt hi
    rw [List.getElem?_eq_none hlarge, binaryCoeff, dite_eq_right hi]
    rfl

private theorem binaryWordPolynomial_zeroFill (w : Word) :
    binaryWordPolynomial (fill false (ruler w)) = 0 := by
  ext i
  rw [binaryWordPolynomial_coeff, fill_eq, List.getElem?_replicate, coeff_zero]
  split <;> rfl

private theorem binaryWordPolynomial_cons (b : Bool) (w : Word) :
    binaryWordPolynomial (b :: w) = C (bitCoefficient b) + binaryWordPolynomial w * X := by
  ext i
  cases i with
  | zero => simp [binaryWordPolynomial_coeff]
  | succ i => simp [binaryWordPolynomial_coeff, coeff_mul_X]

/-- Normalize addition to the width of the first word. -/
def binaryWordFieldAdd (p : Word × Word) : Word := xorPrefix p

@[fun_prop] theorem binaryWordFieldAdd_easy : Easy binaryWordFieldAdd := xorPrefix_easy

@[simp] theorem binaryWordFieldAdd_length (a b : Word) :
    (binaryWordFieldAdd (a,b)).length = a.length := xorPrefix_length a b

theorem binaryWordFieldAdd_polynomial (a b : Word) (hfit : b.length ≤ a.length) :
    binaryWordPolynomial (binaryWordFieldAdd (a,b)) =
      binaryWordPolynomial a + binaryWordPolynomial b := by
  ext i
  simp only [coeff_add, binaryWordPolynomial_coeff]
  by_cases hi : i < a.length
  · have hout : i < (binaryWordFieldAdd (a,b)).length := by simpa using hi
    rw [List.getElem?_eq_getElem hout, List.getElem?_eq_getElem hi]
    change bitCoefficient ((some ((xorPrefix (a,b))[i]'(by simpa [xorPrefix_length] using hi))).getD false) = _
    rw [Option.getD_some, xorPrefix_get a b i hi, Option.getD_some, bitCoefficient_xor]
  · have ha : a.length ≤ i := Nat.le_of_not_lt hi
    have hout : (binaryWordFieldAdd (a,b)).length ≤ i := by simpa using ha
    rw [List.getElem?_eq_none hout, List.getElem?_eq_none ha,
      List.getElem?_eq_none (hfit.trans ha)]
    rfl

private def binaryProductStep (p : (Word × Word) × Bool) : Word × Word :=
  (p.1.1, binaryWordFieldAdd (false :: p.1.2, bif p.2 then p.1.1 else []))

private theorem binaryProductStep_easy : Easy binaryProductStep := by
  have tag : Easy (fun p : (Word × Word) × Bool => (p.2,p.1.1)) := by fun_prop
  have select : Easy (fun p : (Word × Word) × Bool => bif p.2 then p.1.1 else []) :=
    tag.compose (Easy.ifst (Easy.const []) Easy.identity)
  unfold binaryProductStep
  fun_prop

private theorem binaryProductFold_lengths (l : Word) (a : Word × Word) :
    let b := l.foldl (fun s t => binaryProductStep (s,t)) a
    b.1 = a.1 ∧ b.2.length = a.2.length + l.length := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    obtain ⟨ha, hlen⟩ := ih (binaryProductStep (a,b))
    refine ⟨ha, ?_⟩
    refine hlen.trans ?_
    change (binaryWordFieldAdd (false :: a.2, bif b then a.1 else [])).length + l.length =
      a.2.length + (b :: l).length
    simp only [binaryWordFieldAdd_length, List.length_cons]
    omega

def binaryWordProduct (p : Word × Word) : Word :=
  (p.2.reverse.foldl (fun s t => binaryProductStep (s,t)) (p.1,fill false (ruler p.1))).2

theorem binaryWordProduct_length (a b : Word) : (binaryWordProduct (a,b)).length = a.length + b.length := by
  simpa [binaryWordProduct, fill_eq] using
    (binaryProductFold_lengths b.reverse (a,fill false (ruler a))).2

theorem binaryWordProduct_poly : Poly binaryWordProduct := by
  have fold := Poly.fold_left binaryProductStep_easy.poly 2 1 (by
    intro s l pre
    have h := binaryProductFold_lengths l s.2
    have hs := List.IsPrefix.length_le pre
    have hsize : s.1.length ≤ size s.1 := by have := costSum_le_length_size s.1; omega
    dsimp only at h
    simp only [size_prod, size_word, h.1, h.2, pow_one]
    omega)
  have prepare : Easy (fun p : Word × Word => (p.2.reverse,(p.1,fill false (ruler p.1)))) := by
    fun_prop
  exact (prepare.poly.compose fold).sndCompose

theorem binaryWordProduct_polynomial (a b : Word) :
    binaryWordPolynomial (binaryWordProduct (a,b)) = binaryWordPolynomial a * binaryWordPolynomial b := by
  induction b with
  | nil =>
    have empty : binaryWordPolynomial [] = 0 := by ext i; simp [binaryWordPolynomial_coeff, bitCoefficient]
    simpa only [binaryWordProduct, List.reverse_nil, List.foldl_nil, empty, mul_zero] using
      binaryWordPolynomial_zeroFill a
  | cons bit b ih =>
    let fold := b.reverse.foldl (fun s t => binaryProductStep (s,t)) (a,fill false (ruler a))
    have h := binaryProductFold_lengths b.reverse (a,fill false (ruler a))
    have hleft : fold.1 = a := h.1
    have hfit : a.length ≤ (false :: fold.2).length := by
      change a.length ≤ fold.2.length + 1
      rw [show fold.2.length = (fill false (ruler a)).length + b.reverse.length from h.2]
      simp only [fill_eq, List.length_replicate, ruler_length, List.length_reverse]
      omega
    have hpoly : binaryWordPolynomial fold.2 = binaryWordPolynomial a * binaryWordPolynomial b := ih
    change binaryWordPolynomial
      (((bit :: b).reverse.foldl (fun s t => binaryProductStep (s,t)) (a,fill false (ruler a))).2) = _
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change binaryWordPolynomial (binaryWordFieldAdd (false :: fold.2, bif bit then fold.1 else [])) = _
    rw [hleft, binaryWordFieldAdd_polynomial _ _ (by cases bit <;> simp_all),
      binaryWordPolynomial_cons, hpoly, binaryWordPolynomial_cons]
    cases bit
    · have empty : binaryWordPolynomial [] = 0 := by ext i; simp [binaryWordPolynomial_coeff, bitCoefficient]
      simp [bitCoefficient, empty, mul_assoc]
    · simp [bitCoefficient, mul_add, add_comm, mul_assoc]

theorem binaryWordRemainder_length (q a : Word) : (binaryWordRemainder (q,a)).length = a.length :=
  (binaryWordCancelFold_lengths (q,a) (binaryWordOffsets (q,a))).2

theorem binaryWordRemainder_polynomial_of_monic {d : ℕ} (q : Vector (ZMod 2) (d + 1))
    (hq : q[d] = 1) (w : Word) :
    binaryWordPolynomial (binaryWordRemainder (binaryCoefficientWord q,w)) =
      binaryWordPolynomial w %ₘ binaryVectorPolynomial q := by
  have h:= binaryMonicRemainder_polynomial q hq (binaryWordVector w)
  rw [← binaryWordPolynomial_encode, ← binaryWordRemainder_encode, binaryWordVector_encode] at h
  exact h

private theorem binaryWordPolynomial_take (w : Word) (d : ℕ)
    (hz : ∀ i, d ≤ i → (binaryWordPolynomial w).coeff i = 0) :
    binaryWordPolynomial (w.take d) = binaryWordPolynomial w := by
  ext i
  rw [binaryWordPolynomial_coeff, List.getElem?_take]
  by_cases hi : i < d
  · simp [hi, binaryWordPolynomial_coeff]
  · rw [ite_eq_right hi, hz i (Nat.le_of_not_lt hi)]
    rfl

/-- Compute the product of two field words and retain the unique reduced
coefficient word. The modulus, operands, and word width are runtime data. -/
def binaryWordFieldMul (p : Word × (Word × Word)) : Word :=
  (cutLists (modulusDegreeRuler p.1, binaryWordRemainder (p.1,binaryWordProduct p.2))).1

theorem binaryWordFieldMul_poly : Poly binaryWordFieldMul := by
  have pair : Poly (fun p : Word × (Word × Word) => (p.1,binaryWordProduct p.2)) :=
    Poly.fstCompose Poly.identity |>.pair (Poly.identity.sndCompose.compose binaryWordProduct_poly)
  have cut : Easy (fun p : Tally × Word => (cutLists p).1) :=
    (easy_cut (show Easy (fun p : Tally × Word => p) by fun_prop)).fstCompose
  have width : Poly (fun p : Word × (Word × Word) => modulusDegreeRuler p.1) :=
    (show Easy (fun p : Word × (Word × Word) => p.1) by fun_prop).poly.compose modulusDegreeRuler_easy.poly
  exact (width.pair (pair.compose binaryWordRemainder_poly)).compose cut.poly

theorem binaryWordFieldMul_bounded :
    ∃ C e : ℕ,
      let budget (p : Word × (Word × Word)) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (binaryWordFieldMul p)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := binaryWordFieldMul_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

theorem binaryMonicWord_length (d : ℕ) (w : Fin (2 ^ d)) :
    (binaryMonicWord d w).length = d + 1 := binaryCoefficientWord_length _

theorem binaryWordFieldMul_length (d : ℕ) (w : Fin (2 ^ d)) (a b : Word)
    (ha : a.length = d) : (binaryWordFieldMul (binaryMonicWord d w,(a,b))).length = d := by
  simp [binaryWordFieldMul, cutLists, modulusDegreeRuler_length, binaryWordRemainder_length,
    binaryWordProduct_length, binaryMonicWord_length, ha]

theorem binaryWordFieldMul_polynomial (d : ℕ) (w : Fin (2 ^ d)) (a b : Word) :
    binaryWordPolynomial (binaryWordFieldMul (binaryMonicWord d w,(a,b))) =
      (binaryWordPolynomial a * binaryWordPolynomial b) %ₘ
        binaryMonicPolynomial d ((KernelComputableAddress.packSig d).symm w) := by
  let q := binaryModulusCoefficients d w
  let lower := (KernelComputableAddress.packSig d).symm w
  let g := binaryMonicPolynomial d lower
  have hg : g.Monic := binaryMonicPolynomial_monic d lower
  have hd : g.natDegree = d := binaryMonicPolynomial_natDegree d lower
  let r := binaryWordRemainder (binaryCoefficientWord q,binaryWordProduct (a,b))
  have hr : binaryWordPolynomial r = (binaryWordPolynomial a * binaryWordPolynomial b) %ₘ g := by
    change binaryWordPolynomial (binaryWordRemainder (binaryCoefficientWord q,binaryWordProduct (a,b))) = _
    rw [binaryWordRemainder_polynomial_of_monic q (binaryModulusCoefficients_leading d w),
      binaryWordProduct_polynomial, binaryModulusCoefficients_polynomial]
  have hz (i : ℕ) (hi : d ≤ i) : (binaryWordPolynomial r).coeff i = 0 := by
    have hdegree := degree_modByMonic_lt (binaryWordPolynomial a * binaryWordPolynomial b) hg
    rw [degree_eq_natDegree hg.ne_zero, hd, ← hr] at hdegree
    exact (degree_lt_iff_coeff_zero _ d).1 hdegree i hi
  unfold binaryWordFieldMul
  simp only [cutLists, modulusDegreeRuler_length, binaryMonicWord_length, Nat.add_sub_cancel]
  exact (binaryWordPolynomial_take r d hz).trans hr

/-- The generated modulus word computes multiplication in its precise
quotient field used by the Walsh shift evaluator. -/
theorem walshShiftField_wordMul (k : ℕ) (a b : Word) :
    let q := binaryMonicWord (walshShiftDegree k) (walshShiftModulusWord k)
    let g := walshShiftModulus k
    AdjoinRoot.mk g (binaryWordPolynomial (binaryWordFieldMul (q,(a,b)))) =
      AdjoinRoot.mk g (binaryWordPolynomial a) * AdjoinRoot.mk g (binaryWordPolynomial b) := by
  intro q g
  have hg : g.Monic := (walshShiftModulus_spec k).1
  have h := binaryWordFieldMul_polynomial (walshShiftDegree k) (walshShiftModulusWord k) a b
  change binaryWordPolynomial (binaryWordFieldMul (q,(a,b))) = _ %ₘ g at h
  rw [h, ← AdjoinRoot.modByMonicHom_mk hg, AdjoinRoot.mk_leftInverse hg, map_mul]

private theorem binaryWordFieldMul_length_le (p : Word × (Word × Word)) :
    (binaryWordFieldMul p).length ≤ p.1.length := by
  simp only [binaryWordFieldMul, cutLists, List.length_take, modulusDegreeRuler_length]
  exact (Nat.min_le_left ..).trans (Nat.sub_le ..)

private abbrev HornerState := (Word × Word) × Word

private def binaryHornerStep (p : HornerState × Word) : HornerState :=
  (p.1.1, binaryWordFieldAdd (binaryWordFieldMul (p.1.1.1,(p.1.1.2,p.1.2)),p.2))

private theorem binaryHornerStep_poly : Poly binaryHornerStep := by
  have input : Poly (fun p : HornerState × Word => (p.1.1.1,(p.1.1.2,p.1.2))) := by fun_prop
  have coefficient : Poly (fun p : HornerState × Word => p.2) := by fun_prop
  have keep : Poly (fun p : HornerState × Word => p.1.1) := by fun_prop
  exact keep.pair (((input.compose binaryWordFieldMul_poly).pair coefficient).compose binaryWordFieldAdd_easy.poly)

private theorem binaryHornerStep_bound (p : HornerState × Word) :
    (binaryHornerStep p).2.length ≤ p.1.1.1.length := by
  unfold binaryHornerStep
  rw [binaryWordFieldAdd_length]
  exact binaryWordFieldMul_length_le _

private theorem binaryHornerFold_bounds (l : List Word) (x : HornerState) :
    let y := l.foldl (fun s c => binaryHornerStep (s,c)) x
    y.1 = x.1 ∧ y.2.length ≤ max x.2.length x.1.1.length := by
  induction l generalizing x with
  | nil => exact ⟨rfl, le_max_left ..⟩
  | cons c l ih =>
    have h := ih (binaryHornerStep (x,c))
    refine ⟨h.1, h.2.trans ?_⟩
    exact max_le (le_trans (binaryHornerStep_bound _) (le_max_right ..)) (le_max_right ..)

/-- Evaluate a little-endian coefficient list at one binary field node.
The pair of modulus and node is kept across all Horner passes. -/
def binaryWordHorner (p : (Word × Word) × List Word) : Word :=
  (p.2.reverse.foldl (fun s c => binaryHornerStep (s,c))
    (p.1,fill false (modulusDegreeRuler p.1.1))).2

theorem binaryWordHorner_poly : Poly binaryWordHorner := by
  have prepare : Easy (fun p : (Word × Word) × List Word =>
      (p.2.reverse, (p.1, fill false (modulusDegreeRuler p.1.1)))) := by fun_prop
  have fold := Poly.fold_left binaryHornerStep_poly 2 1 (by
    intro s l _
    have h := binaryHornerFold_bounds l s.2
    dsimp only at h
    simp only [size_prod, h.1, size_word, pow_one]
    have hlen := h.2.trans (max_le (Nat.le_add_right ..) (Nat.le_add_left ..))
    omega)
  exact (prepare.poly.compose fold).sndCompose

theorem binaryWordHorner_bounded :
    ∃ C e : ℕ,
      let budget (p : (Word × Word) × List Word) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (binaryWordHorner p)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := binaryWordHorner_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

theorem binaryWordHorner_length (d : ℕ) (u : Fin (2 ^ d)) (node : Word) (coeffs : List Word)
    (hn : node.length = d) : (binaryWordHorner ((binaryMonicWord d u,node),coeffs)).length = d := by
  let q := binaryMonicWord d u
  let init : HornerState := ((q,node),fill false (modulusDegreeRuler q))
  have hfold (l : List Word) : (l.foldl (fun s c => binaryHornerStep (s,c)) init).1 = (q,node) :=
    (binaryHornerFold_bounds l init).1
  change (coeffs.reverse.foldl (fun s c => binaryHornerStep (s,c)) init).2.length = d
  cases coeffs with
  | nil => simp [init, q, modulusDegreeRuler_length, binaryMonicWord_length, fill_eq]
  | cons c l =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    let s := l.reverse.foldl (fun s c => binaryHornerStep (s,c)) init
    change (binaryWordFieldAdd (binaryWordFieldMul (s.1.1,(s.1.2,s.2)),c)).length = d
    have hkeep : s.1 = (q,node) := hfold l.reverse
    rw [binaryWordFieldAdd_length, hkeep]
    exact binaryWordFieldMul_length d u _ _ hn

theorem walshShiftField_wordHorner (k : ℕ) (node : Word) (coeffs : List Word)
    (hn : node.length = walshShiftDegree k)
    (hc : ∀ c ∈ coeffs, c.length = walshShiftDegree k) :
    let d := walshShiftDegree k
    let q := binaryMonicWord d (walshShiftModulusWord k)
    let g := walshShiftModulus k
    let x := AdjoinRoot.mk g (binaryWordPolynomial node)
    AdjoinRoot.mk g (binaryWordPolynomial (binaryWordHorner ((q,node),coeffs))) =
      (coeffs.map (AdjoinRoot.mk g ∘ binaryWordPolynomial)).foldr (fun c y => c + x * y) 0 := by
  intro d q g x
  let init : HornerState := ((q,node),fill false (modulusDegreeRuler q))
  have zeroInit : binaryWordPolynomial init.2 = 0 := by
    ext i
    rw [binaryWordPolynomial_coeff, show init.2 = fill false (modulusDegreeRuler q) from rfl,
      fill_eq, List.getElem?_replicate, coeff_zero]
    split <;> rfl
  induction coeffs with
  | nil =>
    change AdjoinRoot.mk g (binaryWordPolynomial init.2) = 0
    rw [zeroInit, map_zero]
  | cons c l ih =>
    let s := l.reverse.foldl (fun s c => binaryHornerStep (s,c)) init
    have hkeep : s.1 = (q,node) := (binaryHornerFold_bounds l.reverse init).1
    have use := ih (fun c h => hc c (List.mem_cons_of_mem _ h))
    have hfit : c.length ≤ (binaryWordFieldMul (q,(node,s.2))).length := by
      rw [binaryWordFieldMul_length d (walshShiftModulusWord k) _ _ hn]
      exact (hc c List.mem_cons_self).le
    change AdjoinRoot.mk g (binaryWordPolynomial (binaryWordHorner ((q,node),c :: l))) = _
    unfold binaryWordHorner
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change AdjoinRoot.mk g (binaryWordPolynomial
      (binaryWordFieldAdd (binaryWordFieldMul (s.1.1,(s.1.2,s.2)),c))) = _
    rw [hkeep, binaryWordFieldAdd_polynomial _ _ hfit, map_add]
    have mul := walshShiftField_wordMul k node s.2
    change AdjoinRoot.mk g (binaryWordPolynomial (binaryWordFieldMul (q,(node,s.2)))) =
      x * AdjoinRoot.mk g (binaryWordPolynomial s.2) at mul
    rw [mul]
    change _ = AdjoinRoot.mk g (binaryWordPolynomial c) +
      x * (l.map (AdjoinRoot.mk g ∘ binaryWordPolynomial)).foldr (fun c y => c + x * y) 0
    change AdjoinRoot.mk g (binaryWordPolynomial s.2) = _ at use
    rw [use, add_comm]

end AdaptiveTape

#print axioms AdaptiveTape.binaryWordProduct_poly
#print axioms AdaptiveTape.binaryWordProduct_polynomial
#print axioms AdaptiveTape.binaryWordFieldMul_bounded
#print axioms AdaptiveTape.walshShiftField_wordMul
#print axioms AdaptiveTape.binaryWordHorner_bounded
#print axioms AdaptiveTape.walshShiftField_wordHorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

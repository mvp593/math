/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveHermiteTapeMatrix

/-! Transpose a rectangular fraction bank by consuming one column at a
time. The explicit column ruler also handles matrices with no rows. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
open Matrix

abbrev HermiteBank := List (List HermiteFraction)

private def columnHeads (rows : HermiteBank) : List HermiteFraction :=
  rows.map (fun row => row.headD hermiteFractionZero)

private def columnTails (rows : HermiteBank) : HermiteBank := rows.map List.tail

private def takeColumn (p : (HermiteBank × HermiteBank) × Unit) : HermiteBank × HermiteBank :=
  (columnTails p.1.1,columnHeads p.1.1 :: p.1.2)

private theorem takeColumn_poly : Poly takeColumn := by
  have pop : Easy (List.tail : List HermiteFraction → List HermiteFraction) := by
    suffices h : (List.tail : List HermiteFraction → List HermiteFraction) =
        (fun l => List.casesOn l [] (fun _ tail => tail)) from h ▸
          Easy.listCase ([] : List HermiteFraction)
            (Easy.snd : Easy (fun p : HermiteFraction × List HermiteFraction => p.2))
    funext l
    cases l <;> rfl
  have heads : Poly columnHeads := Poly.maps _ (Iter.leader hermiteFractionZero).poly
  have tails : Poly columnTails := Poly.maps _ pop.poly
  have cons : Easy (fun p : List HermiteFraction × HermiteBank => p.1 :: p.2) := by fun_prop
  exact (Easy.fst.compose Easy.fst).poly.compose tails |>.pair
    ((((Easy.fst.compose Easy.fst).poly.compose heads).pair
      (Easy.fst.compose Easy.snd).poly).compose cons.poly)

private theorem columnTails_size (rows : HermiteBank) : size (columnTails rows) ≤ size rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have ht : size row.tail ≤ size row := by cases row <;> simp only [List.tail, size_cons] <;> omega
    change size (row.tail :: columnTails rows) ≤ size (row :: rows)
    simp only [size_cons]
    omega

private def columnSizeFactor : ℕ := size hermiteFractionZero + 2

private theorem columnHeads_size (rows : HermiteBank) :
    size (columnHeads rows) ≤ columnSizeFactor * size rows := by
  induction rows with
  | nil =>
    have h : 1 ≤ columnSizeFactor := by unfold columnSizeFactor; omega
    simpa [columnHeads] using h
  | cons row rows ih =>
    have hh : size (row.headD hermiteFractionZero) ≤ size row + size hermiteFractionZero := by
      cases row <;> simp only [List.headD, size_cons] <;> omega
    have hc : size row ≤ columnSizeFactor * size row :=
      Nat.le_mul_of_pos_left _ (by unfold columnSizeFactor; omega)
    change size (row.headD hermiteFractionZero :: columnHeads rows) ≤
      columnSizeFactor * size (row :: rows)
    simp only [size_cons, Nat.mul_add, Nat.mul_one]
    unfold columnSizeFactor at *
    omega

private def collectColumns (ticks : Tally) (s : HermiteBank × HermiteBank) :=
  ticks.foldl (fun s tick => takeColumn (s,tick)) s

private theorem collectColumns_size (ticks : Tally) (s : HermiteBank × HermiteBank) :
    size (collectColumns ticks s).1 ≤ size s.1 ∧
      size (collectColumns ticks s).2 ≤
        size s.2 + ticks.length * (columnSizeFactor * size s.1 + 1) := by
  induction ticks generalizing s with
  | nil => simp [collectColumns]
  | cons tick ticks ih =>
    obtain ⟨ht, hc⟩ := ih (takeColumn (s,tick))
    have ht' := columnTails_size s.1
    have hh := columnHeads_size s.1
    have hstep : size (takeColumn (s,tick)).1 ≤ size s.1 := ht'
    have hm := Nat.mul_le_mul_left ticks.length
      (Nat.add_le_add_right (Nat.mul_le_mul_left columnSizeFactor hstep) 1)
    refine ⟨ht.trans hstep, ?_⟩
    change size (collectColumns ticks (takeColumn (s,tick))).2 ≤ _
    simp only [takeColumn, size_cons] at hc ⊢
    simp only [takeColumn] at hm
    rw [List.length_cons, Nat.succ_mul]
    omega

def hermiteTranspose (p : Tally × HermiteBank) : HermiteBank :=
  (collectColumns p.1 (p.2,[])).2.reverse

theorem hermiteTranspose_poly : Poly hermiteTranspose := by
  have prep : Easy (fun p : Tally × HermiteBank => (p.1,p.2,([] : HermiteBank))) := by fun_prop
  have scan := Poly.fold_left takeColumn_poly (columnSizeFactor + 2) 2 (by
    intro s l hp
    let cap := size s + 1
    have hs : size s = size s.1 + size s.2 + 1 := size_prod _
    have hq : size s.2 = size s.2.1 + size s.2.2 + 1 := size_prod _
    have hlen : l.length ≤ cap := by
      have h := hp.length_le
      have ht := size_tally s.1
      change l.length ≤ size s + 1
      omega
    have hbank : size s.2.1 ≤ cap := by change _ ≤ size s + 1; omega
    have hstate : size s.2 ≤ cap := by change _ ≤ size s + 1; omega
    have hpos : 0 < cap := by change 0 < size s + 1; omega
    have hsquare : cap ≤ cap * cap := Nat.le_mul_of_pos_left cap hpos
    have hcol : columnSizeFactor * size s.2.1 + 1 ≤ (columnSizeFactor + 1) * cap := by
      have h := Nat.mul_le_mul_left columnSizeFactor hbank
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hmul := Nat.mul_le_mul hlen hcol
    obtain ⟨hr,ho⟩ := collectColumns_size l s.2
    change size (collectColumns l s.2) ≤ (columnSizeFactor + 2) * cap ^ 2
    rw [size_prod, pow_two, Nat.add_mul]
    rw [← Nat.mul_assoc, Nat.mul_comm cap (columnSizeFactor + 1), Nat.mul_assoc,
      Nat.add_mul, Nat.one_mul] at hmul
    omega)
  exact (prep.poly.compose scan).compose (Easy.snd.compose Easy.reverse).poly

private theorem collectColumns_ofFn {r n : ℕ} (A : Fin r → Fin n → HermiteFraction)
    (out : HermiteBank) :
    (collectColumns (tally n) (List.ofFn (fun i => List.ofFn (A i)),out)).2.reverse =
      out.reverse ++ List.ofFn (fun j => List.ofFn (fun i => A i j)) := by
  induction n generalizing out with
  | zero => simp [collectColumns, tally]
  | succ n ih =>
    have hheads : columnHeads (List.ofFn (fun i => List.ofFn (A i))) =
        List.ofFn (fun i => A i 0) := by
      simp only [columnHeads, List.map_ofFn, Function.comp_def]
      congr 1
      funext i
      rw [List.ofFn_succ]
      rfl
    have htails : columnTails (List.ofFn (fun i => List.ofFn (A i))) =
        List.ofFn (fun i => List.ofFn (fun j => A i j.succ)) := by
      simp only [columnTails, List.map_ofFn, Function.comp_def]
      congr 1
      funext i
      rw [List.ofFn_succ]
      rfl
    rw [tally_succ, show collectColumns (() :: tally n)
        (List.ofFn (fun i => List.ofFn (A i)),out) =
          collectColumns (tally n) (takeColumn ((List.ofFn (fun i => List.ofFn (A i)),out),()))
        from rfl]
    simp only [takeColumn]
    rw [hheads, htails, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [List.ofFn_succ]

theorem hermiteTranspose_ofFn {r n : ℕ} (A : Fin r → Fin n → HermiteFraction) :
    hermiteTranspose (tally n,List.ofFn (fun i => List.ofFn (A i))) =
      List.ofFn (fun j => List.ofFn (fun i => A i j)) := by
  simpa only [hermiteTranspose,List.reverse_nil,List.nil_append] using collectColumns_ofFn A []

abbrev HermiteTransposeInput := (Tally × List HermiteFraction) × HermiteBank

def hermiteRestrictedTransposeApply (p : HermiteTransposeInput) : List HermiteFraction :=
  let ticks := ruler p.1.2
  let core := hermiteMatrixMulVec (p.1.2,hermiteTranspose (ticks,p.2))
  core ++ (cutLists (ticks,p.1.1)).2.map (fun _ => hermiteFractionZero)

theorem hermiteRestrictedTransposeApply_poly : Poly hermiteRestrictedTransposeApply := by
  have args : Easy (fun p : HermiteTransposeInput => (ruler p.1.2,p.2)) := by fun_prop
  have vec : Easy (fun p : HermiteTransposeInput => p.1.2) := by fun_prop
  have lists : Easy (fun p : HermiteTransposeInput => (ruler p.1.2,p.1.1)) := by fun_prop
  have zeros : Easy (fun l : Tally => l.map (fun _ => hermiteFractionZero)) := by fun_prop
  have head := (vec.poly.pair (args.poly.compose hermiteTranspose_poly)).compose hermiteMatrixMulVec_poly
  have tail := ((easy_cut lists).compose Easy.snd).compose zeros
  exact (head.pair tail.poly).compose Easy.append.poly

/-- Apply the adjoint of the restricted solve to the compact residual and
return all check coordinates, including the zero suffix. -/
theorem hermiteRestrictedTransposeApply_correct {j s : ℕ} (node : Fin j → ℤ)
    (hfit : j ≤ s) (A : Fin j → Fin j → HermiteFraction) (y : Fin j → HermiteFraction)
    (hvalid : ∀ i t, hermiteFractionValid (A i t)) (hy : ∀ i, hermiteFractionValid (y i))
    (hdecode : ∀ i t, hermiteFractionValue (A i t) =
      lagrangeCheckDecode (fun h => (node h : ℚ)) hfit i (t.castLE hfit)) :
    let out := hermiteRestrictedTransposeApply
      ((tally s,List.ofFn y),List.ofFn (fun i => List.ofFn (A i)))
    (∀ q ∈ out, hermiteFractionValid q) ∧
      out.map hermiteFractionValue =
        List.ofFn ((lagrangeCheckDecode (fun h => (node h : ℚ)) hfit)ᵀ *ᵥ
          fun t => hermiteFractionValue (y t)) := by
  let outBank := hermiteMatrixMulVec
    (List.ofFn y,List.ofFn (fun t => List.ofFn (fun i => A i t)))
  let out := hermiteRestrictedTransposeApply ((tally s,List.ofFn y),List.ofFn (fun i => List.ofFn (A i)))
  change (∀ q ∈ out, hermiteFractionValid q) ∧ out.map hermiteFractionValue = _
  have ticks : ruler (List.ofFn y) = tally j := by
    rw [ruler,List.map_const',List.length_ofFn]
    rfl
  have hout : out = outBank ++ List.replicate (s-j) hermiteFractionZero := by
    change hermiteMatrixMulVec (List.ofFn y,
        hermiteTranspose (ruler (List.ofFn y),List.ofFn (fun i => List.ofFn (A i)))) ++
      (cutLists (ruler (List.ofFn y),tally s)).2.map (fun _ => hermiteFractionZero) = _
    rw [ticks, hermiteTranspose_ofFn]
    simp [outBank, cutLists, List.map_const']
  obtain ⟨hv,hval⟩ := hermiteMatrixMulVec_correct (fun t i => A i t) y (fun t i => hvalid i t) hy
  have hzero : hermiteFractionValid hermiteFractionZero := by change 0 < 1; decide
  have vzero : hermiteFractionValue hermiteFractionZero = 0 := by
    simp [hermiteFractionValue, hermiteFractionZero, Grid.whole, Grid.tag, Bits.value]
  let L := lagrangeCheckDecode (fun h => (node h : ℚ)) hfit
  let answer (t : Fin s) := (Lᵀ *ᵥ fun i => hermiteFractionValue (y i)) t
  have hfront : outBank.map hermiteFractionValue =
      List.ofFn (fun t : Fin j => answer (t.castLE hfit)) := by
    rw [hval]
    congr 1
    funext t
    simp only [answer, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.transpose_apply, hdecode, L]
  have htail (t : Fin s) (ht : j ≤ t.val) : answer t = 0 := by
    change (∑ i : Fin j, L i t * hermiteFractionValue (y i)) = 0
    apply Finset.sum_eq_zero
    intro i _
    change lagrangeCheckDecode (fun h => (node h : ℚ)) hfit i t * hermiteFractionValue (y i) = 0
    rw [hermiteDecodeCoefficient_zero node hfit i t ht, zero_mul]
  rw [hout]
  constructor
  · intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact hv q h
    · obtain rfl := List.eq_of_mem_replicate h
      exact hzero
  · rw [List.map_append, hfront, List.map_replicate, vzero]
    apply List.ext_getElem
    · simp
      omega
    · intro t ht hs
      by_cases hp : t < j
      · rw [List.getElem_append_left (by simpa using hp), List.getElem_ofFn, List.getElem_ofFn]
        rfl
      · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt hp),
          List.getElem_replicate, List.getElem_ofFn]
        exact (htail _ (Nat.le_of_not_gt hp)).symm

#print axioms hermiteTranspose_poly
#print axioms hermiteTranspose_ofFn
#print axioms hermiteRestrictedTransposeApply_poly
#print axioms hermiteRestrictedTransposeApply_correct

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

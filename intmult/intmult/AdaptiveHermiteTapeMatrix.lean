/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveHermiteTapeArithmetic
import AdaptiveHermiteIntegerBasis

/-! Matrix-vector multiplication with compact encoded rational coefficients.
Rows are consumed in order and the same input vector is used on each row. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open Matrix

def hermiteMatrixRow (p : List HermiteFraction × List HermiteFraction) : HermiteFraction :=
  hermiteFractionDot (zipSafe hermiteFractionZero hermiteFractionZero p)

theorem hermiteMatrixRow_poly : Poly hermiteMatrixRow :=
  (Easy.zipSafe hermiteFractionZero hermiteFractionZero).poly.compose hermiteFractionDot_poly

def hermiteMatrixMulVec (p : List HermiteFraction × List (List HermiteFraction)) :
    List HermiteFraction :=
  polyPush hermiteMatrixRow p

theorem hermiteMatrixMulVec_poly : Poly hermiteMatrixMulVec :=
  Poly.push [] [] hermiteMatrixRow_poly

private theorem hermiteMatrixRow_pairs {n : ℕ} (x a : Fin n → HermiteFraction) :
    zipSafe hermiteFractionZero hermiteFractionZero (List.ofFn x,List.ofFn a) =
      List.ofFn (fun j => (x j,a j)) ++
        List.replicate n (hermiteFractionZero,hermiteFractionZero) := by
  unfold zipSafe
  rw [List.zip_append (by simp : (List.ofFn x).length = (List.ofFn a).length)]
  simp only [List.length_ofFn, List.zip_replicate']
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp [List.getElem_zip]

theorem hermiteMatrixRow_correct {n : ℕ} (x a : Fin n → HermiteFraction)
    (hx : ∀ j, hermiteFractionValid (x j)) (ha : ∀ j, hermiteFractionValid (a j)) :
    hermiteFractionValid (hermiteMatrixRow (List.ofFn x,List.ofFn a)) ∧
      hermiteFractionValue (hermiteMatrixRow (List.ofFn x,List.ofFn a)) =
        ∑ j, hermiteFractionValue (a j) * hermiteFractionValue (x j) := by
  unfold hermiteMatrixRow
  rw [hermiteMatrixRow_pairs]
  have hzero : hermiteFractionValid hermiteFractionZero := by change 0 < 1; decide
  have vzero : hermiteFractionValue hermiteFractionZero = 0 := by
    simp [hermiteFractionValue, hermiteFractionZero, Grid.whole, Grid.tag, Bits.value]
  obtain ⟨hv, hval⟩ := hermiteFractionDot_correct
    (List.ofFn (fun j => (x j,a j)) ++
      List.replicate n (hermiteFractionZero,hermiteFractionZero)) (by
      intro p hp
      rcases List.mem_append.mp hp with h | h
      · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
        exact ⟨hx j,ha j⟩
      · obtain rfl := List.eq_of_mem_replicate h
        exact ⟨hzero,hzero⟩)
  refine ⟨hv, ?_⟩
  rw [hval, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn]
  simp only [List.map_replicate, vzero, zero_mul, List.sum_replicate, nsmul_zero, add_zero]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

/-- Read only the check prefix covered by an encoded restricted inverse row. -/
def hermiteRestrictedCheckRow (p : List HermiteFraction × List HermiteFraction) :
    HermiteFraction :=
  let limit := p.2.map (fun _ => ())
  hermiteMatrixRow ((cutLists (limit,p.1)).1,p.2)

theorem hermiteRestrictedCheckRow_poly : Poly hermiteRestrictedCheckRow := by
  have header : Easy (fun p : List HermiteFraction × List HermiteFraction =>
      (p.2.map (fun _ => ()),p.1)) := by fun_prop
  have prefixScan := easy_cut header
  exact ((prefixScan.compose Easy.fst).pair Easy.snd).poly.compose hermiteMatrixRow_poly

theorem hermiteRestrictedCheckRow_correct {j s : ℕ} (node : Fin j → ℤ)
    (hfit : j ≤ s) (i : Fin j) (x : Fin s → HermiteFraction) (weights : List HermiteFraction)
    (hx : ∀ t, hermiteFractionValid (x t))
    (hw : ∀ q ∈ weights, hermiteFractionValid q)
    (hdecode : weights.map hermiteFractionValue =
      List.ofFn (fun t : Fin j => lagrangeCheckDecode (fun h => (node h : ℚ)) hfit i (t.castLE hfit))) :
    let out := hermiteRestrictedCheckRow (List.ofFn x,weights)
    hermiteFractionValid out ∧ hermiteFractionValue out =
      (lagrangeCheckDecode (fun h => (node h : ℚ)) hfit *ᵥ fun t => hermiteFractionValue (x t)) i := by
  have hn : weights.length = j := by simpa using congrArg List.length hdecode
  let a (t : Fin j) := weights[t.val]'(by rw [hn]; exact t.isLt)
  have hweights : List.ofFn a = weights := by
    apply List.ext_getElem
    · simp [hn]
    · intro k hk hk'
      simp [a]
  have hav : ∀ t, hermiteFractionValid (a t) := by
    intro t
    apply hw
    rw [← hweights]
    exact List.mem_ofFn.mpr ⟨t,rfl⟩
  have ha : (hermiteFractionValue ∘ a) =
      (fun t : Fin j => lagrangeCheckDecode (fun h => (node h : ℚ)) hfit i (t.castLE hfit)) := by
    apply List.ofFn_injective
    rw [← List.map_ofFn, hweights]
    exact hdecode
  let front (t : Fin j) := x (t.castLE hfit)
  have hfront : (List.ofFn x).take j = List.ofFn front := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hfit]
    · intro k hk hk'
      simp [front]
  have hout : hermiteRestrictedCheckRow (List.ofFn x,weights) =
      hermiteMatrixRow (List.ofFn front,List.ofFn a) := by
    simp [hermiteRestrictedCheckRow, cutLists, hn, hfront, hweights]
  obtain ⟨hvalid,hval⟩ := hermiteMatrixRow_correct front a (fun _ => hx _) hav
  change hermiteFractionValid (hermiteRestrictedCheckRow (List.ofFn x,weights)) ∧ _
  rw [hout]
  refine ⟨hvalid, ?_⟩
  let L := lagrangeCheckDecode (fun h => (node h : ℚ)) hfit
  let f (t : Fin s) := L i t * hermiteFractionValue (x t)
  change _ = ∑ t, f t
  rw [hval]
  calc
    _ = ∑ t : Fin j, f (t.castLE hfit) := Finset.sum_congr rfl (fun t _ => by
      rw [show hermiteFractionValue (a t) = L i (t.castLE hfit) from congrFun ha t])
    _ = ∑ t ∈ Finset.univ.map (Fin.castLEEmb hfit), f t := by rw [Finset.sum_map]; rfl
    _ = ∑ t, f t := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ ht
      have hj : j ≤ t.val := by
        by_contra! h
        exact ht (Finset.mem_map.mpr ⟨⟨t.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩)
      change lagrangeCheckDecode (fun h => (node h : ℚ)) hfit i t * _ = 0
      rw [hermiteDecodeCoefficient_zero node hfit i t hj, zero_mul]

/-- Decode the two ordered banks as a rational matrix and vector. -/
theorem hermiteMatrixMulVec_correct {r n : ℕ} (A : Fin r → Fin n → HermiteFraction)
    (x : Fin n → HermiteFraction)
    (hA : ∀ i j, hermiteFractionValid (A i j)) (hx : ∀ j, hermiteFractionValid (x j)) :
    let rows := hermiteMatrixMulVec (List.ofFn x,List.ofFn (fun i => List.ofFn (A i)))
    (∀ q ∈ rows, hermiteFractionValid q) ∧
      rows.map hermiteFractionValue =
        List.ofFn ((Matrix.of (fun i j => hermiteFractionValue (A i j))) *ᵥ fun j => hermiteFractionValue (x j)) := by
  have hrow (i : Fin r) := hermiteMatrixRow_correct x (A i) hx (hA i)
  constructor
  · intro q hq
    simp only [hermiteMatrixMulVec,polyPush,List.map_ofFn,Function.comp_def,List.mem_ofFn] at hq
    obtain ⟨i,rfl⟩ := hq
    exact (hrow i).1
  · simp only [hermiteMatrixMulVec,polyPush,List.map_ofFn,Function.comp_def]
    congr 1
    funext i
    exact (hrow i).2

theorem hermiteMatrixMulVec_bounded :
    ∃ C e : ℕ,
      let budget (p : List HermiteFraction × List (List HermiteFraction)) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (hermiteMatrixMulVec p)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := hermiteMatrixMulVec_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

#print axioms hermiteMatrixRow_correct
#print axioms hermiteRestrictedCheckRow_correct
#print axioms hermiteMatrixMulVec_correct
#print axioms hermiteMatrixMulVec_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

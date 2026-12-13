/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationGeneratedWeights
import AdaptiveHermiteIntegerBasis

/-! Reuse the signed interpolation factor scan on the selected Walsh nodes.
The width proof covers every prefix of an arbitrary ordered list of binary
nodes, including lists with gaps in their numeric order. -/

namespace AdaptiveTape

open Polynomial OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Code

private noncomputable def hermiteWordFactors (xs : List Word) : ℤ[X] :=
  (xs.map (fun w => X - C (Bits.value w : ℤ))).prod

private theorem hermiteWordFactors_append (xs ys : List Word) :
    hermiteWordFactors (xs ++ ys) = hermiteWordFactors xs * hermiteWordFactors ys := by
  simp [hermiteWordFactors, List.prod_append]

private theorem interpolationPolynomialOfCoefficients_getElem (cs : List ℤ) (i : ℕ)
    (hi : i < cs.length) : (interpolationPolynomialOfCoefficients cs).coeff i = cs[i] := by
  induction cs generalizing i with
  | nil => simp at hi
  | cons c cs ih =>
    cases i with
    | zero => simp [interpolationPolynomialOfCoefficients]
    | succ i =>
      have ht : i < cs.length := by simpa using hi
      rw [interpolationPolynomialOfCoefficients, coeff_add, coeff_X_mul,
        coeff_C_of_ne_zero (Nat.succ_ne_zero i), zero_add, ih i ht]
      rfl

private theorem hermiteSignedMagnitude_abs (w : Word) :
    |signedMagnitudeValue (interpolationSignedDecode w)| =
      (Bits.value (interpolationSignedDecode w).2 : ℤ) := by
  unfold signedMagnitudeValue
  split <;> simp

private theorem hermiteRow_bound (roots row : List Word) (b : ℕ)
    (hroots : ∀ w ∈ roots, Bits.value w < 2 ^ b)
    (hpoly : interpolationPolynomialOfCoefficients (interpolationFactorRowSignedValues row) =
      hermiteWordFactors roots) :
    ∀ w ∈ row, Bits.value (interpolationSignedDecode w).2 < 2 ^ (b * roots.length + 1) := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
  have hi' : i < (interpolationFactorRowSignedValues row).length := by
    simpa [interpolationFactorRowSignedValues] using hi
  have hc := interpolationPolynomialOfCoefficients_getElem (interpolationFactorRowSignedValues row) i hi'
  rw [hpoly] at hc
  have hv : (hermiteWordFactors roots).coeff i =
      signedMagnitudeValue (interpolationSignedDecode row[i]) := by
    simpa only [interpolationFactorRowSignedValues, List.getElem_map] using hc
  let m := 2 ^ b - 1
  have hn : 1 ≤ 2 ^ b := Nat.pow_pos (by decide : 0 < 2)
  have hr : ∀ a ∈ roots.map Bits.value, a ≤ m := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    have hh := hroots u hu
    dsimp only [m]
    omega
  have hc' := interpolationLinearFactorProduct_coefficient_bound m (roots.map Bits.value) hr i
  rw [List.map_map, List.length_map] at hc'
  change |(hermiteWordFactors roots).coeff i| ≤ (1 + (m : ℤ)) ^ roots.length at hc'
  rw [hv, hermiteSignedMagnitude_abs] at hc'
  have hm : 1 + (m : ℤ) = (2 : ℤ)^b := by
    have hnat : 1 + m = 2 ^ b := by dsimp only [m]; omega
    exact_mod_cast hnat
  rw [hm, ← pow_mul] at hc'
  have hnat : Bits.value (interpolationSignedDecode row[i]).2 ≤ 2 ^ (b * roots.length) := by
    exact_mod_cast hc'
  exact hnat.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))

private theorem hermiteNode_bound (row : List Word) (n : ℕ)
    (hrow : ∀ w ∈ row, Bits.value (interpolationSignedDecode w).2 < 2 ^ n)
    (p : Word × Word) (hp : p ∈ interpolationFactorNodes row) :
    Bits.value (interpolationSignedDecode p.1).2 < 2 ^ n ∧
      Bits.value (interpolationSignedDecode p.2).2 < 2 ^ n := by
  have hzero : Bits.value (interpolationSignedDecode interpolationSignedZero).2 < 2 ^ n := by
    rw [interpolationSignedZero, interpolationSignedDecode_encode]
    simp
  unfold interpolationFactorNodes at hp
  have hx := List.of_mem_zip (show (p.1,p.2) ∈ _ from hp)
  constructor
  · rcases List.mem_cons.mp hx.1 with h | h
    · exact h ▸ hzero
    · exact hrow _ h
  · rcases List.mem_append.mp hx.2 with h | h
    · exact hrow _ h
    · exact (List.mem_singleton.mp h) ▸ hzero

private theorem hermiteNumerator_fold_exact (remaining used : List Word) (width : Tally) (b : ℕ)
    (row : List Word) (hb : 0 < b)
    (hsize : b * ((used ++ remaining).length + 1) + 2 ≤ width.length)
    (hroots : ∀ w ∈ used ++ remaining, Bits.value w < 2 ^ b)
    (hrow : interpolationPolynomialOfCoefficients (interpolationFactorRowSignedValues row) =
      hermiteWordFactors used) :
    interpolationPolynomialOfCoefficients (interpolationFactorRowSignedValues
      (remaining.foldl (fun cs f =>
        (interpolationFactorNodes cs).map (interpolationFactorResult f width)) row)) =
      hermiteWordFactors (used ++ remaining) := by
  induction remaining generalizing used row with
  | nil => simpa using hrow
  | cons f rest ih =>
    let base := b * used.length + 1
    have hf : Bits.value f < 2 ^ b := hroots f (by simp)
    have hlocal : base + b + 1 ≤ width.length := by
      simp only [base, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one] at hsize ⊢
      omega
    have widths := hermiteRow_bound used row b (fun w hw => hroots w (List.mem_append_left _ hw)) hrow
    have nodes p (hp : p ∈ interpolationFactorNodes row) := hermiteNode_bound row base widths p hp
    let next := (interpolationFactorNodes row).map (interpolationFactorResult f width)
    have hstep := interpolationFactorRow_semantic_step f width row base b hf hb hlocal
      (fun p hp => (nodes p hp).1) (fun p hp => (nodes p hp).2)
    have hnext : interpolationPolynomialOfCoefficients (interpolationFactorRowSignedValues next) =
        hermiteWordFactors (used ++ [f]) := by
      change interpolationPolynomialOfCoefficients
        (interpolationFactorRowSignedValues ((interpolationFactorNodes row).map
          (interpolationFactorResult f width))) = _
      rw [hstep]
      change interpolationPolynomialOfCoefficients
        (interpolationIntegerValueRecurrence (Bits.value f) (interpolationFactorRowSignedValues row)) = _
      rw [interpolationFactorRowRecurrence_polynomial, hrow, hermiteWordFactors_append]
      simp [hermiteWordFactors]
    have hs : (used ++ [f]) ++ rest = used ++ f :: rest := by simp
    have hremain := ih (used ++ [f]) next (by simpa only [hs] using hsize)
      (by simpa only [hs] using hroots) hnext
    simpa only [List.foldl_cons, hs, next] using hremain

/-- The physical numerator scan decodes to the full product of the linear
factors at any width above the binary coefficient envelope. -/
theorem hermiteNumeratorScan_exact (roots : List Word) (width : Tally) (b : ℕ)
    (hb : 0 < b) (hsize : b * (roots.length + 1) + 2 ≤ width.length)
    (hroots : ∀ w ∈ roots, Bits.value w < 2 ^ b) :
    interpolationPolynomialOfCoefficients
      (interpolationFactorRowSignedValues (interpolationFactorDynamicSequenceFold roots width)) =
      hermiteWordFactors roots := by
  have hinit : interpolationPolynomialOfCoefficients
      (interpolationFactorRowSignedValues interpolationNumeratorInitialRow) = hermiteWordFactors [] := by
    simp [interpolationNumeratorInitialRow, interpolationFactorRowSignedValues,
      interpolationSignedDecode_encode, interpolationPolynomialOfCoefficients,
      signedMagnitudeValue, hermiteWordFactors, Bits.value]
  simpa only [List.nil_append, interpolationFactorDynamicSequenceFold] using
    hermiteNumerator_fold_exact roots [] width b interpolationNumeratorInitialRow hb hsize hroots hinit

/-- The scan has one coefficient more than its number of input factors. -/
theorem hermiteNumeratorScan_length (roots : List Word) (width : Tally) :
    (interpolationFactorDynamicSequenceFold roots width).length = roots.length + 1 := by
  have h (row : List Word) :
      (roots.foldl (fun cs f =>
        (interpolationFactorNodes cs).map (interpolationFactorResult f width)) row).length =
        roots.length + row.length := by
    induction roots generalizing row with
    | nil => simp
    | cons f rest ih =>
      rw [List.foldl_cons, ih]
      simp [interpolationFactorNodes, Nat.add_comm, Nat.add_left_comm]
  exact h interpolationNumeratorInitialRow

/-- With the pivot omitted, the tape row is exactly the integer numerator of
the restricted Vandermonde inverse row. -/
theorem hermiteNumeratorScan_basis {j : ℕ} (nodes : Fin j → Word) (i : Fin j)
    (width : Tally) (b : ℕ) (hb : 0 < b)
    (hsize : b * j + 2 ≤ width.length) (hnodes : ∀ t, Bits.value (nodes t) < 2 ^ b) :
    let peers := (List.finRange j).filter (fun h => h != i)
    let row := interpolationFactorDynamicSequenceFold (peers.map nodes) width
    (interpolationFactorRowSignedValues row).length = j ∧
      ∀ t : Fin j, (interpolationFactorRowSignedValues row)[t.val]? =
        some ((hermiteBasisNumerator (fun h => (Bits.value (nodes h) : ℤ)) i).coeff t.val) := by
  let peers := (List.finRange j).filter (fun h => h != i)
  let row := interpolationFactorDynamicSequenceFold (peers.map nodes) width
  have nd : peers.Nodup := (List.nodup_finRange j).filter _
  have hs : peers.toFinset = Finset.univ.erase i := by
    ext t
    simp [peers]
  have hlen : peers.length + 1 = j := by
    have hc := Finset.card_erase_add_one (Finset.mem_univ i)
    rw [← hs, List.toFinset_card_of_nodup nd, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hrowLen : (interpolationFactorRowSignedValues row).length = j := by
    simpa only [row, interpolationFactorRowSignedValues, List.length_map,
      hermiteNumeratorScan_length] using hlen
  have hp := hermiteNumeratorScan_exact (peers.map nodes) width b hb
    (by simpa only [List.length_map, hlen] using hsize) (by
      intro w hw
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hw
      exact hnodes t)
  have hprod : hermiteWordFactors (peers.map nodes) =
      hermiteBasisNumerator (fun h => (Bits.value (nodes h) : ℤ)) i := by
    rw [hermiteBasisNumerator, ← hs, List.prod_toFinset _ nd]
    simp only [hermiteWordFactors, List.map_map, Function.comp_def]
  refine ⟨hrowLen, fun t => ?_⟩
  have ht : t.val < (interpolationFactorRowSignedValues row).length := by
    rw [hrowLen]
    exact t.isLt
  have hc := interpolationPolynomialOfCoefficients_getElem (interpolationFactorRowSignedValues row) _ ht
  rw [show interpolationPolynomialOfCoefficients (interpolationFactorRowSignedValues row) =
    hermiteBasisNumerator (fun h => (Bits.value (nodes h) : ℤ)) i from hp.trans hprod] at hc
  change (interpolationFactorRowSignedValues row)[t.val]? = _
  exact (List.getElem?_eq_getElem ht).trans (congrArg some hc.symm)

#print axioms hermiteNumeratorScan_exact
#print axioms hermiteNumeratorScan_length
#print axioms hermiteNumeratorScan_basis

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

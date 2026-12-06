/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateGrid
import IntegerFactoring.FactoringParameters
import IntegerFactoring.Presieve
import IntegerFactoring.RelationSystem
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Squarefree

namespace IntegerFactoring

/-- Perturbations preserve both values at the common base, so the sieve
modulus can be computed directly from the final coefficient lists. -/
def candidateSieveModulus (n : Nat) (fields : List Int × List Int) : Nat :=
  let m := Int.ofNat (factoringRootBase n)
  (polynomialValue m fields.1 / Int.ofNat n).natAbs * (polynomialValue m fields.2 / Int.ofNat n).natAbs

theorem candidateSieveModulus_perturb (n step u v r s : Nat) (left right : List Int) :
    candidateSieveModulus n (perturbCandidatePolynomial step (factoringRootBase n) u v left,
      perturbCandidatePolynomial step (factoringRootBase n) r s right) = candidateSieveModulus n (left, right) := by
  unfold candidateSieveModulus
  simp only [perturbCandidatePolynomial_root]

def candidateFactorBase (n sieve : Nat) : List Nat :=
  let upper := factoringTargetBound (factoringLog n)
  (factoringPrimesThrough upper).filter (fun p =>
    decide (upper < p ^ 2 ∧ sieve % p ≠ 0 ∧ p.Coprime (factoringLeadingCoefficient n * n)))

theorem mem_candidateFactorBase {n sieve p : Nat} : p ∈ candidateFactorBase n sieve ↔
    (p ≤ factoringTargetBound (factoringLog n) ∧ p.Prime) ∧
      factoringTargetBound (factoringLog n) < p ^ 2 ∧ ¬ p ∣ sieve ∧
      p.Coprime (factoringLeadingCoefficient n * n) := by
  simp only [candidateFactorBase, List.mem_filter, mem_factoringPrimesThrough, decide_eq_true_eq,
    Nat.dvd_iff_mod_eq_zero]

def candidateMarkPoints (n sieve : Nat) : List Nat :=
  let bits := factoringLog n
  let width := factoringWidth bits
  (List.range' 1 width).filter (fun a =>
    inCandidateGrid (factoringDegree bits) width (candidateInverseGridWidth bits) a &&
      decide ((baseDistance a (factoringRootBase n)).Coprime sieve ∧
        (baseDistance a (factoringRootBase n)).Coprime n))

theorem mem_candidateMarkPoints {n sieve a : Nat} : a ∈ candidateMarkPoints n sieve ↔
    (1 ≤ a ∧ a ≤ factoringWidth (factoringLog n)) ∧
      inCandidateGrid (factoringDegree (factoringLog n)) (factoringWidth (factoringLog n))
        (candidateInverseGridWidth (factoringLog n)) a = true ∧
      ((a : Int) - (factoringRootBase n : Int)).natAbs.Coprime sieve ∧
      ((a : Int) - (factoringRootBase n : Int)).natAbs.Coprime n := by
  have h (w : Nat) : a ∈ List.range' 1 w ↔ 1 ≤ a ∧ a ≤ w := by
    rw [List.mem_range'_1]
    omega
  simp only [candidateMarkPoints, List.mem_filter, h, Bool.and_eq_true, decide_eq_true_eq,
    baseDistance_eq_natAbs]

theorem candidateMarkPoints_length_le (n sieve : Nat) :
    (candidateMarkPoints n sieve).length ≤ factoringWidth (factoringLog n) := by
  unfold candidateMarkPoints
  exact (List.length_filter_le _ _).trans_eq (List.length_range' ..)

private theorem mem_factorProduct_dvd {row : List (Nat × Nat)} {e : Nat × Nat} (h : e ∈ row) :
    e.1 ^ e.2 ∣ factorProduct row := by
  induction row with
  | nil => simp at h
  | cons a rest ih =>
    change e.1 ^ e.2 ∣ a.1 ^ a.2 * factorProduct rest
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.dvd_mul_right _ _
    · exact (ih h).trans (Nat.dvd_mul_left _ _)

/-- The binary smoothness checker accepts every squarefree norm supported on
the factor base when the derivative is coprime to the norm. -/
theorem simpleSmoothMark_of_squarefree {v derivative : Nat} {bases : List Nat}
    (hfree : Squarefree v) (hprime : ∀ p ∈ bases, p.Prime)
    (hbase : ∀ p, p.Prime → p ∣ v → p ∈ bases) (hderiv : v.gcd derivative = 1) :
    simpleSmoothMark v derivative bases v.bits = some (smoothDivision v.bits bases v).2 := by
  let out := smoothDivision v.bits bases v
  have hv : 0 < v := Nat.pos_of_ne_zero hfree.ne_zero
  have hfit : v < 2 ^ v.bits.length := by rw [Nat.size_eq_bits_len]; exact Nat.lt_size_self v
  have hprod : factorProduct out.2 * out.1 = v := smoothDivision_product _ _ _
  have hex := smoothDivision_exhausted v.bits bases v hv hfit (fun d hd => (hprime d hd).two_le)
  have hresDvd : out.1 ∣ v := by rw [← hprod]; exact Nat.dvd_mul_left _ _
  have hprodDvd : factorProduct out.2 ∣ v := by rw [← hprod]; exact Nat.dvd_mul_right _ _
  have hres : out.1 = 1 := by
    by_contra hn
    have hp := Nat.minFac_prime hn
    have hd : out.1.minFac ∣ v := (Nat.minFac_dvd _).trans hresDvd
    exact hex.2 _ (hbase _ hp hd) (Nat.minFac_dvd _)
  have hpow : out.2.all (fun e => decide (e.2 ≤ 1)) = true := by
    apply List.all_eq_true.mpr
    intro e he
    apply decide_eq_true_eq.mpr
    by_contra! h
    have hemem : e.1 ∈ bases := by
      rw [← smoothDivision_bases v.bits bases v]
      exact List.mem_map.mpr ⟨e, he, rfl⟩
    have hd : e.1 ^ e.2 ∣ v := (mem_factorProduct_dvd he).trans hprodDvd
    have hs := Nat.squarefree_iff_prime_squarefree.mp hfree e.1 (hprime _ hemem)
    apply hs
    rw [← Nat.pow_two]
    exact (Nat.pow_dvd_pow e.1 (by omega : 2 ≤ e.2)).trans hd
  change (if v ≠ 0 ∧ out.1 = 1 ∧ out.2.all (fun e => decide (e.2 ≤ 1)) = true ∧ v.gcd derivative = 1
    then some out.2 else none) = some out.2
  simp [hv.ne', hres, hpow, hderiv]

/-- Scan every point of the grid and enforce the finite relation support cap. -/
def candidateRelationColumns (n sieve : Nat) (fields : List Int × List Int) (bases : List Nat) :
    List RelationColumn :=
  (binaryRelationColumns (fields.1, fields.2, bases, bases) ((candidateMarkPoints n sieve).map Int.ofNat)).filter
    (fun c => decide (1 + c.2.1.length + c.2.2.length ≤ factoringLog n))

theorem candidateRelationColumns_length_le (n sieve : Nat) (fields : List Int × List Int) (bases : List Nat) :
    (candidateRelationColumns n sieve fields bases).length ≤ factoringWidth (factoringLog n) := by
  unfold candidateRelationColumns
  apply (List.length_filter_le _ _).trans
  unfold binaryRelationColumns
  apply (collectRelationColumns_length _ _).trans
  simpa only [List.length_map] using candidateMarkPoints_length_le n sieve

theorem candidateRelationColumns_markPoint {n sieve : Nat} {fields : List Int × List Int}
    {bases : List Nat} {c : RelationColumn} (h : c ∈ candidateRelationColumns n sieve fields bases) :
    ∃ a ∈ candidateMarkPoints n sieve, c.1 = Int.ofNat a := by
  obtain ⟨x, left, right⟩ := c
  unfold candidateRelationColumns at h
  have hc := (List.mem_filter.mp h).1
  unfold binaryRelationColumns at hc
  obtain ⟨hx, _⟩ := mem_collectRelationColumns.mp hc
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hx
  exact ⟨a, ha, he.symm⟩

theorem mem_candidateRelationColumns_of_accepted {n sieve a : Nat} {fields : List Int × List Int}
    {bases : List Nat} {marks : PairedRows}
    (ha : a ∈ candidateMarkPoints n sieve)
    (hmark : evaluateBinaryMark (Int.ofNat a) fields.1 fields.2 bases bases = some marks)
    (hsize : 1 + (incidenceSupport (Int.ofNat a) marks.1).length +
      (incidenceSupport (Int.ofNat a) marks.2).length ≤ factoringLog n) :
    (Int.ofNat a, incidenceSupport (Int.ofNat a) marks.1, incidenceSupport (Int.ofNat a) marks.2) ∈
      candidateRelationColumns n sieve fields bases := by
  unfold candidateRelationColumns
  apply List.mem_filter.mpr
  refine ⟨?_, decide_eq_true hsize⟩
  apply mem_collectRelationColumns.mpr
  exact ⟨List.mem_map.mpr ⟨a, ha, rfl⟩, marks, hmark, rfl, rfl⟩

/-- Root labels retained for one field. The other field must be nonzero at the
same residue, and the first field must have a simple root. -/
def cleanIncidenceKeys (fields : List Int × List Int) (bases : List Nat) : List IncidenceKey :=
  bases.flatMap (fun q => (List.range q).filterMap (fun r =>
    let x := Int.ofNat r
    let f := polynomialValueDerivative x fields.1
    if f.1 % Int.ofNat q = 0 ∧ f.2 % Int.ofNat q ≠ 0 ∧ polynomialValue x fields.2 % Int.ofNat q ≠ 0
    then some (q, x) else none))

theorem mem_cleanIncidenceKeys {fields : List Int × List Int} {bases : List Nat} {p r : Nat} :
    (p, Int.ofNat r) ∈ cleanIncidenceKeys fields bases ↔ p ∈ bases ∧ r < p ∧
      polynomialValue (Int.ofNat r) fields.1 % Int.ofNat p = 0 ∧
      polynomialValue (Int.ofNat r) (derivativeCoefficients fields.1) % Int.ofNat p ≠ 0 ∧
      polynomialValue (Int.ofNat r) fields.2 % Int.ofNat p ≠ 0 := by
  unfold cleanIncidenceKeys
  constructor
  · intro h
    obtain ⟨q, hq, hr⟩ := List.mem_flatMap.mp h
    obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hr
    dsimp only at he
    simp only [polynomialValueDerivative_value, polynomialValueDerivative_derivative] at he
    split at he
    · rename_i hc
      have hij := Option.some.inj he
      cases hij
      exact ⟨hq, List.mem_range.mp ha, hc⟩
    · contradiction
  · rintro ⟨hp, hr, he⟩
    apply List.mem_flatMap.mpr
    refine ⟨p, hp, List.mem_filterMap.mpr ⟨r, List.mem_range.mpr hr, ?_⟩⟩
    simp only [polynomialValueDerivative_value, polynomialValueDerivative_derivative, if_pos he]

def candidateMarkedRows (n target : Nat) (fields : List Int × List Int) :
    Option (List RelationColumn × List RelationEquation) :=
  let sieve := candidateSieveModulus n fields
  let bases := candidateFactorBase n sieve
  let left := cleanIncidenceKeys fields bases
  if target ∈ bases ∧ (left.filter (fun key => key.1 == target)).length = factoringDegree (factoringLog n) then
    let right := cleanIncidenceKeys fields.swap bases
    let marks := candidateRelationColumns n sieve fields bases
    let rows := finiteRelationEquations marks (left.map fun key => (key, if key.1 = target then 1 else 0))
      (right.map fun key => (key, 0))
    some (marks, (List.replicate marks.length 1, 0) :: rows)
  else none

/-- Expose the exact retained columns and equations after the marking gate. -/
theorem candidateMarkedRows_data {n target : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {rows : List RelationEquation}
    (h : candidateMarkedRows n target fields = some (marks, rows)) :
    let sieve := candidateSieveModulus n fields
    let bases := candidateFactorBase n sieve
    marks = candidateRelationColumns n sieve fields bases ∧
      rows = (List.replicate marks.length 1, 0) ::
        finiteRelationEquations marks
          ((cleanIncidenceKeys fields bases).map fun key => (key, if key.1 = target then 1 else 0))
          ((cleanIncidenceKeys fields.swap bases).map fun key => (key, 0)) := by
  unfold candidateMarkedRows at h
  dsimp only at h ⊢
  split at h
  · cases h
    exact ⟨rfl, rfl⟩
  · contradiction

theorem candidateMarkedRows_width {n target : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {rows : List RelationEquation}
    (h : candidateMarkedRows n target fields = some (marks, rows)) :
    ∀ row ∈ rows, row.1.length = marks.length := by
  unfold candidateMarkedRows at h
  dsimp only at h
  split at h
  · cases h
    intro row hr
    rcases List.mem_cons.mp hr with rfl | hr
    · simp
    · exact finiteRelationEquations_width hr
  · contradiction

theorem candidateMarkedRows_coeff_le_one {n target : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {rows : List RelationEquation}
    (h : candidateMarkedRows n target fields = some (marks, rows))
    (row : RelationEquation) (hr : row ∈ rows) :
    row.2.natAbs ≤ 1 ∧ ∀ a ∈ row.1, a.natAbs ≤ 1 := by
  rw [(candidateMarkedRows_data h).2] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · refine ⟨by change (0 : Int).natAbs ≤ 1; decide, fun a ha => ?_⟩
    have he : a = (1 : Int) := List.eq_of_mem_replicate ha
    subst a
    decide
  · apply finiteRelationEquations_coeff_le_one _ _ hr
    · intro p hp
      obtain ⟨key, _, rfl⟩ := List.mem_map.mp hp
      change (if key.1 = target then (1 : Int) else 0).natAbs ≤ 1
      split <;> decide
    · intro p hp
      obtain ⟨key, _, rfl⟩ := List.mem_map.mp hp
      change (0 : Int).natAbs ≤ 1
      decide

theorem candidateMarkedRows_marks_le {n target : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {rows : List RelationEquation}
    (h : candidateMarkedRows n target fields = some (marks, rows)) :
    marks.length ≤ factoringWidth (factoringLog n) := by
  unfold candidateMarkedRows at h
  dsimp only at h
  split at h
  · cases h
    exact candidateRelationColumns_length_le ..
  · contradiction

/-- Eliminate the exact finite rows before selecting numerical columns. -/
def candidateFiniteFamily (n target : Nat) (fields : List Int × List Int) :
    Option (List RelationColumn × AffineRelationFamily) := do
  let (marks, rows) ← candidateMarkedRows n target fields
  let family ← buildAffineRelationFamily marks.length rows
  return (marks, family)

theorem candidateFiniteFamily_build {n target : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {rows : List RelationEquation} {family : AffineRelationFamily}
    (hm : candidateMarkedRows n target fields = some (marks, rows))
    (hf : candidateFiniteFamily n target fields = some (marks, family)) :
    buildAffineRelationFamily marks.length rows = some family := by
  have hb : (buildAffineRelationFamily marks.length rows >>= fun f => some (marks, f)) =
      some (marks, family) := by
    simpa only [candidateFiniteFamily, hm, Bind.bind, Option.bind, Pure.pure] using hf
  obtain ⟨f, hf', he⟩ := Option.bind_eq_some_iff.mp hb
  exact hf'.trans (congrArg (fun a : List RelationColumn × AffineRelationFamily => some a.2)
    (Option.some.inj he))

theorem candidateFiniteFamily_of_marked_solution {n target : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {rows : List RelationEquation}
    (hm : candidateMarkedRows n target fields = some (marks, rows)) (point : ScaledRelationPoint)
    (hpos : point.1 ≠ 0) (hlen : point.2.length = marks.length)
    (hsol : satisfiesEquations rows point.2 point.1) :
    ∃ family, candidateFiniteFamily n target fields = some (marks, family) := by
  obtain ⟨family, hfamily⟩ := buildAffineRelationFamily_complete hpos hlen hsol
  exact ⟨family, by simp [candidateFiniteFamily, hm, hfamily, Bind.bind, Option.bind, Pure.pure]⟩

theorem candidateFiniteFamily_marks_le {n target : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {family : AffineRelationFamily}
    (h : candidateFiniteFamily n target fields = some (marks, family)) :
    marks.length ≤ factoringWidth (factoringLog n) := by
  unfold candidateFiniteFamily at h
  obtain ⟨⟨m, rows⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨f, _, heq⟩ := Option.bind_eq_some_iff.mp h
  change some (m, f) = some (marks, family) at heq
  cases Option.some.inj heq
  exact candidateMarkedRows_marks_le hm

theorem candidateFiniteFamily_width_le {n target : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {family : AffineRelationFamily}
    (h : candidateFiniteFamily n target fields = some (marks, family)) :
    family.2.1.length ≤ factoringWidth (factoringLog n) := by
  unfold candidateFiniteFamily at h
  obtain ⟨⟨m, rows⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨f, hf, heq⟩ := Option.bind_eq_some_iff.mp h
  change some (m, f) = some (marks, family) at heq
  cases Option.some.inj heq
  exact (buildAffineRelationFamily_sound hf).2.1.le.trans (candidateMarkedRows_marks_le hm)

/-- The all-ones intercept forces a pivot whenever the candidate has a
free direction. This discharges the strict-width guard in the minor sweep. -/
theorem candidateFiniteFamily_free_lt {n target : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {family : AffineRelationFamily}
    (h : candidateFiniteFamily n target fields = some (marks, family))
    (hfree : 0 < family.2.2.length) : family.2.2.length < family.2.1.length := by
  unfold candidateFiniteFamily at h
  obtain ⟨⟨m, rows⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨f, hf, heq⟩ := Option.bind_eq_some_iff.mp h
  change some (m, f) = some (marks, family) at heq
  have hem : m = marks := congrArg Prod.fst (Option.some.inj heq)
  have hef : f = family := congrArg Prod.snd (Option.some.inj heq)
  subst m
  subst f
  have hmpos : 0 < marks.length := hfree.trans_le (buildAffineRelationFamily_directionCount_le hf)
  have hbase := (buildAffineRelationFamily_sound hf).2.1
  have hlead : equationLead (List.replicate marks.length (1 : Int), 0) ≠ 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
    rw [hk]
    simp [equationLead, List.replicate_succ]
  rw [(candidateMarkedRows_data hm).2] at hf
  rw [hbase]
  exact buildAffineRelationFamily_directionCount_lt_of_lead hmpos hlead hf

theorem candidateFiniteFamily_directions_le {n target : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {family : AffineRelationFamily}
    (h : candidateFiniteFamily n target fields = some (marks, family)) :
    family.2.2.length ≤ factoringWidth (factoringLog n) := by
  by_cases hpos : 0 < family.2.2.length
  · exact (candidateFiniteFamily_free_lt h hpos).le.trans (candidateFiniteFamily_width_le h)
  · rw [Nat.eq_zero_of_not_pos hpos]
    exact Nat.zero_le _

def candidateFactorBaseWithFuel (fuel : List Unit) (n sieve : Nat) : List Nat :=
  let upper := factoringTargetBound (factoringLog n)
  (factoringPrimesThrough (fuel.take upper).length).filter (fun p =>
    decide (upper < p ^ 2 ∧ sieve % p ≠ 0 ∧ p.Coprime (factoringLeadingCoefficient n * n)))

private theorem candidateFactorBaseWithFuel_eq {fuel : List Unit} {n sieve : Nat}
    (h : factoringTargetBound (factoringLog n) ≤ fuel.length) :
    candidateFactorBaseWithFuel fuel n sieve = candidateFactorBase n sieve := by
  simp only [candidateFactorBaseWithFuel, candidateFactorBase, List.length_take, Nat.min_eq_left h]

def candidateMarkPointsWithFuel (fuel : List Unit) (n sieve : Nat) : List Nat :=
  let bits := factoringLog n
  let width := factoringWidth bits
  (List.range' 1 (fuel.take width).length).filter (fun a =>
    inCandidateGrid (factoringDegree bits) width (candidateInverseGridWidth bits) a &&
      decide ((baseDistance a (factoringRootBase n)).Coprime sieve ∧
        (baseDistance a (factoringRootBase n)).Coprime n))

private theorem candidateMarkPointsWithFuel_eq {fuel : List Unit} {n sieve : Nat}
    (h : factoringWidth (factoringLog n) ≤ fuel.length) :
    candidateMarkPointsWithFuel fuel n sieve = candidateMarkPoints n sieve := by
  simp only [candidateMarkPointsWithFuel, candidateMarkPoints, List.length_take, Nat.min_eq_left h]

def candidateRelationColumnsWithFuel (fuel : List Unit) (n sieve : Nat)
    (fields : List Int × List Int) (bases : List Nat) : List RelationColumn :=
  (binaryRelationColumns (fields.1, fields.2, bases, bases)
    ((candidateMarkPointsWithFuel fuel n sieve).map Int.ofNat)).filter
    (fun c => decide (1 + c.2.1.length + c.2.2.length ≤ factoringLog n))

private theorem candidateRelationColumnsWithFuel_eq {fuel : List Unit} {n sieve : Nat}
    {fields : List Int × List Int} {bases : List Nat} (h : factoringWidth (factoringLog n) ≤ fuel.length) :
    candidateRelationColumnsWithFuel fuel n sieve fields bases = candidateRelationColumns n sieve fields bases := by
  simp only [candidateRelationColumnsWithFuel, candidateRelationColumns, candidateMarkPointsWithFuel_eq h]

def cleanIncidenceKeysWithFuel (fuel : List Unit) (fields : List Int × List Int)
    (bases : List Nat) : List IncidenceKey :=
  bases.flatMap (fun q => (cappedRange fuel q).filterMap (fun r =>
    let x := Int.ofNat r
    let f := polynomialValueDerivative x fields.1
    if f.1 % Int.ofNat q = 0 ∧ f.2 % Int.ofNat q ≠ 0 ∧ polynomialValue x fields.2 % Int.ofNat q ≠ 0
    then some (q, x) else none))

private theorem cleanIncidenceKeysWithFuel_eq {fuel : List Unit} {fields : List Int × List Int}
    {bases : List Nat} (h : ∀ q ∈ bases, q ≤ fuel.length) :
    cleanIncidenceKeysWithFuel fuel fields bases = cleanIncidenceKeys fields bases := by
  unfold cleanIncidenceKeysWithFuel cleanIncidenceKeys
  apply List.flatMap_congr
  intro q hq
  rw [cappedRange_eq (h q hq)]

def candidateMarkedRowsWithFuel (fuel : List Unit) (n target : Nat) (fields : List Int × List Int) :
    Option (List RelationColumn × List RelationEquation) :=
  let sieve := candidateSieveModulus n fields
  let bases := candidateFactorBaseWithFuel fuel n sieve
  let left := cleanIncidenceKeysWithFuel fuel fields bases
  if target ∈ bases ∧ (left.filter (fun key => key.1 == target)).length = factoringDegree (factoringLog n) then
    let right := cleanIncidenceKeysWithFuel fuel fields.swap bases
    let marks := candidateRelationColumnsWithFuel fuel n sieve fields bases
    let rows := finiteRelationEquations marks (left.map fun key => (key, if key.1 = target then 1 else 0))
      (right.map fun key => (key, 0))
    some (marks, (List.replicate marks.length 1, 0) :: rows)
  else none

theorem candidateMarkedRowsWithFuel_eq {fuel : List Unit} {n target : Nat} {fields : List Int × List Int}
    (hbase : factoringTargetBound (factoringLog n) ≤ fuel.length)
    (hwidth : factoringWidth (factoringLog n) ≤ fuel.length) :
    candidateMarkedRowsWithFuel fuel n target fields = candidateMarkedRows n target fields := by
  have hq (q : Nat) (hq : q ∈ candidateFactorBase n (candidateSieveModulus n fields)) : q ≤ fuel.length :=
    ((mem_candidateFactorBase.mp hq).1.1).trans hbase
  simp only [candidateMarkedRowsWithFuel, candidateMarkedRows, candidateFactorBaseWithFuel_eq hbase,
    cleanIncidenceKeysWithFuel_eq hq, candidateRelationColumnsWithFuel_eq hwidth]

def candidateFiniteFamilyWithFuel (fuel : List Unit) (n target : Nat) (fields : List Int × List Int) :
    Option (List RelationColumn × AffineRelationFamily) := do
  let (marks, rows) ← candidateMarkedRowsWithFuel fuel n target fields
  let family ← buildAffineRelationFamilySlots (marks.map fun _ => false) rows
  return (marks, family)

theorem candidateFiniteFamilyWithFuel_eq {fuel : List Unit} {n target : Nat} {fields : List Int × List Int}
    (hbase : factoringTargetBound (factoringLog n) ≤ fuel.length)
    (hwidth : factoringWidth (factoringLog n) ≤ fuel.length) :
    candidateFiniteFamilyWithFuel fuel n target fields = candidateFiniteFamily n target fields := by
  unfold candidateFiniteFamilyWithFuel candidateFiniteFamily
  rw [candidateMarkedRowsWithFuel_eq hbase hwidth]
  cases hm : candidateMarkedRows n target fields with
  | none => rfl
  | some mr =>
    obtain ⟨marks, rows⟩ := mr
    have hrows : ∀ row ∈ rows, row.1.length = (marks.map fun _ => false).length :=
      fun row h => by simpa only [List.length_map] using candidateMarkedRows_width hm row h
    simp only [Bind.bind, Option.bind, buildAffineRelationFamilySlots_eq _ _ hrows, List.length_map]

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateLogSystem
import IntegerFactoring.ReconstructedOrder
import IntegerFactoring.SquareRelationSolver
import IntegerFactoring.MinorSweep
import Mathlib.Data.Nat.Choose.Bounds

namespace IntegerFactoring

def logarithmicMinorSelections (dimension free : Nat) : List (List Nat) :=
  (List.range free).sublistsLen dimension

theorem logarithmicMinorSelections_length_le (dimension free : Nat) :
    (logarithmicMinorSelections dimension free).length ≤ free ^ dimension := by
  simpa only [logarithmicMinorSelections, List.length_sublistsLen, List.length_range] using
    (Nat.choose_le_pow free dimension)

theorem minorEnumerationCalls_le (dimension free : Nat) :
    minorEnumerationCalls dimension free + 1 ≤ 2 * (free + 1) ^ (dimension + 1) := by
  induction free generalizing dimension with
  | zero => cases dimension <;> simp [minorEnumerationCalls]
  | succ w ih =>
    cases dimension with
    | zero => simp [minorEnumerationCalls] <;> omega
    | succ d =>
      have hs := Nat.add_le_add (ih d) (ih (d + 1))
      simp only [show d + 1 + 1 = d + 2 by omega] at hs
      have hpow : (w + 1) ^ (d + 1) + (w + 1) ^ (d + 2) ≤ (w + 1 + 1) ^ (d + 2) := by
        calc
          _ = (w + 1 + 1) * (w + 1) ^ (d + 1) := by rw [Nat.pow_succ' (m := w + 1) (n := d + 1)]; ring
          _ ≤ (w + 1 + 1) * (w + 1 + 1) ^ (d + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
          _ = _ := Nat.pow_succ'.symm
      have hh := Nat.mul_le_mul_left 2 hpow
      rw [Nat.mul_add] at hh
      change minorEnumerationCalls d w + minorEnumerationCalls (d + 1) w + 1 + 1 ≤ _
      rw [show d + 1 + 1 = d + 2 by omega]
      have hp : 0 < (w + 1) ^ (d + 1) := Nat.pow_pos (by omega)
      have hq : 0 < (w + 1) ^ (d + 2) := Nat.pow_pos (by omega)
      omega

theorem logarithmicMinorSelections_fixed_bound {bits dimension free : Nat}
    (hfree : free ≤ factoringWidth bits) (hdim : dimension ≤ 2 * factoringDegree bits) :
    (logarithmicMinorSelections dimension free).length ≤ 2 ^ (20000 * factoringScale bits) := by
  calc
    _ ≤ free ^ dimension := logarithmicMinorSelections_length_le ..
    _ ≤ factoringWidth bits ^ dimension := Nat.pow_le_pow_left hfree _
    _ ≤ factoringWidth bits ^ (2 * factoringDegree bits) :=
      Nat.pow_le_pow_right (Nat.two_pow_pos _) hdim
    _ = _ := by
      rw [factoringWidth, ← Nat.pow_mul]
      congr 1
      unfold factoringScale
      ring

/-- Fuel for an explicit traversal of the selection tree also pays for
branches that end before emitting a minor. -/
theorem minorEnumerationCalls_fixed_bound {bits dimension free : Nat} (hb : 0 < bits)
    (hfree : free ≤ factoringWidth bits) (hdim : dimension ≤ 2 * factoringDegree bits) :
    minorEnumerationCalls dimension free + 1 ≤ 2 ^ (50000 * factoringScale bits) := by
  let d := factoringDegree bits
  let h := factoringHeight bits
  let v := factoringScale bits
  have hd : 0 < d := factoringDegree_pos hb
  have hdh : d ≤ h := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hhv : h ≤ v := Nat.le_mul_of_pos_left _ hd
  have hfree' : free + 1 ≤ 2 ^ (10000 * h + 1) := by
    change free ≤ 2 ^ (10000 * h) at hfree
    rw [Nat.pow_succ, Nat.mul_two]
    have := Nat.two_pow_pos (10000 * h)
    omega
  have hpower : (free + 1) ^ (dimension + 1) ≤ (2 ^ (10000 * h + 1)) ^ (2 * d + 1) :=
    (Nat.pow_le_pow_left hfree' _).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.add_le_add_right hdim 1))
  have hbudget : 1 + (10000 * h + 1) * (2 * d + 1) ≤ 50000 * v := by
    have he : 1 + (10000 * h + 1) * (2 * d + 1) = 20000 * v + 10000 * h + 2 * d + 2 := by
      change 1 + (10000 * h + 1) * (2 * d + 1) = 20000 * (d * h) + 10000 * h + 2 * d + 2
      ring
    rw [he]
    omega
  calc
    _ ≤ 2 * (free + 1) ^ (dimension + 1) := minorEnumerationCalls_le _ _
    _ ≤ 2 * (2 ^ (10000 * h + 1)) ^ (2 * d + 1) := Nat.mul_le_mul_left _ hpower
    _ = 2 ^ (1 + (10000 * h + 1) * (2 * d + 1)) := by rw [← Nat.pow_mul, Nat.pow_add, Nat.pow_one]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hbudget

def selectLogarithmicMinor (rows : List RelationEquation) (indices : List Nat) : List RelationEquation :=
  rows.map fun row => (indices.map (fun j => row.1[j]?.getD 0), row.2)

theorem selectLogarithmicMinor_width {rows : List RelationEquation} {indices : List Nat}
    {row : RelationEquation} (h : row ∈ selectLogarithmicMinor rows indices) :
    row.1.length = indices.length := by
  obtain ⟨source, _, rfl⟩ := List.mem_map.mp h
  simp

/-- Every trial reconstructs and verifies its order before the sweep accepts it. -/
def candidateMinorOrder (n target cap : Nat) (family : AffineRelationFamily)
    (rows : List RelationEquation) (Q T : Nat) (indices : List Nat) : Option Nat :=
  let minor := selectLogarithmicMinor rows indices
  solveRoundedUnitOrderSlots n target family.1.natAbs cap (List.replicate indices.length true)
    minor [] Q T (squareMinorReconstructionSlots minor)

/-- A real error bound for the selected minor suffices for the exact rational
reconstruction used by the candidate evaluator. -/
theorem candidateMinorOrder_of_real_error {n target cap : Nat} {family : AffineRelationFamily}
    {rows : List RelationEquation} {Q T : Nat} {indices : List Nat}
    {point : ScaledRelationPoint} {exactValues : List ℚ}
    (hn : 1 < n) (hfamily : family.1 ≠ 0) (hsize : indices.length = rows.length)
    (hsolve : solveRelationSystemSlots (List.replicate indices.length true)
      (selectLogarithmicMinor rows indices) [] = some point)
    (hT : 2 * Q * Q < T)
    (hlen : point.2.length = exactValues.length)
    (hclose : ∀ ⦃a : Int⦄ ⦃q : ℚ⦄, (a, q) ∈ point.2.zip exactValues →
      q.den ≤ Q ∧ |(a : ℝ) / (point.1 : ℝ) - (q : ℝ)| ≤ 1 / (T : ℝ))
    (hcap : 2 * (family.1.natAbs * commonDenominator (exactValues.map fun q => (q.num, q.den))) ≤ cap)
    (neutral : ZMod n)
    (hleft : ((target : ZMod n) ^
      (family.1.natAbs * commonDenominator (exactValues.map fun q => (q.num, q.den))) * neutral) ^ 2 = 1)
    (hright : neutral ^ 2 = 1) :
    candidateMinorOrder n target cap family rows Q T indices =
      some (2 * (family.1.natAbs * commonDenominator (exactValues.map fun q => (q.num, q.den)))) := by
  have hrect : ∀ r ∈ selectLogarithmicMinor rows indices,
      r.1.length = (List.replicate indices.length true).length := by
    intro r hr
    simpa only [List.length_replicate] using selectLogarithmicMinor_width hr
  have hs := hsolve
  rw [solveRelationSystemSlots_rectangular _ _ _ hrect] at hs
  have hscale := (solveRelationSystem_sound hs).1
  have hlenMinor : (selectLogarithmicMinor rows indices).length = indices.length := by
    simp [selectLogarithmicMinor, hsize]
  have hwidth : ∀ row ∈ selectLogarithmicMinor rows indices,
      row.1.length = (selectLogarithmicMinor rows indices).length := by
    intro row hr
    rw [hlenMinor]
    exact selectLogarithmicMinor_width hr
  have hrounds := squareMinorReconstructionSlots_sufficient hwidth
    (by simpa only [hlenMinor, List.length_replicate] using hs)
  unfold candidateMinorOrder
  refine solveRoundedUnitOrderSlots_of_paired_squares hn (Int.natAbs_pos.mpr hfamily)
    hsolve hT hrounds hlen ?_ hcap neutral hleft hright
  intro a q h
  exact reconstructionPasses_of_scaled_error hscale (hclose h).1 (by omega) (hclose h).2

def searchCandidateMinorOrders (n target cap : Nat) (family : AffineRelationFamily)
    (rows : List RelationEquation) (Q T : Nat) : Option Nat :=
  if rows.length ≤ family.2.2.length ∧ family.2.2.length < family.2.1.length then
    (logarithmicMinorSelections rows.length family.2.2.length).findSome?
      (candidateMinorOrder n target cap family rows Q T)
  else none

def searchCandidateMinorOrdersWithFuel (n target cap : Nat) (family : AffineRelationFamily)
    (rows : List RelationEquation) (Q T : Nat) (fuel : List Unit) : Option Nat :=
  if rows.length ≤ family.2.2.length ∧ family.2.2.length < family.2.1.length then
    minorSweep (candidateMinorOrder n target cap family rows Q T) rows.length
      (List.range (fuel.take family.2.2.length).length) fuel
  else none

theorem searchCandidateMinorOrdersWithFuel_eq {n target cap : Nat} {family : AffineRelationFamily}
    {rows : List RelationEquation} {Q T : Nat} {fuel : List Unit}
    (hwidth : family.2.2.length ≤ fuel.length)
    (hcalls : minorEnumerationCalls rows.length family.2.2.length ≤ fuel.length) :
    searchCandidateMinorOrdersWithFuel n target cap family rows Q T fuel =
      searchCandidateMinorOrders n target cap family rows Q T := by
  unfold searchCandidateMinorOrdersWithFuel searchCandidateMinorOrders
  split
  · rw [List.length_take, Nat.min_eq_left hwidth]
    apply minorSweep_eq_findSome
    simpa using hcalls
  · rfl

theorem searchCandidateMinorOrders_sound {n target cap e : Nat} {family : AffineRelationFamily}
    {rows : List RelationEquation} {Q T : Nat}
    (h : searchCandidateMinorOrders n target cap family rows Q T = some e) :
    e ≤ cap ∧ verifyOrder n (target, e) = true := by
  unfold searchCandidateMinorOrders at h
  split at h
  · obtain ⟨indices, _, he⟩ := List.exists_of_findSome?_eq_some h
    exact solveRoundedUnitOrderSlots_bound he
  · contradiction

theorem searchCandidateMinorOrders_of_hit {n target cap : Nat} {family : AffineRelationFamily}
    {rows : List RelationEquation} {Q T : Nat} {indices : List Nat}
    (hfree : rows.length ≤ family.2.2.length ∧ family.2.2.length < family.2.1.length)
    (hsub : indices.Sublist (List.range family.2.2.length)) (hlen : indices.length = rows.length)
    (hhit : candidateMinorOrder n target cap family rows Q T indices ≠ none) :
    searchCandidateMinorOrders n target cap family rows Q T ≠ none := by
  have hin : indices ∈ logarithmicMinorSelections rows.length family.2.2.length :=
    List.mem_sublistsLen.mpr ⟨hsub, hlen⟩
  intro h
  have hnone : (logarithmicMinorSelections rows.length family.2.2.length).findSome?
      (candidateMinorOrder n target cap family rows Q T) = none := by
    simpa [searchCandidateMinorOrders, hfree] using h
  exact hhit (List.findSome?_eq_none_iff.mp hnone indices hin)

def recoverCandidateOrderFromSystem (n target cap Q T : Nat)
    (system : Option (AffineRelationFamily × List RelationEquation)) : Option CandidateAnswer := do
  let (family, rows) ← system
  let order ← searchCandidateMinorOrders n target cap family rows Q T
  pure (.inr order)

/-- Turn the constructed fields into the candidate evaluator's order reply. -/
def recoverCandidateOrder (n : Nat) (precision : List Bool) (terms logBits weightBits cap Q T : Nat)
    (target : Nat) (fields : List Int × List Int) : Option CandidateAnswer :=
  recoverCandidateOrderFromSystem n target cap Q T (candidateLogSystem n target fields precision terms logBits weightBits)

def recoverCandidateOrderAtPrecision (n precision cap Q T target : Nat) (fields : List Int × List Int) :
    Option CandidateAnswer :=
  let bits := factoringLog n
  recoverCandidateOrder n (candidateRootRefinementSlots bits precision) (candidateLogSeriesTerms bits precision)
    (precision + 4) (candidateLogWeightBits bits precision) cap Q T target fields

theorem recoverCandidateOrder_verified {n target cap e terms logBits weightBits Q T : Nat}
    {fields : List Int × List Int} {precision : List Bool}
    (h : recoverCandidateOrder n precision terms logBits weightBits cap Q T target fields = some (.inr e)) :
    e ≤ cap ∧ verifyOrder n (target, e) = true := by
  unfold recoverCandidateOrder at h
  unfold recoverCandidateOrderFromSystem at h
  obtain ⟨⟨family, rows⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨order, horder, hout⟩ := Option.bind_eq_some_iff.mp h
  have he : order = e := Sum.inr.inj (Option.some.inj hout)
  subst order
  exact searchCandidateMinorOrders_sound horder

/-- A successful minor in the executable enumeration makes the whole
candidate return a verified order. The sweep can accept an earlier minor. -/
theorem recoverCandidateOrder_of_minor {n target cap terms logBits weightBits Q T : Nat}
    {fields : List Int × List Int} {precision : List Bool} {family : AffineRelationFamily}
    {rows : List RelationEquation} {indices : List Nat}
    (h : candidateLogSystem n target fields precision terms logBits weightBits = some (family, rows))
    (hfree : family.2.2.length < family.2.1.length)
    (hindices : indices ∈ logarithmicMinorSelections rows.length family.2.2.length)
    (hhit : candidateMinorOrder n target cap family rows Q T indices ≠ none) :
    ∃ e, recoverCandidateOrder n precision terms logBits weightBits cap Q T target fields = some (.inr e) ∧
      e ≤ cap ∧ verifyOrder n (target, e) = true := by
  obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hindices
  have hw : rows.length ≤ family.2.2.length := by
    simpa only [hlen, List.length_range] using hsub.length_le
  have hsearch := searchCandidateMinorOrders_of_hit ⟨hw, hfree⟩ hsub hlen hhit
  obtain ⟨e, hs⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hsearch)
  exact ⟨e, by simp [recoverCandidateOrder, recoverCandidateOrderFromSystem, h, hs, Bind.bind, Option.bind, Pure.pure],
    searchCandidateMinorOrders_sound hs⟩

theorem recoverCandidateOrderAtPrecision_of_minor {n precision target cap Q T : Nat}
    {fields : List Int × List Int} {marks : List RelationColumn} {family : AffineRelationFamily}
    {rows : List RelationEquation} {indices : List Nat}
    (hf : candidateFiniteFamily n target fields = some (marks, family))
    (h : candidateLogSystem n target fields (candidateRootRefinementSlots (factoringLog n) precision)
      (candidateLogSeriesTerms (factoringLog n) precision) (precision + 4)
      (candidateLogWeightBits (factoringLog n) precision) = some (family, rows))
    (hpositive : 0 < rows.length)
    (hindices : indices ∈ logarithmicMinorSelections rows.length family.2.2.length)
    (hhit : candidateMinorOrder n target cap family rows Q T indices ≠ none) :
    ∃ e, recoverCandidateOrderAtPrecision n precision cap Q T target fields = some (.inr e) ∧
      e ≤ cap ∧ verifyOrder n (target, e) = true := by
  obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hindices
  have hw : rows.length ≤ family.2.2.length := by
    simpa only [hlen, List.length_range] using hsub.length_le
  exact recoverCandidateOrder_of_minor h (candidateFiniteFamily_free_lt hf (hpositive.trans_le hw)) hindices hhit

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateMinorSearch
import IntegerFactoring.MinorPrecision
import Mathlib.Tactic.Ring

namespace IntegerFactoring

def affineObservationMassBits (width inputBits : Nat) : Nat :=
  let pivotBits := (width.size + inputBits) * width + 1
  width.size + width * (pivotBits + (width + 1).size + 2)

def pairedUnitGapBits (degree : Nat) : Nat := 2 * (degree + 1).size + 3

def candidateOrderDimension (bits : Nat) : Nat := 2 * (factoringDegree bits - 1)

def candidateOrderEntryBits (bits marks : Nat) : Nat :=
  affineObservationMassBits marks 0 + ((10000 * factoringHeight bits).size + 1)

def candidateOrderIndexBits (bits marks : Nat) : Nat :=
  let dim := candidateOrderDimension bits
  minorIndexBits dim (candidateOrderEntryBits bits marks) (dim * pairedUnitGapBits (factoringDegree bits))

def candidateOrderInverseBits (bits marks : Nat) : Nat :=
  (candidateOrderDimension bits).size + candidateOrderIndexBits bits marks

def candidateOrderCoordinateBits (bits marks : Nat) : Nat :=
  candidateOrderInverseBits bits marks + candidateOrderEntryBits bits marks

def candidateOrderDenominatorCap (bits marks : Nat) : Nat := 2 ^ candidateOrderIndexBits bits marks

def candidateOrderToleranceDenominator (bits marks : Nat) : Nat :=
  2 ^ (2 * candidateOrderIndexBits bits marks + 2)

def candidateOrderExponentCap (bits marks : Nat) : Nat :=
  2 ^ (affineObservationMassBits marks 0 + candidateOrderIndexBits bits marks + 1)

def candidateOrderProjectionPrecision (bits marks : Nat) : Nat :=
  affineObservationMassBits marks 0 +
    minorObservationPrecision (candidateOrderInverseBits bits marks) (candidateOrderCoordinateBits bits marks)
      (candidateOrderDimension bits).size (candidateOrderToleranceDenominator bits marks).size

/-- The solver's projection precision and three binary caps have polynomial
bit budgets in the number of marks and the field parameters. -/
theorem candidateOrderSchedule_size_bounds (bits marks : Nat) :
    let s := marks + 2 * factoringDegree bits + 10000 * factoringHeight bits + 10
    candidateOrderProjectionPrecision bits marks ≤ 32 * s ^ 4 ∧
      (candidateOrderDenominatorCap bits marks).size ≤ 5 * s ^ 4 ∧
      (candidateOrderToleranceDenominator bits marks).size ≤ 11 * s ^ 4 ∧
      (candidateOrderExponentCap bits marks).size ≤ 7 * s ^ 4 := by
  let s := marks + 2 * factoringDegree bits + 10000 * factoringHeight bits + 10
  have hsize (n : Nat) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hs : 0 < s := by dsimp [s]; omega
  have hs2 : s ≤ s ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right s hs
  have hs3 : s ^ 2 ≤ s ^ 3 := by
    rw [show s ^ 3 = s ^ 2 * s from pow_succ _ _]
    exact Nat.le_mul_of_pos_right _ hs
  have hs4 : s ^ 3 ≤ s ^ 4 := by
    rw [show s ^ 4 = s ^ 3 * s from pow_succ _ _]
    exact Nat.le_mul_of_pos_right _ hs
  have hsone : 1 ≤ s ^ 4 := by omega
  have hdim : candidateOrderDimension bits ≤ s := by
    unfold candidateOrderDimension
    dsimp [s]
    omega
  have hdsize := (hsize (candidateOrderDimension bits)).trans hdim
  have hgap : pairedUnitGapBits (factoringDegree bits) ≤ s := by
    unfold pairedUnitGapBits
    dsimp [s]
    have := hsize (factoringDegree bits + 1)
    omega
  have hmass : affineObservationMassBits marks 0 ≤ s ^ 3 := by
    have hpivot := Nat.mul_le_mul_right marks (hsize marks)
    have htail : marks.size * marks + 1 + (marks + 1).size + 2 ≤
        marks * marks + marks + 4 := by
      have := hsize (marks + 1)
      omega
    calc
      _ ≤ marks + marks * (marks * marks + marks + 4) := by
        simp only [affineObservationMassBits, Nat.add_zero]
        exact Nat.add_le_add (hsize marks) (Nat.mul_le_mul_left marks htail)
      _ ≤ (marks + 2) ^ 3 := by
        rw [show (marks + 2) ^ 3 =
            marks + marks * (marks * marks + marks + 4) + (5 * marks ^ 2 + 7 * marks + 8) by ring]
        exact Nat.le_add_right _ _
      _ ≤ s ^ 3 := Nat.pow_le_pow_left (by dsimp [s]; omega) _
  have hentry : candidateOrderEntryBits bits marks ≤ 2 * s ^ 3 := by
    have := hsize (10000 * factoringHeight bits)
    have hheight : (10000 * factoringHeight bits).size + 1 ≤ s := by dsimp [s]; omega
    unfold candidateOrderEntryBits
    omega
  have hindex : candidateOrderIndexBits bits marks ≤ 4 * s ^ 4 := by
    unfold candidateOrderIndexBits minorIndexBits
    dsimp only
    calc
      _ ≤ s * (s + 2 * s ^ 3) + s * s :=
        Nat.add_le_add (Nat.mul_le_mul hdim (Nat.add_le_add hdsize hentry)) (Nat.mul_le_mul hdim hgap)
      _ = 2 * (s ^ 2) + 2 * (s ^ 4) := by ring
      _ ≤ _ := by omega
  have hinverse : candidateOrderInverseBits bits marks ≤ 5 * s ^ 4 := by
    unfold candidateOrderInverseBits
    omega
  have hcoord : candidateOrderCoordinateBits bits marks ≤ 7 * s ^ 4 := by
    unfold candidateOrderCoordinateBits
    omega
  have htolerance : (candidateOrderToleranceDenominator bits marks).size ≤ 11 * s ^ 4 := by
    rw [candidateOrderToleranceDenominator, Nat.size_pow]
    omega
  change candidateOrderProjectionPrecision bits marks ≤ 32 * s ^ 4 ∧
    (candidateOrderDenominatorCap bits marks).size ≤ 5 * s ^ 4 ∧
    (candidateOrderToleranceDenominator bits marks).size ≤ 11 * s ^ 4 ∧
    (candidateOrderExponentCap bits marks).size ≤ 7 * s ^ 4
  refine ⟨?_, ?_, htolerance, ?_⟩
  · unfold candidateOrderProjectionPrecision minorObservationPrecision
    omega
  · rw [candidateOrderDenominatorCap, Nat.size_pow]
    omega
  · rw [candidateOrderExponentCap, Nat.size_pow]
    omega

/-- Even for a full-width mark set, the precision and cap lengths are at
most exponential in the scheduled height. -/
theorem candidateOrderSchedule_height_bounds {bits marks : Nat} (hmarks : marks ≤ factoringWidth bits) :
    let bound := 2 ^ (40000 * factoringHeight bits + 21)
    candidateOrderProjectionPrecision bits marks ≤ bound ∧
      (candidateOrderDenominatorCap bits marks).size ≤ bound ∧
      (candidateOrderToleranceDenominator bits marks).size ≤ bound ∧
      (candidateOrderExponentCap bits marks).size ≤ bound := by
  let s := marks + 2 * factoringDegree bits + 10000 * factoringHeight bits + 10
  let w := factoringWidth bits
  have hheight : 10000 * factoringHeight bits ≤ w := Nat.lt_two_pow_self.le
  have hdegree : factoringDegree bits ≤ w := calc
    _ ≤ factoringHeight bits := Nat.le_mul_of_pos_right _ (by simp [factoringLog])
    _ ≤ 10000 * factoringHeight bits := by omega
    _ ≤ w := hheight
  have hw : 1 ≤ w := Nat.pow_pos (by decide)
  have hs : s ≤ 16 * w := by
    change marks ≤ w at hmarks
    dsimp only [s]
    omega
  have hbound : 32 * s ^ 4 ≤ 2 ^ (40000 * factoringHeight bits + 21) := calc
    _ ≤ 32 * (16 * w) ^ 4 := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hs 4)
    _ = 2 ^ (40000 * factoringHeight bits + 21) := by
      rw [show 40000 * factoringHeight bits + 21 = 21 + 10000 * factoringHeight bits * 4 by omega,
        pow_add, pow_mul]
      change 32 * (16 * w) ^ 4 = 2 ^ 21 * w ^ 4
      ring
  obtain ⟨hp, hq, ht, he⟩ := candidateOrderSchedule_size_bounds bits marks
  exact ⟨hp.trans hbound,
    hq.trans ((Nat.mul_le_mul_right (s ^ 4) (by decide : 5 ≤ 32)).trans hbound),
    ht.trans ((Nat.mul_le_mul_right (s ^ 4) (by decide : 11 ≤ 32)).trans hbound),
    he.trans ((Nat.mul_le_mul_right (s ^ 4) (by decide : 7 ≤ 32)).trans hbound)⟩

def candidateOrderLogSystem (n : Nat) (fields : List Int × List Int)
    (marks : List RelationColumn) (family : AffineRelationFamily) :
    Option (AffineRelationFamily × List RelationEquation) :=
  let bits := factoringLog n
  let p := candidateOrderProjectionPrecision bits marks.length
  candidateLogSystemFromFamily n fields marks family (candidateRootRefinementSlots bits p)
    (candidateLogSeriesTerms bits p) (p + 4) (candidateLogWeightBits bits p)

/-- Compute all precision and recovery bounds from the size of the input
and the actual retained marks. -/
def recoverFactoringOrder (n target : Nat) (fields : List Int × List Int) : Option CandidateAnswer := do
  let (marks, family) ← candidateFiniteFamily n target fields
  let bits := factoringLog n
  let width := marks.length
  recoverCandidateOrderFromSystem n target (candidateOrderExponentCap bits width)
    (candidateOrderDenominatorCap bits width) (candidateOrderToleranceDenominator bits width)
    (candidateOrderLogSystem n fields marks family)

def candidateRecoveryFuel (bits : Nat) : Nat := 2 ^ (120000 * factoringScale bits)

/-- The fuel-bounded candidate uses the same finite family and exact
numerical parameters, with an explicit budget for the minor sweep. -/
def recoverFactoringOrderWithFuel (fuel : List Unit) (n target : Nat)
    (fields : List Int × List Int) : Option CandidateAnswer :=
  let bits := factoringLog n
  if candidateRecoveryFuel bits ≤ fuel.length then do
    let (marks, family) ← candidateFiniteFamilyWithFuel fuel n target fields
    let (family, rows) ← candidateOrderLogSystem n fields marks family
    let width := marks.length
    let order ← searchCandidateMinorOrdersWithFuel n target (candidateOrderExponentCap bits width)
      family rows (candidateOrderDenominatorCap bits width)
        (candidateOrderToleranceDenominator bits width) fuel
    return .inr order
  else none

theorem recoverFactoringOrderWithFuel_eq {fuel : List Unit} {n target : Nat}
    {fields : List Int × List Int}
    (hfuel : candidateRecoveryFuel (factoringLog n) ≤ fuel.length)
    (hbudget : ∀ marks family, candidateFiniteFamily n target fields = some (marks, family) →
      family.2.2.length ≤ fuel.length ∧
        minorEnumerationCalls (candidateOrderDimension (factoringLog n)) family.2.2.length ≤ fuel.length) :
    recoverFactoringOrderWithFuel fuel n target fields = recoverFactoringOrder n target fields := by
  have hd : 0 < factoringDegree (factoringLog n) := factoringDegree_pos (Nat.succ_pos _)
  have hh : factoringHeight (factoringLog n) ≤ factoringScale (factoringLog n) :=
    Nat.le_mul_of_pos_left _ hd
  have budget {c : Nat} (hc : c ≤ 120000) :
      2 ^ (c * factoringHeight (factoringLog n)) ≤ fuel.length :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hc hh)).trans hfuel
  have hfinite := candidateFiniteFamilyWithFuel_eq (fuel := fuel) (n := n) (target := target)
    (fields := fields) (budget (by decide : 1000 ≤ 120000)) (budget (by decide : 10000 ≤ 120000))
  cases hf : candidateFiniteFamily n target fields with
  | none => simp [recoverFactoringOrderWithFuel, recoverFactoringOrder, hfuel, hfinite, hf, Bind.bind, Option.bind]
  | some out =>
    obtain ⟨marks, family⟩ := out
    cases hs : candidateOrderLogSystem n fields marks family with
    | none =>
      simp [recoverFactoringOrderWithFuel, recoverFactoringOrder, recoverCandidateOrderFromSystem, hfuel, hfinite, hf, hs,
        Bind.bind, Option.bind]
    | some out =>
      obtain ⟨family', rows⟩ := out
      obtain ⟨hfamily, hlen⟩ := candidateLogSystemFromFamily_shape hs
      change family' = family at hfamily
      change rows.length = candidateOrderDimension (factoringLog n) at hlen
      subst family'
      obtain ⟨hwidth, hcalls⟩ := hbudget marks family hf
      have hcost : minorEnumerationCalls rows.length family.2.2.length ≤ fuel.length := by
        rw [hlen]
        exact hcalls
      simp only [recoverFactoringOrderWithFuel, recoverFactoringOrder, recoverCandidateOrderFromSystem,
        if_pos hfuel, hfinite, hf, hs,
        Bind.bind, Option.bind, searchCandidateMinorOrdersWithFuel_eq hwidth hcost]

theorem recoverFactoringOrder_eq_at_precision {n target : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {family : AffineRelationFamily}
    (hf : candidateFiniteFamily n target fields = some (marks, family)) :
    let bits := factoringLog n
    let width := marks.length
    recoverFactoringOrder n target fields =
      recoverCandidateOrderAtPrecision n (candidateOrderProjectionPrecision bits width)
        (candidateOrderExponentCap bits width) (candidateOrderDenominatorCap bits width)
        (candidateOrderToleranceDenominator bits width) target fields := by
  simp only [recoverFactoringOrder, candidateOrderLogSystem, recoverCandidateOrderAtPrecision,
    recoverCandidateOrder, candidateLogSystem,
    hf, Bind.bind, Option.bind]

theorem recoverFactoringOrder_verified {n target exponent : Nat} {fields : List Int × List Int}
    (h : recoverFactoringOrder n target fields = some (.inr exponent)) :
    ∃ marks family, candidateFiniteFamily n target fields = some (marks, family) ∧
      exponent ≤ candidateOrderExponentCap (factoringLog n) marks.length ∧ verifyOrder n (target, exponent) = true := by
  cases hf : candidateFiniteFamily n target fields with
  | none => simp [recoverFactoringOrder, hf, Bind.bind, Option.bind] at h
  | some out =>
    obtain ⟨marks, family⟩ := out
    rw [recoverFactoringOrder_eq_at_precision hf] at h
    unfold recoverCandidateOrderAtPrecision at h
    exact ⟨marks, family, rfl, recoverCandidateOrder_verified h⟩

theorem candidateOrderToleranceDenominator_spec (bits marks : Nat) :
    2 * candidateOrderDenominatorCap bits marks * candidateOrderDenominatorCap bits marks <
      candidateOrderToleranceDenominator bits marks := by
  let index := candidateOrderIndexBits bits marks
  have hp : 0 < (2 : Nat) ^ index := Nat.two_pow_pos _
  have he : candidateOrderToleranceDenominator bits marks = 4 * 2 ^ index * 2 ^ index := by
    change 2 ^ (2 * index + 2) = _
    rw [show 2 * index + 2 = 2 + index + index by omega, Nat.pow_add, Nat.pow_add]
  rw [he]
  change 2 * 2 ^ index * 2 ^ index < 4 * 2 ^ index * 2 ^ index
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by decide : 2 < 4) hp) hp

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

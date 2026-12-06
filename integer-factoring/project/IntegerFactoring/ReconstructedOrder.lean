/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.RationalReconstruction
import IntegerFactoring.ReconstructionAccuracy
import IntegerFactoring.RelationSystem
import IntegerFactoring.ExponentSaturation
import Mathlib.Data.ZMod.Basic

namespace IntegerFactoring

/-- A reconstructed denominator is admitted only after modular verification. -/
def reconstructVerifiedOrder (n target : ℕ) (point : ScaledRelationPoint) (maxDen toleranceDen : ℕ)
    (slots : List Bool) : Option ℕ :=
  (reconstructedExponent point.1 point.2 maxDen toleranceDen slots).elim none fun e =>
    if verifyOrder n (target, e) then some e else none

theorem reconstructVerifiedOrder_spec {n target : ℕ} {point : ScaledRelationPoint} {maxDen toleranceDen : ℕ}
    {slots : List Bool} {e : ℕ} : reconstructVerifiedOrder n target point maxDen toleranceDen slots = some e ↔
      reconstructedExponent point.1 point.2 maxDen toleranceDen slots = some e ∧ verifyOrder n (target, e) = true := by
  unfold reconstructVerifiedOrder
  cases reconstructedExponent point.1 point.2 maxDen toleranceDen slots with
  | none => simp
  | some x =>
    cases hv : verifyOrder n (target, x)
    · constructor
      · simp [hv]
      · rintro ⟨he, hs⟩
        cases he
        simp [hv] at hs
    · constructor
      · intro he
        have hx : x = e := by simpa [hv] using he
        subst e
        exact ⟨rfl, hv⟩
      · rintro ⟨he, _⟩
        cases he
        simp [hv]

theorem reconstructVerifiedOrder_pow {n target : ℕ} {point : ScaledRelationPoint} {maxDen toleranceDen : ℕ}
    {slots : List Bool} {e : ℕ} (hn : n ≠ 0)
    (h : reconstructVerifiedOrder n target point maxDen toleranceDen slots = some e) :
    0 < e ∧ target ^ e % n = 1 := by
  obtain ⟨he, hv⟩ := reconstructVerifiedOrder_spec.mp h
  exact ⟨(reconstructedExponent_sound he).1, verifyOrder_pow hn hv⟩

/-- Successful witnesses recover the exact common denominator and pass the
modular verification when that denominator is an order multiple. -/
theorem reconstructVerifiedOrder_of_vector {n target : Nat} {point : ScaledRelationPoint}
    {Q T : Nat} {rounds : List Bool} {expected : List ReconstructedFraction} (hn : n ≠ 0)
    (hvec : reconstructVector point.1 point.2 Q T rounds = some expected)
    (hpow : target ^ commonDenominator expected % n = 1) :
    reconstructVerifiedOrder n target point Q T rounds = some (commonDenominator expected) := by
  apply reconstructVerifiedOrder_spec.mpr
  refine ⟨by simp [reconstructedExponent, hvec], ?_⟩
  have hpos := commonDenominator_pos expected (reconstructVector_sound hvec).2.1
  unfold verifyOrder
  exact decide_eq_true ⟨Nat.ne_of_gt hpos, (modularPower_spec hn target _).trans hpow⟩

theorem reconstructVerifiedOrder_of_exact {n target : Nat} {point : ScaledRelationPoint}
    {Q T : Nat} {rounds : List Bool} {expected : List ReconstructedFraction}
    (hn : n ≠ 0) (hT : 2 * Q * Q < T) (hlen : point.2.length = expected.length)
    (hw : ∀ ⦃a : Int⦄ ⦃r : ReconstructedFraction⦄, (a, r) ∈ point.2.zip expected →
      r ∈ signedConvergents (signedScaleNumerator point.1 a) point.1.natAbs rounds ∧
      reconstructionPasses (signedScaleNumerator point.1 a) point.1.natAbs Q T r)
    (hpow : target ^ commonDenominator expected % n = 1) :
    reconstructVerifiedOrder n target point Q T rounds = some (commonDenominator expected) :=
  reconstructVerifiedOrder_of_vector hn (reconstructVector_exact hT hlen hw) hpow

/-- The unit-class relation supplies the exponent `2 * (multiplicity * m)`
for the reconstructed denominator LCM `m`. Enforce the candidate's cap
before executing modular verification. -/
def reconstructVerifiedUnitOrder (n target multiplicity cap : Nat) (point : ScaledRelationPoint)
    (Q T : Nat) (rounds : List Bool) : Option Nat :=
  (reconstructedExponent point.1 point.2 Q T rounds).elim none fun m =>
    let e := 2 * (multiplicity * m)
    if e ≤ cap ∧ verifyOrder n (target, e) = true then some e else none

theorem reconstructVerifiedUnitOrder_bound {n target multiplicity cap e : Nat} {point : ScaledRelationPoint}
    {Q T : Nat} {rounds : List Bool}
    (h : reconstructVerifiedUnitOrder n target multiplicity cap point Q T rounds = some e) :
    e ≤ cap ∧ verifyOrder n (target, e) = true := by
  unfold reconstructVerifiedUnitOrder at h
  cases hc : reconstructedExponent point.1 point.2 Q T rounds with
  | none => simp [hc] at h
  | some m =>
    simp only [hc, Option.elim] at h
    split at h
    · rename_i hcap
      cases h
      exact hcap
    · cases h

/-- The two squared unit relations share their neutral factor after
reduction modulo `n`. Its square is one, leaving the target order test. -/
theorem orderMultiple_of_paired_squares {n target multiplicity m : Nat} (hn : 1 < n)
    (neutral : ZMod n) (hleft : ((target : ZMod n) ^ (multiplicity * m) * neutral) ^ 2 = 1)
    (hright : neutral ^ 2 = 1) :
    target ^ (2 * (multiplicity * m)) % n = 1 := by
  have h : (target : ZMod n) ^ (2 * (multiplicity * m)) = 1 := by
    rw [Nat.mul_comm 2, pow_mul]
    simpa only [mul_pow, hright, mul_one] using hleft
  have hv := congrArg ZMod.val h
  simpa only [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] using hv

/-- The accurate rounded coefficient vector passes the unit-class exponent
test when its exact relation supplies the corresponding modular identity. -/
theorem reconstructVerifiedUnitOrder_of_legendre {n target multiplicity cap : Nat}
    {point : ScaledRelationPoint} {Q T : Nat} {rounds : List Bool} {exactValues : List ℚ}
    (hn : n ≠ 0) (hmult : 0 < multiplicity)
    (hT : 2 * Q * Q < T) (hrounds : point.1.natAbs < 2 ^ rounds.length)
    (hlen : point.2.length = exactValues.length)
    (hclose : ∀ ⦃a : Int⦄ ⦃q : ℚ⦄, (a, q) ∈ point.2.zip exactValues →
      reconstructionPasses (signedScaleNumerator point.1 a) point.1.natAbs Q T (q.num, q.den))
    (hcap : 2 * (multiplicity * commonDenominator (exactValues.map fun q => (q.num, q.den))) ≤ cap)
    (hpow : target ^ (2 * (multiplicity * commonDenominator (exactValues.map fun q => (q.num, q.den)))) % n = 1) :
    reconstructVerifiedUnitOrder n target multiplicity cap point Q T rounds =
      some (2 * (multiplicity * commonDenominator (exactValues.map fun q => (q.num, q.den)))) := by
  let xs := exactValues.map fun q => (q.num, q.den)
  let e := 2 * (multiplicity * commonDenominator xs)
  have hvec := reconstructVector_of_legendre hT hrounds hlen hclose
  have he : 0 < e := Nat.mul_pos (by decide) (Nat.mul_pos hmult
    (commonDenominator_pos xs (reconstructVector_sound hvec).2.1))
  have hv : verifyOrder n (target, e) = true :=
    decide_eq_true ⟨Nat.ne_of_gt he, (modularPower_spec hn target e).trans hpow⟩
  rw [reconstructVerifiedUnitOrder, reconstructedExponent, hvec]
  change (if e ≤ cap ∧ verifyOrder n (target, e) = true then some e else none) = some e
  rw [if_pos ⟨hcap, hv⟩]

/-- Test one rounded minor, using the free coordinates supplied by the extractor. -/
def solveRoundedOrder (n target width : ℕ) (rows : List RelationEquation) (free : List ℤ)
    (maxDen toleranceDen : ℕ) (slots : List Bool) : Option ℕ :=
  (solveRelationSystem width rows free).elim none fun point =>
    reconstructVerifiedOrder n target point maxDen toleranceDen slots

theorem solveRoundedOrder_pow {n target width : ℕ} {rows : List RelationEquation} {free : List ℤ}
    {maxDen toleranceDen : ℕ} {slots : List Bool} {e : ℕ} (hn : n ≠ 0)
    (h : solveRoundedOrder n target width rows free maxDen toleranceDen slots = some e) :
    0 < e ∧ target ^ e % n = 1 := by
  cases hs : solveRelationSystem width rows free with
  | none => simp [solveRoundedOrder, hs] at h
  | some point => exact reconstructVerifiedOrder_pow hn (by simpa [solveRoundedOrder, hs] using h)

/-- A machine-ready rounded minor with explicit column and reconstruction
schedules. An inconsistent or nonrectangular system produces no certificate. -/
def solveRoundedOrderSlots (n target : Nat) (columns : List Bool) (rows : List RelationEquation)
    (free : List Int) (maxDen toleranceDen : Nat) (rounds : List Bool) : Option Nat :=
  (solveRelationSystemSlots columns rows free).elim none fun point =>
    reconstructVerifiedOrder n target point maxDen toleranceDen rounds

theorem solveRoundedOrderSlots_eq (n target : Nat) (columns : List Bool) (rows : List RelationEquation)
    (free : List Int) (maxDen toleranceDen : Nat) (rounds : List Bool)
    (h : ∀ r ∈ rows, r.1.length = columns.length) :
    solveRoundedOrderSlots n target columns rows free maxDen toleranceDen rounds =
      solveRoundedOrder n target columns.length rows free maxDen toleranceDen rounds := by
  simp only [solveRoundedOrderSlots, solveRoundedOrder, solveRelationSystemSlots_rectangular columns rows free h]

theorem solveRoundedOrderSlots_pow {n target : Nat} {columns : List Bool} {rows : List RelationEquation}
    {free : List Int} {maxDen toleranceDen : Nat} {rounds : List Bool} {e : Nat} (hn : n ≠ 0)
    (h : solveRoundedOrderSlots n target columns rows free maxDen toleranceDen rounds = some e) :
    0 < e ∧ target ^ e % n = 1 := by
  cases hs : solveRelationSystemSlots columns rows free with
  | none => simp [solveRoundedOrderSlots, hs] at h
  | some point => exact reconstructVerifiedOrder_pow hn (by simpa [solveRoundedOrderSlots, hs] using h)

theorem solveRoundedOrderSlots_of_exact {n target : Nat} {columns : List Bool} {rows : List RelationEquation}
    {free : List Int} {Q T : Nat} {rounds : List Bool} {point : ScaledRelationPoint}
    {expected : List ReconstructedFraction} (hn : n ≠ 0)
    (hsolve : solveRelationSystemSlots columns rows free = some point)
    (hT : 2 * Q * Q < T) (hlen : point.2.length = expected.length)
    (hw : ∀ ⦃a : Int⦄ ⦃r : ReconstructedFraction⦄, (a, r) ∈ point.2.zip expected →
      r ∈ signedConvergents (signedScaleNumerator point.1 a) point.1.natAbs rounds ∧
      reconstructionPasses (signedScaleNumerator point.1 a) point.1.natAbs Q T r)
    (hpow : target ^ commonDenominator expected % n = 1) :
    solveRoundedOrderSlots n target columns rows free Q T rounds = some (commonDenominator expected) := by
  simp only [solveRoundedOrderSlots, hsolve, Option.elim]
  exact reconstructVerifiedOrder_of_exact hn hT hlen hw hpow

/-- A rounded solve with the required accuracy returns the exact order
multiple specified by the rational coefficient vector. -/
theorem solveRoundedOrderSlots_of_legendre {n target : Nat} {columns : List Bool} {rows : List RelationEquation}
    {free : List Int} {Q T : Nat} {rounds : List Bool} {point : ScaledRelationPoint}
    {exactValues : List ℚ} (hn : n ≠ 0)
    (hsolve : solveRelationSystemSlots columns rows free = some point)
    (hT : 2 * Q * Q < T) (hrounds : point.1.natAbs < 2 ^ rounds.length)
    (hlen : point.2.length = exactValues.length)
    (hclose : ∀ ⦃a : Int⦄ ⦃q : ℚ⦄, (a, q) ∈ point.2.zip exactValues →
      reconstructionPasses (signedScaleNumerator point.1 a) point.1.natAbs Q T (q.num, q.den))
    (hpow : target ^ commonDenominator (exactValues.map fun q => (q.num, q.den)) % n = 1) :
    solveRoundedOrderSlots n target columns rows free Q T rounds =
      some (commonDenominator (exactValues.map fun q => (q.num, q.den))) := by
  simp only [solveRoundedOrderSlots, hsolve, Option.elim]
  exact reconstructVerifiedOrder_of_vector hn (reconstructVector_of_legendre hT hrounds hlen hclose) hpow

/-- Solve the candidate minor and verify the capped exponent predicted by
its paired unit relation. -/
def solveRoundedUnitOrderSlots (n target multiplicity cap : Nat) (columns : List Bool)
    (rows : List RelationEquation) (free : List Int) (Q T : Nat) (rounds : List Bool) : Option Nat :=
  (solveRelationSystemSlots columns rows free).elim none fun point =>
    reconstructVerifiedUnitOrder n target multiplicity cap point Q T rounds

theorem solveRoundedUnitOrderSlots_bound {n target multiplicity cap e : Nat} {columns : List Bool}
    {rows : List RelationEquation} {free : List Int} {Q T : Nat} {rounds : List Bool}
    (h : solveRoundedUnitOrderSlots n target multiplicity cap columns rows free Q T rounds = some e) :
    e ≤ cap ∧ verifyOrder n (target, e) = true := by
  cases hs : solveRelationSystemSlots columns rows free with
  | none => simp [solveRoundedUnitOrderSlots, hs] at h
  | some point => exact reconstructVerifiedUnitOrder_bound (by simpa [solveRoundedUnitOrderSlots, hs] using h)

theorem solveRoundedUnitOrderSlots_of_paired_squares {n target multiplicity cap : Nat}
    {columns : List Bool} {rows : List RelationEquation} {free : List Int}
    {point : ScaledRelationPoint} {Q T : Nat} {rounds : List Bool} {exactValues : List ℚ}
    (hn : 1 < n) (hmult : 0 < multiplicity)
    (hsolve : solveRelationSystemSlots columns rows free = some point)
    (hT : 2 * Q * Q < T) (hrounds : point.1.natAbs < 2 ^ rounds.length)
    (hlen : point.2.length = exactValues.length)
    (hclose : ∀ ⦃a : Int⦄ ⦃q : ℚ⦄, (a, q) ∈ point.2.zip exactValues →
      reconstructionPasses (signedScaleNumerator point.1 a) point.1.natAbs Q T (q.num, q.den))
    (hcap : 2 * (multiplicity * commonDenominator (exactValues.map fun q => (q.num, q.den))) ≤ cap)
    (neutral : ZMod n)
    (hleft : ((target : ZMod n) ^ (multiplicity * commonDenominator (exactValues.map fun q => (q.num, q.den))) *
      neutral) ^ 2 = 1) (hright : neutral ^ 2 = 1) :
    solveRoundedUnitOrderSlots n target multiplicity cap columns rows free Q T rounds =
      some (2 * (multiplicity * commonDenominator (exactValues.map fun q => (q.num, q.den)))) := by
  simp only [solveRoundedUnitOrderSlots, hsolve, Option.elim]
  exact reconstructVerifiedUnitOrder_of_legendre (by omega) hmult hT hrounds hlen hclose hcap
    (orderMultiple_of_paired_squares hn neutral hleft hright)

/-- Try a logarithmic system on a prepared family, lift to the retained
marks, then reconstruct and verify its order certificate. -/
def solveAffineRoundedOrder (n target : ℕ) (fam : AffineRelationFamily) (rows : List RelationEquation)
    (free : List ℤ) (maxDen toleranceDen : ℕ) (slots : List Bool) : Option ℕ :=
  (solveRestrictedRelation fam rows free).elim none fun point =>
    reconstructVerifiedOrder n target point maxDen toleranceDen slots

theorem solveAffineRoundedOrder_pow {n target : ℕ} {fam : AffineRelationFamily} {rows : List RelationEquation}
    {free : List ℤ} {maxDen toleranceDen : ℕ} {slots : List Bool} {e : ℕ} (hn : n ≠ 0)
    (h : solveAffineRoundedOrder n target fam rows free maxDen toleranceDen slots = some e) :
    0 < e ∧ target ^ e % n = 1 := by
  cases hs : solveRestrictedRelation fam rows free with
  | none => simp [solveAffineRoundedOrder, hs] at h
  | some point => exact reconstructVerifiedOrder_pow hn (by simpa [solveAffineRoundedOrder, hs] using h)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

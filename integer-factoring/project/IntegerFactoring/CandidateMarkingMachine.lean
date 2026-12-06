/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateMarking
import IntegerFactoring.AffineRelationMachine
import IntegerFactoring.DyadicRoundingMachine
import IntegerFactoring.PolynomialValuesMachine
import IntegerFactoring.FactoringParametersMachine
import IntegerFactoring.PresieveMachine
import IntegerFactoring.RelationColumnsMachine

namespace IntegerFactoring

open Groundwork

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem candidateSieveModulus_polyT :
    PolyT (fun p : Nat × (List Int × List Int) => candidateSieveModulus p.1 p.2) := by
  let P := Nat × (List Int × List Int)
  let base (p : P) := Int.ofNat (factoringRootBase p.1)
  have hn : PolyT (fun p : P => p.1) := PolyT.fst PolyT.id'
  have hb : PolyT base := PolyT.natCast (PolyT.comp factoringRootBase_polyT hn)
  have hleft : PolyT (fun p : P => polynomialValue (base p) p.2.1) :=
    PolyT.comp (g := fun p : P => (base p, p.2.1)) polynomialValue_polyT (PolyT.prodMk hb (by fun_prop))
  have hright : PolyT (fun p : P => polynomialValue (base p) p.2.2) :=
    PolyT.comp (g := fun p : P => (base p, p.2.2)) polynomialValue_polyT (PolyT.prodMk hb (by fun_prop))
  have ha := PolyT.natAbs (PolyT.comp floorDivNat_polyT (PolyT.prodMk hleft hn))
  have hb' := PolyT.natAbs (PolyT.comp floorDivNat_polyT (PolyT.prodMk hright hn))
  exact (PolyT.mul ha hb').congr (fun p => by simp only [candidateSieveModulus, floorDivNat_spec, base])

private theorem candidateFactorBaseWithFuel_polyT :
    PolyT (fun p : List Unit × Nat × Nat => candidateFactorBaseWithFuel p.1 p.2.1 p.2.2) := by
  let P := List Unit × Nat × Nat
  let Q := P × Nat
  let upper (p : P) := factoringTargetBound (factoringLog p.2.1)
  let lead (p : P) := factoringLeadingCoefficient p.2.1
  have input := PolyT.id' (α := P)
  have number := PolyT.fst (PolyT.snd input)
  have hu : PolyT upper := PolyT.comp (f := fun n : Nat => factoringTargetBound (factoringLog n)) factoringTargetBound_polyT number
  have hl : PolyT lead := PolyT.comp factoringLeadingCoefficient_polyT number
  have hprimes : PolyT (fun p : P => factoringPrimesThrough (p.1.take (upper p)).length) :=
    PolyT.comp (f := fun xs : List Unit => factoringPrimesThrough xs.length)
      factoringPrimesThrough_polyT (PolyT.take hu (PolyT.fst input))
  have tick := PolyT.id' (α := Q)
  have context := PolyT.fst tick
  have prime := PolyT.snd tick
  have hdiv := PolyT.mod (PolyT.snd (PolyT.snd context)) prime
  have hgcd : PolyT (fun q : Q => q.2.gcd (lead q.1 * q.1.2.1)) :=
    PolyT.comp gcd_polyT (PolyT.prodMk prime
      (PolyT.mul (PolyT.comp hl context) (PolyT.fst (PolyT.snd context))))
  have hf := PolyT.decide_and (PolyT.decide_lt (PolyT.comp hu context) (PolyT.mul prime prime))
    (PolyT.decide_and (PolyT.decide_ne hdiv (PolyT.const 0)) (PolyT.decide_eq hgcd (PolyT.const 1)))
  exact (PolyT.filter (f := fun (p : P) q => decide (upper p < q * q ∧ p.2.2 % q ≠ 0 ∧
    q.gcd (lead p * p.2.1) = 1)) hf hprimes).congr
    (fun p => by simp only [candidateFactorBaseWithFuel, upper, lead, Nat.pow_two, Nat.Coprime])

private theorem inMarkCell_polyT :
    PolyT (fun p : Nat × Nat × Nat × Nat × Nat × Nat × Nat =>
      inMarkCell p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) := by
  unfold inMarkCell
  fun_prop

private theorem inCandidateGrid_polyT :
    PolyT (fun p : List Unit × Nat × Nat × Nat => inCandidateGrid p.1.length p.2.1 p.2.2.1 p.2.2.2) := by
  let P := List Unit × Nat × Nat × Nat
  let Q := P × Nat
  have hf : PolyT (fun p : P => inMarkCell 3 4 p.2.2.1 0 1 p.2.1 p.2.2.2) :=
    PolyT.comp (g := fun p : P => (3, 4, p.2.2.1, 0, 1, p.2.1, p.2.2.2)) inMarkCell_polyT (by dsimp [P]; fun_prop)
  have hleft : PolyT (fun q : Q =>
      inMarkCell (2 * q.2 + 1) (4 * q.1.1.length) q.1.2.2.1 1 2 q.1.2.1 q.1.2.2.2) :=
    PolyT.comp (g := fun q : Q => (2*q.2+1, 4*q.1.1.length, q.1.2.2.1, 1, 2, q.1.2.1, q.1.2.2.2)) inMarkCell_polyT (by dsimp [Q, P]; fun_prop)
  have hright : PolyT (fun q : Q =>
      inMarkCell (2 * q.2 + 2) (4 * q.1.1.length) q.1.2.2.1 1 2 q.1.2.1 q.1.2.2.2) :=
    PolyT.comp (g := fun q : Q => (2*q.2+2, 4*q.1.1.length, q.1.2.2.1, 1, 2, q.1.2.1, q.1.2.2.2)) inMarkCell_polyT (by dsimp [Q, P]; fun_prop)
  exact PolyT.or' hf (PolyT.any (PolyT.or' hleft hright)
    (PolyT.range (Unary.of_length (by fun_prop))))

private theorem candidateMarkPointsWithFuel_polyT :
    PolyT (fun p : List Unit × Nat × Nat => candidateMarkPointsWithFuel p.1 p.2.1 p.2.2) := by
  let P := List Unit × Nat × Nat
  let Q := P × Nat
  let d (p : P) := List.replicate (factoringDegree (factoringLog p.2.1)) ()
  let width (p : P) := factoringWidth (factoringLog p.2.1)
  let iw (p : P) := candidateInverseGridWidth (factoringLog p.2.1)
  let base (p : P) := factoringRootBase p.2.1
  let dist (q : Q) := baseDistance q.2 (base q.1)
  have hn : PolyT (fun p : P => p.2.1) := by fun_prop
  have hd : PolyT d := factoringInputDegree_unary.comp hn
  have hw : PolyT width := PolyT.comp (f := fun n : Nat => factoringWidth (factoringLog n)) factoringInputWidth_polyT hn
  have hi : PolyT iw :=
    PolyT.comp (f := fun n : Nat => 2 ^ (3 * factoringHeight (factoringLog n))) (PolyT.two_pow ((Unary.const 3).mul factoringInputHeight_unary)) hn
  have hb : PolyT base := PolyT.comp factoringRootBase_polyT hn
  have hr : PolyT (fun p : P => List.range' 1 (p.1.take (width p)).length) :=
    PolyT.comp (f := fun xs : List Unit => List.range' 1 xs.length) (g := fun p : P => p.1.take (width p)) rangeOne_polyT (PolyT.take hw (by fun_prop))
  have hgrid : PolyT (fun q : Q => inCandidateGrid (d q.1).length (width q.1) (iw q.1) q.2) :=
    PolyT.comp (g := fun q : Q => (d q.1, width q.1, iw q.1, q.2)) inCandidateGrid_polyT (by dsimp [Q, P]; fun_prop)
  have hdist : PolyT dist := by
    have a : PolyT (fun q : Q => q.2) := PolyT.snd PolyT.id'
    have b : PolyT (fun q : Q => base q.1) := PolyT.comp hb (PolyT.fst PolyT.id')
    exact (PolyT.add (PolyT.sub a b) (PolyT.sub b a)).congr (fun _ => rfl)
  have hgcd₁ : PolyT (fun q : Q => (dist q).gcd q.1.2.2) :=
    PolyT.comp gcd_polyT (PolyT.prodMk hdist (by dsimp [Q, P]; fun_prop))
  have hgcd₂ : PolyT (fun q : Q => (dist q).gcd q.1.2.1) :=
    PolyT.comp gcd_polyT (PolyT.prodMk hdist (by dsimp [Q, P]; fun_prop))
  have hcop : PolyT (fun q : Q => decide ((dist q).gcd q.1.2.2 = 1 ∧ (dist q).gcd q.1.2.1 = 1)) :=
    PolyT.decide_and (PolyT.decide_eq hgcd₁ (PolyT.const 1))
      (PolyT.decide_eq hgcd₂ (PolyT.const 1))
  exact (PolyT.filter (f := fun (p : P) a => inCandidateGrid (d p).length (width p) (iw p) a && decide ((dist (p,a)).gcd p.2.2 = 1 ∧ (dist (p,a)).gcd p.2.1 = 1)) (PolyT.and' hgrid hcop) hr).congr
    (fun p => by simp only [candidateMarkPointsWithFuel, width, dist, base, d, iw, List.length_replicate,
      Nat.Coprime])

attribute [local irreducible] candidateMarkPointsWithFuel candidateSieveModulus candidateFactorBaseWithFuel

private theorem candidateRelationColumnsWithFuel_polyT :
    PolyT (fun p : List Unit × Nat × Nat × (List Int × List Int) × List Nat =>
      candidateRelationColumnsWithFuel p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let P := List Unit × Nat × Nat × (List Int × List Int) × List Nat
  have hpoints : PolyT (fun p : P => candidateMarkPointsWithFuel p.1 p.2.1 p.2.2.1) :=
    PolyT.comp (f := fun p : List Unit × Nat × Nat => candidateMarkPointsWithFuel p.1 p.2.1 p.2.2) (g := fun p : P => (p.1, p.2.1, p.2.2.1)) candidateMarkPointsWithFuel_polyT (PolyT.prodMk (PolyT.fst PolyT.id') (PolyT.prodMk (PolyT.fst (PolyT.snd PolyT.id')) (PolyT.fst (PolyT.snd (PolyT.snd PolyT.id')))))
  have hi : PolyT (fun p : P => (candidateMarkPointsWithFuel p.1 p.2.1 p.2.2.1).map Int.ofNat) :=
    PolyT.map (PolyT.natCast (PolyT.snd PolyT.id')) hpoints
  have hcol := PolyT.comp (f := fun p : MarkingParameters × List Int => binaryRelationColumns p.1 p.2) (g := fun p : P => ((p.2.2.2.1.1, p.2.2.2.1.2, p.2.2.2.2, p.2.2.2.2), (candidateMarkPointsWithFuel p.1 p.2.1 p.2.2.1).map Int.ofNat)) binaryRelationColumns_polyT (PolyT.prodMk
    (show PolyT (fun p : P => (p.2.2.2.1.1, p.2.2.2.1.2, p.2.2.2.2, p.2.2.2.2)) by fun_prop) hi)
  have hb : PolyT (fun q : P × RelationColumn => factoringLog q.1.2.1) :=
    PolyT.comp (g := fun q : P × RelationColumn => q.1.2.1) factoringLog_unary.poly (by dsimp [P]; fun_prop)
  exact PolyT.filter (PolyT.decide_le (by fun_prop) hb) hcol

private theorem cleanIncidenceKeysWithFuel_polyT :
    PolyT (fun p : List Unit × (List Int × List Int) × List Nat =>
      cleanIncidenceKeysWithFuel p.1 p.2.1 p.2.2) := by
  let P := List Unit × (List Int × List Int) × List Nat
  let Q := P × Nat
  let R := Q × Nat
  let value (r : R) := polynomialValueDerivative (Int.ofNat r.2) r.1.1.2.1.1
  let other (r : R) := polynomialValue (Int.ofNat r.2) r.1.1.2.1.2
  have tick := PolyT.id' (α := Q)
  have hr : PolyT (fun q : Q => cappedRange q.1.1 q.2) :=
    PolyT.comp (f := fun p : List Unit × Nat => cappedRange p.1 p.2) (g := fun q : Q => (q.1.1, q.2)) cappedRange_polyT (PolyT.prodMk (PolyT.fst (PolyT.fst tick)) (PolyT.snd tick))
  have input := PolyT.id' (α := R)
  have prime := PolyT.snd (PolyT.fst input)
  have point := PolyT.natCast (PolyT.snd input)
  have fields := PolyT.fst (PolyT.snd (PolyT.fst (PolyT.fst input)))
  have hv : PolyT value := PolyT.comp (f := fun p : Int × List Int => polynomialValueDerivative p.1 p.2) (g := fun r : R => (Int.ofNat r.2, r.1.1.2.1.1)) polynomialValueDerivative_polyT (PolyT.prodMk point (PolyT.fst fields))
  have ho : PolyT other := PolyT.comp (f := fun p : Int × List Int => polynomialValue p.1 p.2) (g := fun r : R => (Int.ofNat r.2, r.1.1.2.1.2)) polynomialValue_polyT (PolyT.prodMk point (PolyT.snd fields))
  have hmod {f : R → Int} (hf : PolyT f) :
      PolyT (fun r : R => f r % Int.ofNat r.1.2) :=
    PolyT.comp (f := fun p : Int × Nat => p.1 % Int.ofNat p.2) (g := fun r : R => (f r, r.1.2)) signedRemainder_polyT (PolyT.prodMk hf prime)
  have hleft := PolyT.decide_eq (hmod (PolyT.fst hv)) (PolyT.const 0)
  have hderivative := PolyT.decide_ne (hmod (PolyT.snd hv)) (PolyT.const 0)
  have hright := PolyT.decide_ne (hmod ho) (PolyT.const 0)
  let key (q : Q) (r : Nat) : Option IncidenceKey :=
    if (value (q, r)).1 % Int.ofNat q.2 = 0 ∧ (value (q, r)).2 % Int.ofNat q.2 ≠ 0 ∧
      other (q, r) % Int.ofNat q.2 ≠ 0 then some (q.2, Int.ofNat r) else none
  have hstep : PolyT (fun r : R => key r.1 r.2) :=
    PolyT.ite' (PolyT.decide_and hleft (PolyT.decide_and hderivative hright))
      (PolyT.some' (PolyT.prodMk prime point)) (PolyT.const none)
  have hkeys := PolyT.filterMap (f := key) hstep hr
  exact PolyT.flatMap (f := fun (p : P) q => (cappedRange p.1 q).filterMap (key (p, q)))
    hkeys (PolyT.snd (PolyT.snd PolyT.id'))

theorem candidateMarkedRowsWithFuel_polyT :
    PolyT (fun p : List Unit × Nat × Nat × (List Int × List Int) =>
      candidateMarkedRowsWithFuel p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := List Unit × Nat × Nat × (List Int × List Int)
  let sieve (p : P) := candidateSieveModulus p.2.1 p.2.2.2
  let bases (p : P) := candidateFactorBaseWithFuel p.1 p.2.1 (sieve p)
  let left (p : P) := cleanIncidenceKeysWithFuel p.1 p.2.2.2 (bases p)
  let right (p : P) := cleanIncidenceKeysWithFuel p.1 p.2.2.2.swap (bases p)
  let marks (p : P) := candidateRelationColumnsWithFuel p.1 p.2.1 (sieve p) p.2.2.2 (bases p)
  have input := PolyT.id' (α := P)
  have fuel := PolyT.fst input
  have number := PolyT.fst (PolyT.snd input)
  have fields := PolyT.snd (PolyT.snd (PolyT.snd input))
  have swapped := PolyT.prodMk (PolyT.snd fields) (PolyT.fst fields)
  have hs : PolyT sieve := PolyT.comp (g := fun p : P => (p.2.1, p.2.2.2)) candidateSieveModulus_polyT (PolyT.prodMk number fields)
  have hb : PolyT bases := PolyT.comp (g := fun p : P => (p.1, p.2.1, sieve p)) candidateFactorBaseWithFuel_polyT (PolyT.prodMk fuel (PolyT.prodMk number hs))
  have hl : PolyT left := PolyT.comp (f := fun p : List Unit × (List Int × List Int) × List Nat => cleanIncidenceKeysWithFuel p.1 p.2.1 p.2.2) (g := fun p : P => (p.1, p.2.2.2, bases p)) cleanIncidenceKeysWithFuel_polyT (PolyT.prodMk fuel (PolyT.prodMk fields hb))
  have hr : PolyT right := PolyT.comp (f := fun p : List Unit × (List Int × List Int) × List Nat => cleanIncidenceKeysWithFuel p.1 p.2.1 p.2.2) (g := fun p : P => (p.1, p.2.2.2.swap, bases p)) cleanIncidenceKeysWithFuel_polyT (PolyT.prodMk fuel (PolyT.prodMk swapped hb))
  have hm : PolyT marks := PolyT.comp candidateRelationColumnsWithFuel_polyT (PolyT.prodMk fuel
    (PolyT.prodMk number (PolyT.prodMk hs (PolyT.prodMk fields hb))))
  have hd : PolyT (fun p : P => factoringDegree (factoringLog p.2.1)) :=
    PolyT.comp (f := fun n : Nat => factoringDegree (factoringLog n)) factoringInputDegree_unary.poly number
  have htarget := PolyT.fst (PolyT.snd (PolyT.snd input))
  have tick := PolyT.id' (α := P × IncidenceKey)
  have key := PolyT.snd tick
  have keyTarget := PolyT.comp (f := fun p : P => p.2.2.1) htarget (PolyT.fst tick)
  have hmatch := PolyT.beq' (PolyT.fst key) keyTarget
  have hgate := PolyT.decide_and (PolyT.decide_mem htarget hb)
    (PolyT.decide_eq (PolyT.length (PolyT.filter (f := fun (p : P) (k : IncidenceKey) => k.1 == p.2.2.1)
      hmatch hl)) hd)
  have hleft : PolyT (fun p : P => (left p).map fun key => (key, if key.1 = p.2.2.1 then (1 : Int) else 0)) :=
    PolyT.map (f := fun (p : P) (k : IncidenceKey) => (k, if k.1 = p.2.2.1 then (1 : Int) else 0))
      (PolyT.prodMk key (PolyT.ite' (PolyT.decide_eq (PolyT.fst key) keyTarget) (PolyT.const 1) (PolyT.const 0))) hl
  have hright : PolyT (fun p : P => (right p).map fun key => (key, (0 : Int))) :=
    PolyT.map (f := fun (_ : P) (k : IncidenceKey) => (k, (0 : Int))) (PolyT.prodMk key (PolyT.const 0)) hr
  have hones : PolyT (fun p : P => List.replicate (marks p).length (1 : Int)) :=
    (PolyT.map (f := fun (_ : P) (_ : RelationColumn) => (1 : Int)) (PolyT.const 1) hm).congr
      (fun _ => List.map_const')
  have hrows := PolyT.comp finiteRelationEquations_polyT (PolyT.prodMk hm (PolyT.prodMk hleft hright))
  have hall := PolyT.cons' (PolyT.prodMk hones (PolyT.const (0 : Int))) hrows
  exact PolyT.ite' hgate (PolyT.some' (PolyT.prodMk hm hall)) (PolyT.const none)

theorem candidateFiniteFamilyWithFuel_polyT :
    PolyT (fun p : List Unit × Nat × Nat × (List Int × List Int) =>
      candidateFiniteFamilyWithFuel p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := List Unit × Nat × Nat × (List Int × List Int)
  let Q := P × List RelationColumn × List RelationEquation
  have hs : PolyT (fun q : Q => q.2.1.map fun _ => false) :=
    PolyT.map (PolyT.const false) (by fun_prop)
  have hfamily : PolyT (fun q : Q => buildAffineRelationFamilySlots (q.2.1.map fun _ => false) q.2.2) :=
    PolyT.comp buildAffineRelationFamilySlots_polyT (PolyT.prodMk hs (by fun_prop))
  have hret : PolyT (fun q : Q × AffineRelationFamily => (q.1.2.1, q.2)) := by dsimp [Q, P]; fun_prop
  exact (PolyT.optionBind (f := fun (_ : P) (mr : List RelationColumn × List RelationEquation) => (buildAffineRelationFamilySlots (mr.1.map fun _ => false) mr.2).map (fun family => (mr.1, family))) (PolyT.optionMap (f := fun (q : Q) (family : AffineRelationFamily) => (q.2.1, family)) hret hfamily) candidateMarkedRowsWithFuel_polyT).congr
    (fun p => by
      unfold candidateFiniteFamilyWithFuel
      cases h : candidateMarkedRowsWithFuel p.1 p.2.1 p.2.2.1 p.2.2.2 with
      | none => rfl
      | some mr =>
        rcases mr with ⟨cols, rows⟩
        simp only [Option.bind_some, Option.map_eq_bind, Function.comp_def]
        rfl)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

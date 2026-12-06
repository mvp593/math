/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateLogSystemMachine
import IntegerFactoring.CandidateMarkingMachine
import IntegerFactoring.CandidateOrderSchedule
import IntegerFactoring.CandidateMinorMachine

namespace IntegerFactoring

open Groundwork

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev RecoveryScheduleInput := Nat × List RelationColumn

private theorem unarySize {α : Type} [Enc α] {f : α → Nat} (hf : Unary f) :
    Unary (fun x => (f x).size) :=
  Unary.of_le hf (PolyT.size' hf.poly) (fun _ => Nat.size_le.mpr Nat.lt_two_pow_self)

private theorem scheduleDegree_unary :
    Unary (fun p : RecoveryScheduleInput => factoringDegree (factoringLog p.1)) :=
  factoringInputDegree_unary.comp (by fun_prop)

private theorem scheduleHeight_unary :
    Unary (fun p : RecoveryScheduleInput => factoringHeight (factoringLog p.1)) :=
  factoringInputHeight_unary.comp (by fun_prop)

private theorem scheduleDimension_unary :
    Unary (fun p : RecoveryScheduleInput => candidateOrderDimension (factoringLog p.1)) := by
  have hd := scheduleDegree_unary
  have hp := Unary.of_le hd (PolyT.sub hd.poly (PolyT.const 1)) (fun _ => Nat.sub_le ..)
  exact (Unary.const 2).mul hp

private theorem scheduleMass_unary :
    Unary (fun p : RecoveryScheduleInput => affineObservationMassBits p.2.length 0) := by
  have hw : Unary (fun p : RecoveryScheduleInput => p.2.length) := Unary.of_length (by fun_prop)
  have hs := unarySize hw
  have hp := ((hs.add (Unary.const 0)).mul hw).add (Unary.const 1)
  exact hs.add (hw.mul ((hp.add (unarySize (hw.add (Unary.const 1)))).add (Unary.const 2)))

private theorem scheduleEntry_unary :
    Unary (fun p : RecoveryScheduleInput => candidateOrderEntryBits (factoringLog p.1) p.2.length) :=
  scheduleMass_unary.add ((unarySize ((Unary.const 10000).mul scheduleHeight_unary)).add (Unary.const 1))

private theorem scheduleIndex_unary :
    Unary (fun p : RecoveryScheduleInput => candidateOrderIndexBits (factoringLog p.1) p.2.length) := by
  have hd := scheduleDimension_unary
  have hg := ((Unary.const 2).mul (unarySize (scheduleDegree_unary.add (Unary.const 1)))).add (Unary.const 3)
  exact (hd.mul ((unarySize hd).add scheduleEntry_unary)).add (hd.mul hg)

private theorem scheduleToleranceExponent_unary :
    Unary (fun p : RecoveryScheduleInput => 2 * candidateOrderIndexBits (factoringLog p.1) p.2.length + 2) :=
  ((Unary.const 2).mul scheduleIndex_unary).add (Unary.const 2)

private theorem scheduleToleranceSize_unary :
    Unary (fun p : RecoveryScheduleInput => (candidateOrderToleranceDenominator (factoringLog p.1) p.2.length).size) :=
  (scheduleToleranceExponent_unary.add (Unary.const 1)).congr (fun p => by
    simp only [candidateOrderToleranceDenominator, Nat.size_pow])

private theorem schedulePrecision_unary :
    Unary (fun p : RecoveryScheduleInput => candidateOrderProjectionPrecision (factoringLog p.1) p.2.length) := by
  have hd := unarySize scheduleDimension_unary
  have hi := hd.add scheduleIndex_unary
  have hc := hi.add scheduleEntry_unary
  exact scheduleMass_unary.add (((hi.add (hd.add hc)).add (Unary.const 2)).add scheduleToleranceSize_unary)

private theorem candidateOrderLogSystem_polyT :
    PolyT (fun p : RecoveryScheduleInput × (List Int × List Int) × AffineRelationFamily =>
      candidateOrderLogSystem p.1.1 p.2.1 p.1.2 p.2.2) := by
  let P := RecoveryScheduleInput × (List Int × List Int) × AffineRelationFamily
  let pbits (p : P) := candidateOrderProjectionPrecision (factoringLog p.1.1) p.1.2.length
  let bits (p : P) := factoringLog p.1.1
  have hid := PolyT.id' (α := P)
  have ht := PolyT.fst hid
  have hp : Unary pbits := schedulePrecision_unary.comp ht
  have hh := scheduleHeight_unary.comp ht
  have hd := scheduleDegree_unary.comp ht
  have hrefine : PolyT (fun p : P => candidateRootRefinementSlots (bits p) (pbits p)) :=
    boolSlots_polyT (((Unary.const 9905).mul hh).add (hp.add (Unary.const 5)))
  have hterms : PolyT (fun p : P => List.replicate (candidateLogSeriesTerms (bits p) (pbits p)) true) :=
    boolSlots_polyT ((unarySize (((Unary.const 10000).mul hh).add (Unary.const 3))).add (hp.add (Unary.const 5)))
  have hlog : PolyT (fun p : P => List.replicate (pbits p + 4) true) :=
    boolSlots_polyT (hp.add (Unary.const 4))
  have hweight : PolyT (fun p : P => List.replicate (candidateLogWeightBits (bits p) (pbits p)) true) :=
    boolSlots_polyT (((hp.add (Unary.const 3)).add (unarySize hd)).add
      (unarySize ((Unary.const 10000).mul hh)))
  have hi : PolyT (fun p : P =>
    ((p.1.1, p.2.1, p.1.2, candidateRootRefinementSlots (bits p) (pbits p),
      List.replicate (candidateLogSeriesTerms (bits p) (pbits p)) true, List.replicate (pbits p + 4) true,
      List.replicate (candidateLogWeightBits (bits p) (pbits p)) true), p.2.2)) :=
    PolyT.prodMk (PolyT.prodMk (PolyT.fst ht) (PolyT.prodMk (PolyT.fst (PolyT.snd hid))
      (PolyT.prodMk (PolyT.snd ht) (PolyT.prodMk hrefine (PolyT.prodMk hterms (PolyT.prodMk hlog hweight))))))
      (PolyT.snd (PolyT.snd hid))
  apply (PolyT.comp candidateLogSystemFromFamily_polyT hi).congr
  intro p
  simp only [candidateOrderLogSystem, List.length_replicate, bits, pbits]

theorem recoverFactoringOrderWithFuel_polyT :
    PolyT (fun p : (List Unit × Nat × Nat) × (List Int × List Int) =>
      recoverFactoringOrderWithFuel p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  let P := (List Unit × Nat × Nat) × (List Int × List Int)
  let Q := P × List RelationColumn × AffineRelationFamily
  let R := Q × AffineRelationFamily × List RelationEquation
  let bits (r : R) := factoringLog r.1.1.1.2.1
  let marks (r : R) := r.1.2.1.length
  let solve (r : R) := searchCandidateMinorOrdersWithFuel r.1.1.1.2.1 r.1.1.1.2.2
    (candidateOrderExponentCap (bits r) (marks r)) r.2.1 r.2.2
    (candidateOrderDenominatorCap (bits r) (marks r))
    (candidateOrderToleranceDenominator (bits r) (marks r)) r.1.1.1.1
  let logarithms (q : Q) := candidateOrderLogSystem q.1.1.2.1 q.1.2 q.2.1 q.2.2
  let family (p : P) := candidateFiniteFamilyWithFuel p.1.1 p.1.2.1 p.1.2.2 p.2
  have hr := PolyT.id' (α := R)
  have hq := PolyT.fst hr
  have hp := PolyT.fst hq
  have hargs := PolyT.fst hp
  have hn := PolyT.fst (PolyT.snd hargs)
  have ha := PolyT.snd (PolyT.snd hargs)
  have hmr := PolyT.fst (PolyT.snd hq)
  have hnr : PolyT (fun r : R => (r.1.1.1.2.1, r.1.2.1)) := PolyT.prodMk hn hmr
  have hexp : PolyT (fun r : R => candidateOrderExponentCap (bits r) (marks r)) := by
    have cap : PolyT (fun p : RecoveryScheduleInput =>
        candidateOrderExponentCap (factoringLog p.1) p.2.length) :=
      PolyT.two_pow ((scheduleMass_unary.add scheduleIndex_unary).add (Unary.const 1))
    exact PolyT.comp (f := fun p : RecoveryScheduleInput => candidateOrderExponentCap (factoringLog p.1) p.2.length) (g := fun r : R => (r.1.1.1.2.1, r.1.2.1)) cap hnr
  have hden : PolyT (fun r : R => candidateOrderDenominatorCap (bits r) (marks r)) := by
    have cap : PolyT (fun p : RecoveryScheduleInput =>
        candidateOrderDenominatorCap (factoringLog p.1) p.2.length) := PolyT.two_pow scheduleIndex_unary
    exact PolyT.comp (f := fun p : RecoveryScheduleInput => candidateOrderDenominatorCap (factoringLog p.1) p.2.length)
      (g := fun r : R => (r.1.1.1.2.1, r.1.2.1)) cap hnr
  have htol : PolyT (fun r : R => candidateOrderToleranceDenominator (bits r) (marks r)) := by
    have cap : PolyT (fun p : RecoveryScheduleInput =>
        candidateOrderToleranceDenominator (factoringLog p.1) p.2.length) := PolyT.two_pow scheduleToleranceExponent_unary
    exact PolyT.comp (f := fun p : RecoveryScheduleInput => candidateOrderToleranceDenominator (factoringLog p.1) p.2.length)
      (g := fun r : R => (r.1.1.1.2.1, r.1.2.1)) cap hnr
  have hsearch : PolyT solve := PolyT.comp searchCandidateMinorOrdersWithFuel_polyT
    (PolyT.prodMk (PolyT.prodMk hn (PolyT.prodMk ha hexp))
      (PolyT.prodMk (PolyT.fst (PolyT.snd hr)) (PolyT.prodMk (PolyT.snd (PolyT.snd hr))
        (PolyT.prodMk hden (PolyT.prodMk htol (PolyT.fst hargs))))))
  have hq' := PolyT.id' (α := Q)
  have hp' := PolyT.fst hq'
  have hlog : PolyT logarithms := by
    have input : PolyT (fun q : Q => ((q.1.1.2.1, q.2.1), q.1.2, q.2.2)) :=
      PolyT.prodMk (PolyT.prodMk (PolyT.fst (PolyT.snd (PolyT.fst hp'))) (PolyT.fst (PolyT.snd hq')))
        (PolyT.prodMk (PolyT.snd hp') (PolyT.snd (PolyT.snd hq')))
    exact PolyT.comp (f := fun p : RecoveryScheduleInput × (List Int × List Int) × AffineRelationFamily =>
      candidateOrderLogSystem p.1.1 p.2.1 p.1.2 p.2.2)
      (g := fun q : Q => ((q.1.1.2.1, q.2.1), q.1.2, q.2.2)) candidateOrderLogSystem_polyT input
  have hid := PolyT.id' (α := P)
  have hfam : PolyT family := by
    have input : PolyT (fun p : P => (p.1.1, p.1.2.1, p.1.2.2, p.2)) :=
      PolyT.prodMk (PolyT.fst (PolyT.fst hid)) (PolyT.prodMk (PolyT.fst (PolyT.snd (PolyT.fst hid)))
        (PolyT.prodMk (PolyT.snd (PolyT.snd (PolyT.fst hid))) (PolyT.snd hid)))
    exact PolyT.comp (f := fun p : List Unit × Nat × Nat × (List Int × List Int) =>
      candidateFiniteFamilyWithFuel p.1 p.2.1 p.2.2.1 p.2.2.2)
      (g := fun p : P => (p.1.1, p.1.2.1, p.1.2.2, p.2)) candidateFiniteFamilyWithFuel_polyT input
  have hscale := factoringInputScale_unary.comp (PolyT.fst (PolyT.snd (PolyT.fst hid)))
  have hbudget : PolyT (fun p : P => candidateRecoveryFuel (factoringLog p.1.2.1)) :=
    PolyT.two_pow ((Unary.const 120000).mul hscale)
  have hreturn : PolyT (fun q : R × Nat => some (Sum.inr q.2 : CandidateAnswer)) :=
    PolyT.some' (PolyT.inr' (PolyT.snd PolyT.id'))
  have checked := PolyT.optionBind (f := fun (_ : R) e => some (Sum.inr e : CandidateAnswer)) hreturn hsearch
  have observed := PolyT.optionBind (f := fun (q : Q) rows =>
    (solve (q, rows)).bind (fun e => some (Sum.inr e : CandidateAnswer))) checked hlog
  have recover := PolyT.optionBind (f := fun (p : P) f => (logarithms (p, f)).bind (fun rows =>
    (solve ((p, f), rows)).bind (fun e => some (Sum.inr e : CandidateAnswer)))) observed hfam
  exact PolyT.ite' (PolyT.decide_le hbudget (PolyT.length (PolyT.fst (PolyT.fst hid))))
    recover (PolyT.const none)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

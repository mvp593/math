/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMixTags
import AdaptiveNativeStrokeMixMatrix

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open AstraPivot RankWire30 FindKey39 LinearRows
noncomputable section
open scoped Classical
set_option maxHeartbeats 710000
set_option synthInstance.maxSize 512

abbrev MixArg := ((Tally × Enc) × MixTag) × MixTag

def mixCell (q : MixArg) :=
  let d := q.1.2
  let a := q.2
  let z := (q.1.1.1,tally 0)
  bif d.1 then
    bif a.1 && tallyEq (d.2.2.1,a.2.2.1) then
      (q.1.1.1,midLookup (q.1.1.2,d.2.2.2,a.2.2.2)) else z
  else bif a.1 then z else weightBit ((q.1.1.1,d.2.1),a.2.1)

theorem mixCell_poly : Poly mixCell := by
  have d : Poly (fun q : MixArg => q.1.2.1) := by fun_prop
  have a : Poly (fun q : MixArg => q.2.1) := by fun_prop
  have z : Poly (fun q : MixArg => (q.1.1.1,tally 0)) := by fun_prop
  have h : Poly (fun q : MixArg => (q.1.2.2.2.1,q.2.2.2.1)) := by fun_prop
  have test := (a.pair (h.compose tallyEq_poly)).compose
    (Easy.finite (fun p : Bool × Bool => p.1 && p.2)).poly
  have c : Poly (fun q : MixArg => (q.1.1.2,q.1.2.2.2.2,q.2.2.2.2)) := by fun_prop
  have p : Poly (fun q : MixArg => q.1.1.1) := by fun_prop
  have e : Poly (fun q : MixArg => ((q.1.1.1,q.1.2.2.1),q.2.2.1)) := by fun_prop
  exact d.choose (test.choose (p.pair (c.compose midLookup_poly)) z)
    (a.choose z (e.compose weightBit_poly))

variable {p k m : ℕ} [Fact p.Prime]

def middleFactor (d : MixDest p k m) (a : TermDest p k m true) :=
  mixFactor (nodeRectangles p k) (selectedAt p k true) (AstraPivot.select p k).middle d a

theorem mixCell_eq (d : MixDest p k m) (a : TermDest p k m true) :
    mixCell (((tally p,compact (geometry p k)),mixTag Fin.val d),mixTag (fun t => t.1.val) a) =
      (tally p,tally (middleFactor d a).val) := by
  rcases d with d | ⟨j,i⟩ <;> rcases a with a | ⟨q,t⟩
  · have inj : Function.Injective (marker (p := p) (k := k) (m := m)
        (fun b : Key k (Fact.out : p.Prime).pos => Incidence.key b)) :=
      marker_inj (fun _ _ h => key_inj h)
    by_cases h : d = a <;>
      simp [mixCell,mixTag,leftTag,middleFactor,mixFactor,weightBit,compareMarker_iff,inj.eq_iff,
        indicator,h,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]
  · change (tally p,tally 0) = (tally p,tally (0 : ZMod p).val)
    rw [ZMod.val_zero]
  · change (tally p,tally 0) = (tally p,tally (0 : ZMod p).val)
    rw [ZMod.val_zero]
  · have hj : tally j.val = tally q.val ↔ j = q := ⟨fun h => Fin.ext (tally_inj h),by rintro rfl; rfl⟩
    simp only [mixCell,mixTag,rightTag,Sum.elim_inr,Bool.cond_true,Bool.true_and,
      compact_middle,middleFactor,mixFactor]
    by_cases h : j = q <;> simp [tallyEq_iff,hj,h]

#print axioms mixCell_poly
#print axioms mixCell_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

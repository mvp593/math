/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeScatterMatrix
import AdaptiveNativeStrokeMarkerFeed

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open FindKey39 LinearRows
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

abbrev ScatterTag := Bool × Marker × Tally
abbrev SignedTag := Bool × ScatterTag

def plainTag (a : Marker) : ScatterTag := (false,a,[])
def soloTag (q : Tally × Tally) : ScatterTag := (true,flagLabel q.2,q.1)

def sameScatter := pairEq boolEq (pairEq compareMarker tallyEq)

theorem sameScatter_poly : Poly sameScatter :=
  pairEq_poly boolEq_poly (pairEq_poly compareMarker_poly tallyEq_poly)

theorem sameScatter_iff (a b : ScatterTag) : sameScatter (a,b) = true ↔ a = b :=
  pairEq_iff boolEq_iff (pairEq_iff compareMarker_iff tallyEq_iff) a b

def scatterCell (q : (Tally × ScatterTag) × SignedTag) :=
  (q.1.1,bif sameScatter (q.1.2,q.2.2) then (bif q.2.1 then q.1.1.tail else tally 1) else tally 0)

theorem scatterCell_poly : Poly scatterCell := by
  have t : Easy (List.tail : Tally → Tally) := by
    suffices h : (List.tail : Tally → Tally) = (fun l => List.casesOn l ([] : Tally) (fun _ xs => xs)) from
      h ▸ Easy.listCase ([] : Tally) (Easy.snd : Easy (fun q : Unit × Tally => q.2))
    funext l; cases l <;> rfl
  have p : Poly (fun q : (Tally × ScatterTag) × SignedTag => q.1.1) := by fun_prop
  have s : Poly (fun q : (Tally × ScatterTag) × SignedTag => q.2.1) := by fun_prop
  have c : Poly (fun q : (Tally × ScatterTag) × SignedTag => (q.1.2,q.2.2)) := by fun_prop
  exact p.pair ((c.compose sameScatter_poly).choose (s.choose (p.compose t.poly) (by fun_prop)) (by fun_prop))

theorem scatterCell_eq {D : Type} [DecidableEq D] {p : ℕ} [Fact p.Prime]
    {tag : D → ScatterTag} (inj : Function.Injective tag) (d : D) (a : Bool × D) :
    scatterCell ((tally p,tag d),(a.1,tag a.2)) = (tally p,tally (signed p d a).val) := by
  have neg : (tally p).tail = tally (-1 : ZMod p).val := by
    cases p with
    | zero => exact False.elim ((Fact.out : Nat.Prime 0).ne_zero rfl)
    | succ n => rw [ZMod.val_neg_one]; simp [tally,List.replicate_succ]
  have test (u v : D) : sameScatter (tag u,tag v) = decide (u = v) :=
    Bool.eq_iff_iff.mpr (by simp [sameScatter_iff,inj.eq_iff])
  rcases a with ⟨_|_,a⟩ <;> by_cases h : d = a <;>
    simp [scatterCell,signed,test,h,neg,
      ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]

#print axioms scatterCell_poly
#print axioms scatterCell_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

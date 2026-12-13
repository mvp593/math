/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCrossWeight
import AdaptiveWalshFlexCrossProgram
import AdaptiveWalshFlexLaneKey

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Cross
open OAI.Computability.IntegerMultiplication Code Bits Strip
open OAI.Computability.NearSquareRoot Space
open WalshGeneratedPhysical VisitSplice
open private beta queries_eq from AdaptiveWalshSharedPencil
noncomputable section
set_option maxHeartbeats 490000
set_option synthInstance.maxSize 1024
variable {X : Type} {P : X → Parent} {r : Regime X} {f : (i : X) → Rect (P i).k}
    {z : (i : X) → Cross (P i).k}

def pickSign (a : List (List Bool) × Code4) :=
  Iter.pick false (Iter.pick [] (a.1,a.2.2.2.2),a.2.1)

theorem pickSign_eq {k : ℕ} (t : Cross k) : pickSign (Lookup.signs k,code t) =
    (beta k t.shift (t.1.cast (queries_eq k)) == 1) := by
  have e : t.1.val = (t.1.cast (queries_eq k)).val := rfl
  simp only [pickSign,Lookup.signs,code,Iter.entry,e]

theorem factor_has (b : Environment r P) (tag : r.Has (fun i => code (z i)))
    (rect : r.Has (fun i => walshRectangleAtCoefficientWord (P i).k (.inr (f i)))) :
    r.Has (fun i => factor (f i) (z i)) := by
  have e : Easy pickSign := by unfold pickSign; fun_prop
  have sign := ((b.atWidth Lookup.signs_has).pair tag).ez e
  simp only [pickSign_eq] at sign
  exact ((sign.ez (Easy.finite Lookup.half)).pair rect).thenDo hermiteFractionMul_poly

theorem tickets (b : Environment r P) (tag : r.Has (fun i => code (z i)))
    (rect : r.Has (fun i => walshRectangleAtCoefficientWord (P i).k (.inr (f i))))
    (c : (i : X) → Cross (P i).k → Signed (A (P i).k)) :
    r.Has (fun i => ticketsOf (P i) (wave (factor (f i)) (c i) (z i)).2) := by
  have base := laneBase_has b (s:=fun i => (z i).shift)
    (tag.ez (show Easy (fun t : Code4 => t.2.2.2) by fun_prop))
  have start : r.Has (fun i => Gather.key (z i).src) := tag.ez (Easy.snd.compose Easy.fst)
  have stop : r.Has (fun i => Gather.key (z i).dst) := tag.ez (Easy.snd.compose (Easy.snd.compose Easy.fst))
  have a := (base.pair start).thenDo addressKey_poly
  have d := (base.pair stop).thenDo addressKey_poly
  simp only [addressKey_eq] at a d
  have t := (factor_has (f:=f) (z:=z) b tag rect).pair (a.pair d)
  exact t.ez ((Easy.identity.pair (Easy.const [])).compose Easy.cons)

#print axioms tickets
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Cross
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexEdge
import AdaptiveWalshFlexSigns

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Bits Strip
open OAI.Computability.NearSquareRoot Space
open WalshGeneratedPhysical VisitSplice AstraWeighted
open private stretch stretch_poly from AdaptiveWalshVisitRoles
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 390000
variable {X : Type} {r : Regime X} {P : X → Parent}

abbrev LaneBase := LaneKey × Tally

def laneBase (u : Parent) (s : Shift u.k) : LaneBase :=
  ((laneSite u (scratchLabel u.k,s)).key,tally (walshShiftCount u.k))

theorem laneBase_has (b : Environment r P) {s : (i : X) → Shift (P i).k}
    (h : r.Has (fun i => tally (s i).val)) : r.Has (fun i => laneBase (P i) (s i)) := by
  have w : r.Has (fun i => tally (W (P i).k)) := b.atWidth Mint.batch
  have a : r.Has (fun i => tally (walshShiftCount (P i).k)) := b.atWidth Mint.shifts
  change r.Has (fun i => (((tally (W (P i).k),tally (role (scratchLabel (P i).k) (s i)).val),Mint.wire (P i)),_))
  simp only [scratch_role]
  exact ((w.pair h).pair b.wire).pair a

def addressKey (z : LaneBase × Tally) : LaneKey :=
  ((z.1.1.1.1,stretch (z.2,z.1.2) ++ z.1.1.1.2),z.1.1.2)

attribute [local fun_prop] stretch_poly

theorem addressKey_poly : Poly addressKey := by unfold addressKey; fun_prop

theorem addressKey_eq (u : Parent) (s : Shift u.k) (v : WalshFilmLabel u.k) :
    addressKey (laneBase u s,Gather.key v) = (laneSite u (v,s)).key := by
  change ((tally (W u.k),stretch (tally (label u.k v).val,tally (walshShiftCount u.k)) ++
    tally (role (scratchLabel u.k) s).val),Mint.wire u) =
    ((tally (W u.k),tally (role v s).val),Mint.wire u)
  rw [scratch_role,role_val]
  congr 2
  refine (recover_tally _).symm.trans (congrArg tally ?_)
  simp [stretch,List.map_const',List.length_flatten]

#print axioms laneBase_has
#print axioms addressKey_poly
#print axioms addressKey_eq
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

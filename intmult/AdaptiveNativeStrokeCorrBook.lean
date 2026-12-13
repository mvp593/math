/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBothWire
import AdaptiveNativeStrokeMaskBook
import AdaptiveNativeStrokeAdjustEntries

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open AstraPivot NativeSite.AstraMint PinWire AdjustEntriesSlim43 EntryWire StrokeMaskWireSlim32
noncomputable section
open scoped Classical
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 512

/-- Use the points already carried on a pinned ticket. Only the two
label comparisons in `entryStep` are needed here. -/
def flagArg (q : MaskInput × AxisRecord) : Common × AxisRec :=
  ((q.1.1.1,q.1.2.2,default,[]),q.2)

def flagged (q : MaskInput × AxisRecord) :=
  (q.2.1,maskAny (q.1.2.1,q.2.2),(entryStep (flagArg q)).2.2)

theorem flagged_poly : Poly flagged := by
  have a : Poly flagArg := by unfold flagArg; fun_prop
  have b : Poly (fun q : MaskInput × AxisRecord => (q.1.2.1,q.2.2)) := by fun_prop
  have c : Poly (fun q : MaskInput × AxisRecord => q.2.1) := by fun_prop
  exact c.pair ((b.compose maskAny_poly).pair ((a.compose entryStep_poly).compose
    (show Poly (fun z : AdjustEntriesSlim43.AdjustEntry => z.2.2) by fun_prop)))

def corrBook (q : Tally × MaskInput) : BothArg :=
  ((q.1,pivotOrdinal (q.2.1,q.2.2.2)),polyPush flagged (q.2,axisBook q.2.1))

theorem corrBook_poly : Poly corrBook := by
  have a : Poly (fun q : Tally × MaskInput => (q.2.1,q.2.2.2)) := by fun_prop
  have b : Poly (fun q : Tally × MaskInput => q.2.1) := by fun_prop
  exact (Easy.fst.poly.pair (a.compose pivotOrdinal_poly)).pair
    ((Easy.snd.poly.pair (b.compose axisBook_poly)).compose (Poly.push default default flagged_poly))

theorem corrBook_eq {p k : ℕ} {hp : 0 < p} {r : Key k hp} (n : ℕ) (b : Pin r) :
    corrBook (tally n,geometry p k,points r,record r b) = corrArg n b := by
  simp only [corrBook,pivotOrdinal_eq,axisBook_eq,polyPush,List.map_map,corrArg]
  refine Prod.ext rfl ?_
  apply List.map_congr_left
  intro a _
  have h := liveFlag_actual b a
  rw [pointsOf_actual b] at h
  exact Prod.ext rfl (Prod.ext h (Prod.ext (refFlag_actual b a) (altFlag_actual b a)))

#print axioms corrBook_poly
#print axioms corrBook_eq

end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

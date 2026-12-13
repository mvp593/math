/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeRouteTags
import AdaptiveNativeStrokeAtLabel

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open StageLedger StageRoute EndpointOrder EntryWire PinWire AstraPivot
open VisitKeysSlim35 PrepareOrder35 FunctionOrder RouteTags
noncomputable section
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 512

abbrev PrepTicket := Tally × LabelCode × List Incidence.Key
abbrev PrepCtx := Tally × List Incidence.Key

def retain (z : Tally × LabelCode) : PrepTicket := (z.1,z.2,[])

def withKey (z : (Tally × LabelCode) × Incidence.Key) : PrepTicket := (z.1.1,z.1.2,[z.2])

def copies (z : PrepCtx × Tally × LabelCode) :=
  polyPush withKey (z.2,atLabel ((z.1.1,false,z.1.2),z.2.2))

theorem copies_poly : Poly copies := by
  have sing : Easy (fun z : Incidence.Key => [z]) :=
    (Easy.identity.pair (Easy.const [])).compose Easy.cons
  have hx : Poly withKey := by
    unfold withKey
    exact ((Easy.fst.compose Easy.fst).pair ((Easy.fst.compose Easy.snd).pair (Easy.snd.compose sing))).poly
  have prep : Poly (fun z : PrepCtx × Tally × LabelCode => ((z.1.1,false,z.1.2),z.2.2)) := by fun_prop
  exact (Easy.snd.poly.pair (prep.compose atLabel_poly)).compose (Poly.push default default hx)

def prepareSeed (z : PrepCtx × List LabelCode) :=
  let xs := tagged z.2
  xs.map retain ++ polyFlat copies (z.1,xs)

theorem prepareSeed_poly : Poly prepareSeed := by
  have a : Poly (fun z : PrepCtx × List LabelCode => z.2) := by fun_prop
  have b := a.compose (tagged_poly [])
  have keep : Poly retain := Easy.fst.poly.pair (Easy.snd.pair (Easy.const [])).poly
  have d := (Easy.fst.poly.pair b).compose (polyFlat_poly default default copies_poly)
  exact ((b.compose (Poly.maps retain keep)).pair d).compose Easy.append.poly

variable {p k : ℕ} {hp : 0 < p}

theorem prepareSeed_exact (xs : List (Lbl p k)) (hx : xs.Perm Finset.univ.toList)
    (rs : List (HammingRectangleKey p k hp)) :
    prepareSeed ((tally k,rs.map Incidence.key),xs.map encLabel) =
      (prepareBank hammingRectangle xs (endpointList hammingRectangle false xs rs)).map
        (fun d => (tally ((posEquiv hx).symm (prepareSrc hammingRectangle d)).val,
          encLabel (prepareSrc hammingRectangle d),
          Sum.elim (fun _ => []) (fun e => [Incidence.key e.2.1]) d)) := by
  unfold prepareSeed prepareBank sumBank
  rw [tagged_pos hx]
  simp only [List.map_append,List.map_map,polyFlat,List.flatMap_map,endpointList,List.map_flatMap]
  apply congrArg₂ List.append
  · rfl
  apply congrArg (fun f => xs.flatMap f)
  funext x
  dsimp only [copies]
  rw [atLabel_eq]
  simp only [polyPush,List.map_map]
  rfl

#print axioms prepareSeed_poly
#print axioms prepareSeed_exact
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

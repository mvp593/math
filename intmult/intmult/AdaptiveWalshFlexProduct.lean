/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexProgram

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
noncomputable section
set_option maxHeartbeats 350000
variable {X : Type} {r : Regime X} {A B : X → Type} {Y Z : Type}
  [Codec Y] [Codec Z] [Inhabited Y] [Inhabited Z]

/-- Produce both tags in the physical order of the nested loops. -/
theorem product_has (l : (i : X) → List (A i)) (m : (i : X) → List (B i))
    (f : (i : X) → A i → Y) (g : (i : X) → B i → Z)
    (a : r.Has (fun i => (l i).map (f i))) (b : r.Has (fun i => (m i).map (g i))) :
    r.Has (fun i => ((l i).product (m i)).map (fun z => (f i z.1,g i z.2))) := by
  have inner : Poly (fun u : List Z × Y => polyPush id (u.2,u.1)) :=
    (Easy.snd.pair Easy.fst).poly.compose (Poly.push default default Poly.identity)
  have run := (b.pair a).thenDo ((Poly.push [] default inner).compose Easy.flatten.poly)
  simpa only [polyPush,List.product,List.flatMap_def,List.map_flatten,List.map_map,Function.comp_def,id_eq] using run

#print axioms product_has
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

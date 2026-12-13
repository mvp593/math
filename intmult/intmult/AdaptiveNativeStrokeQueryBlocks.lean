/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeVisitKeys
import AdaptiveNativeStrokePrepareOrder

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code VisitKeysSlim35 PrepareOrder35
noncomputable section
set_option maxHeartbeats 460000
variable {C X A : Type} [Codec C] [Codec X]

def queryBlocks (op : C × Tally → List X) (q : C × Tally) :=
  polyFlat op (q.1,Iter.lineup q.2)

theorem queryBlocks_poly [Inhabited C] {op : C × Tally → List X} (h : Poly op) :
    Poly (queryBlocks op) :=
  (Easy.fst.poly.pair (Easy.snd.poly.compose Iter.poly_line)).compose
    (polyFlat_poly default default h)

def queries (m : ℕ) := List.ofFn (id : Fin m → Fin m)

theorem queries_perm (m : ℕ) : (queries m).Perm Finset.univ.toList := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact List.nodup_ofFn_ofInjective Function.injective_id
  · exact Finset.nodup_toList _
  · ext i; simp [queries]

theorem queryBlocks_eq {op : C × Tally → List X} (q : C) (m : ℕ) (xs : List A)
    (code : Fin m × A → X) (h : ∀ j : Fin m, op (q,tally j.val) = xs.map (fun a => code (j,a))) :
    queryBlocks op (q,tally m) = (prodBank (queries m) xs).map code := by
  have eq : Iter.lineup (tally m) = (queries m).map (fun j => tally j.val) := by
    simp [Iter.lineup,queries,List.map_ofFn]
  simp only [queryBlocks,polyFlat,eq,List.flatMap_map,Function.comp_def,h]
  generalize queries m = l
  induction l with
  | nil => simp [prodBank]
  | cons j l ih =>
    have ex : prodBank (j :: l) xs = xs.map (Prod.mk j) ++ prodBank l xs := by simp [prodBank]
    rw [List.flatMap_cons,ex,List.map_append,List.map_map,ih]
    rfl

#print axioms queryBlocks_poly
#print axioms queries_perm
#print axioms queryBlocks_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

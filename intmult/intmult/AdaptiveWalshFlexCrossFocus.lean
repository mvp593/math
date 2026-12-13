/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCrossRun
import AdaptiveWalshStrokeMix

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Cross
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical AstraWeighted
open private p from AdaptiveWalshSharedPencil
open scoped Classical
noncomputable section
set_option maxHeartbeats 410000
variable {k : ℕ} {X J : Type}

private theorem once [DecidableEq J] (l : List J) (d : l.Nodup) (j : J) (F : X → J → X) (a : X) :
    l.foldl (fun t i => if j = i then F t i else t) a = if j ∈ l then F a j else a := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp d
    rw [List.foldl_cons,ih nd]
    by_cases h : j = i
    · subst j; simp [out]
    · simp [h]

def slots (f : Rect k) :=
  ((Gather.labels k).filter (fun w => decide (w ∈ bitTargets f.val))).product (List.finRange (walshShiftCount k))

theorem slots_nodup (f : Rect k) : (slots f).Nodup :=
  (((List.nodup_finRange _).map (label k).symm.injective).filter _).product (List.nodup_finRange _)

theorem slots_mem (f : Rect k) (w : WalshFilmLabel k) (b : Shift k) :
    (w,b) ∈ slots f ↔ w ∈ bitTargets f.val := by
  have m : w ∈ Gather.labels k := List.mem_map.mpr ⟨label k w,List.mem_finRange _,(label k).symm_apply_apply w⟩
  simp [slots,m]

theorem focus (f : Rect k) (w : WalshFilmLabel k) (b : Shift k) (F : X → Cross k → X) (a : X) :
    (program f).foldl (fun t i => if (w,b) = (i.dst,i.shift) then F t i else t) a =
      (pairs k).foldl (fun t d => if d.2 ∈ bitSources f.val ∧ w ∈ bitTargets f.val then
        F t (d.1,d.2,w,b) else t) a := by
  have one (j : Fin (p k+1)) (v : WalshFilmLabel k) (t : X) :
      (slots f).foldl (fun s u => if (w,b) = u then F s (j,v,u) else s) t =
        if w ∈ bitTargets f.val then F t (j,v,w,b) else t := by
    rw [once _ (slots_nodup f) (w,b) (fun s u => F s (j,v,u))]
    simp only [slots_mem]
  change ((List.finRange (p k+1)).product (((Gather.labels k).filter
    (fun v => decide (v ∈ bitSources f.val))).product (slots f))).foldl
      (fun t i => if (w,b) = i.2.2 then F t i else t) a = _
  simp only [List.product,pairs,List.foldl_flatMap,List.foldl_map,List.foldl_filter,decide_eq_true_eq,
    one,ite_and]

#print axioms focus
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Cross
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

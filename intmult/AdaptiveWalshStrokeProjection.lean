/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeFilm

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape
open private commonOpsAt from AdaptiveWalshChargedRectangleExecution
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 1024

variable {P : Parent} (prog : P.Programs) (src : CoreSource)

def block (axes : List (Fin (A P.k))) (r : Lane P.k) : List (CoreVisit P.k) :=
  axes.map fun i => (src,i,role r.1 r.2)

def advance (axes : List (Fin (A P.k))) (r : Lane P.k) (x : ChartBank P) :=
  (block (P := P) src axes r).foldl (fun y v => chartStep P prog v y) x

private theorem role_eq (axes : List (Fin (A P.k))) (r : Lane P.k) :
    ∀ v ∈ block (P := P) src axes r, v.2.2 = role r.1 r.2 := by
  intro v hv; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv; rfl

variable (axes : WalshFilmLabel P.k → List (Fin (A P.k))) (w : WalshFilmLabel P.k)
  (s : AstraWeighted.Shift P.k)

private theorem miss (r : Lane P.k) (hr : (w,s) ≠ r) (x : P.Bank) :
    selectedChart P ((block (P := P) src (axes r.1) r).foldl (P.advance prog) x) w s =
      selectedChart P x w s := by
  funext ⟨g,z,t⟩
  exact foldl_projectionSlot_off prog (role_eq (P := P) src _ r) x hr g t z

private theorem project (rs : List (Lane P.k)) (nd : rs.Nodup) (x : P.Bank) :
    selectedChart P ((rs.flatMap fun r => block (P := P) src (axes r.1) r).foldl (P.advance prog) x) w s =
      if (w,s) ∈ rs then advance prog src (axes w) (w,s) (selectedChart P x w s) else selectedChart P x w s := by
  classical
  induction rs generalizing x with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨hr,nd⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.foldl_append,ih nd]
    by_cases e : (w,s) = r
    · subst r
      rw [ite_eq_right hr,ite_eq_left List.mem_cons_self]
      exact foldl_selectedChart prog (role_eq (P := P) src _ (w,s)) x
    · rw [miss prog src axes w s r e]
      simp only [List.mem_cons,e,false_or]

variable (c : Calls P) (x : P.Bank) (n : ℕ) (f : Rect P.k)

theorem source_fire :
    selectedChart P (fire c src (n,.source f) x) w s =
      advance (c (n,.source f)) src (generatedSourceAxes f w) (w,s) (selectedChart P x w s) := by
  have z := project (c (n,.source f)) src (generatedSourceAxes f) w s (scheduledFreeRoles P.k)
    (Finset.nodup_toList _) x
  rw [ite_eq_left (by simp [scheduledFreeRoles])] at z
  simpa only [fire,visits,req,List.map_flatMap,generatedSourceRequests,block,List.map_map,Function.comp_def,tag] using z

theorem target_fire :
    selectedChart P (fire c src (n,.deliver f) x) w s =
      advance (c (n,.deliver f)) src (generatedTargetAxes f w) (w,s) (selectedChart P x w s) := by
  have z := project (c (n,.deliver f)) src (generatedTargetAxes f) w s (scheduledFreeRoles P.k)
    (Finset.nodup_toList _) x
  rw [ite_eq_left (by simp [scheduledFreeRoles])] at z
  simpa only [fire,visits,req,List.map_flatMap,block,List.map_map,Function.comp_def,tag] using z

theorem charged_fire (i d : ℕ) :
    selectedChart P (fire c src (n,.prepare i d s) x) (scratchLabel P.k) s =
      advance (c (n,.prepare i d s)) src (sourceAxes (commonOpsAt P.k)) (scratchLabel P.k,s)
        (selectedChart P x (scratchLabel P.k) s) := by
  have z := foldl_selectedChart (c (n,.prepare i d s)) (role_eq (P := P) src
    (sourceAxes (commonOpsAt P.k)) (scratchLabel P.k,s)) x
  simpa only [fire,visits,req,chargedCommonRequests,advance,block,List.map_map,Function.comp_def,tag] using z

#print axioms source_fire
#print axioms target_fire
#print axioms charged_fire
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

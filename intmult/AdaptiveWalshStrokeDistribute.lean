/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeFilm

/-! Exact semantics of the query-major, physical-label-minor free scatter.
No permutation of the rounded additions is used. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical Matrix
open private p queries_eq queryWeight from AdaptiveWalshSharedPencil
open private sourceOf weight address chart from AdaptiveWalshFreeMiddleExecution
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 1024
variable {k h : ℕ}

def term (f : Rect k) (x : RationalRows k h) (r : Coord k h) (j : Fin (p k+1))
    (v : WalshFilmLabel k) : ℚ :=
  if hv : v ∈ bitSources f.val then
    let e := (j,(⟨v,hv⟩ : {w : WalshFilmLabel k // w ∈ bitSources f.val}))
    weight f (walshRectangleAtCoefficientWord k (.inr f)) e r * flatten x (sourceOf f e r)
  else 0

def distributeQ (f : Rect k) (x : RationalRows k h) : RationalRows k h := fun w b z =>
  (List.finRange (p k+1)).foldl (fun a j => (Gather.labels k).foldl
    (fun t v => term f x (w,b,z) j v + t) a) 0

theorem add_fold {α : Type} (ls : List α) (v : α → ℚ) (a : ℚ) :
    ls.foldl (fun t u => v u + t) a = (ls.map v).sum + a := by
  induction ls generalizing a with
  | nil => simp
  | cons u ls ih => rw [List.foldl_cons,ih,List.map_cons,List.sum_cons]; ring

theorem labels_sum (v : WalshFilmLabel k → ℚ) : ((Gather.labels k).map v).sum = ∑ w, v w := by
  rw [Gather.labels,List.map_map,← List.ofFn_eq_map,List.sum_ofFn]
  exact Equiv.sum_comp (label k).symm v

theorem distribute_sum (f : Rect k) (x : RationalRows k h) (r : Coord k h) :
    flatten (distributeQ f x) r = ∑ j, ∑ v, term f x r j v := by
  simp only [flatten,distributeQ,add_fold,labels_sum,add_zero,← List.ofFn_eq_map,List.sum_ofFn]

theorem distribute_exact (f : Rect k) (x : RationalRows k h) :
    distributeQ f x = freeMiddleRows f (walshRectangleAtCoefficientWord k (.inr f)) x := by
  funext w b z
  refine (distribute_sum f x (w,b,z)).trans ?_
  rw [freeMiddleRows]
  by_cases ht : w ∈ bitTargets f.val
  · simp only [ht,ite_true,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ bitSources f.val
    · let ch := chart f (j,⟨v,hv⟩) w ht
      have he := ch.choose_spec.choose_spec h
      simp only [term,hv,dite_true,weight,flatten,sourceOf,ht,ite_true,mulVec,dotProduct]
      simp_rw [he,ite_mul,zero_mul]
      rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _),mul_assoc]
    · simp [term,hv,mulVec,dotProduct]
  · simp [term,weight,ht]

#print axioms distribute_exact
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

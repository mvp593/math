/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCrossBound
import AdaptiveWalshFlexPoolIdeal

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint Matrix
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice AstraWeighted Film
open private p from AdaptiveWalshSharedPencil
open scoped Classical
noncomputable section
set_option maxHeartbeats 390000
variable {a h k : ℕ}

theorem bridge_sum (f : Rect k) (c : Cross k → Signed (A k)) (y : RationalRows k h)
    (w : WalshFilmLabel k) (b : Shift k) :
    Cross.ideal f c y w b = ∑ j : Fin (p k+1), ∑ u : WalshFilmLabel k,
      if u ∈ bitSources f.val ∧ w ∈ bitTargets f.val then
        Cross.coeff f b (j,u) • (c (j,u,w,b)).act (y u b) else 0 := by
  funext z
  rw [Cross.ideal,pairs,List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map]
  simp only [List.map_map,Function.comp_def,labels_sum,← List.ofFn_eq_map,List.sum_ofFn,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro u _
  unfold Cross.summand
  split <;> rfl

def finish (s : Signed a) (l : List (Fin a)) (x : Addr a h → ℚ) := s.act (spineQ l x)

theorem finish_sum {J : Type} [Fintype J] (s : Signed a) (l : List (Fin a)) (x : J → Addr a h → ℚ) :
    finish s l (∑ j, x j) = ∑ j, finish s l (x j) := by
  simp only [finish,spineQ,mulVec_sum,act_sum]

theorem finish_smul (s : Signed a) (l : List (Fin a)) (q : ℚ) (x : Addr a h → ℚ) :
    finish s l (q • x) = q • finish s l x := by
  funext z
  simp only [finish,spineQ,mulVec_smul,Signed.act,Pi.smul_apply]
  split <;> simp

theorem finish_zero (s : Signed a) (l : List (Fin a)) : finish s l (0 : Addr a h → ℚ) = 0 := by
  funext z
  simp [finish,spineQ,Signed.act]

#print axioms bridge_sum
#print axioms finish_sum
#print axioms finish_smul
#print axioms finish_zero
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

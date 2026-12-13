/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeGather
import AdaptiveWalshStrokeIsometry

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 1024
variable {P : Parent} (v : View P) (prog : P.Programs) (src : CoreSource) (r : Lane P.k)
    (x : ChartBank P)

def slice (y : ChartBank P) : Line P.k (H P.k P.s) := fun z => component v.part (y (v.g,z,v.t))

def Chain (l : List (Fin (A P.k))) (ε : ℝ) := ∀ p i s, l = p ++ i :: s →
  let y := advance prog src p r x
  let z := chartStep P prog (src,i,role r.1 r.2) y
  ‖lineVec (slice v z) - lineVec (axisQ i (slice v y))‖ ≤ ε

theorem chain_error (l : List (Fin (A P.k))) {ε : ℝ} (h : Chain v prog src r x l ε)
    (u : Line P.k (H P.k P.s)) :
    ‖lineVec (slice v (advance prog src l r x)) - lineVec (spineQ l u)‖ ≤
      l.length * ε + ‖lineVec (slice v x) - lineVec u‖ := by
  induction l using List.reverseRecOn with
  | nil => simp [spine_empty,advance,block]
  | append_singleton p i ih =>
    have before : Chain v prog src r x p ε := by
      intro a j b e
      exact h a j (b ++ [i]) (by rw [e]; simp)
    have last := h p i [] rfl
    have step : advance prog src (p ++ [i]) r x =
        chartStep P prog (src,i,role r.1 r.2) (advance prog src p r x) := by
      simp only [advance,block,List.map_append,List.map_singleton,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [step,spine_push,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm (_ * ε) ε,add_assoc]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add last ?_)
    rw [axis_gap]
    exact ih before

theorem chain_point (l : List (Fin (A P.k))) {ε : ℝ} (h : Chain v prog src r x l ε)
    (z : Addr (A P.k) (H P.k P.s)) :
    ‖(slice v (advance prog src l r x) z : ℂ) - (spineQ l (slice v x) z : ℂ)‖ ≤ l.length * ε := by
  have e := chain_error v prog src r x l h (slice v x)
  rw [sub_self,norm_zero,add_zero] at e
  exact (PiLp.norm_apply_le _ z).trans e

#print axioms chain_point
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

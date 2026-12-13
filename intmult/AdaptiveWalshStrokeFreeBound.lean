/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeAlong

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.Computability.IntegerMultiplication
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape
noncomputable section
set_option maxHeartbeats 730000
set_option synthInstance.maxSize 1024
variable {P : Parent} (v : View P) (c : Calls P) (src : CoreSource) (x : Panel P) (n : ℕ)
    (f : Rect P.k) (a : Panel P)

structure FreeReady (B L ε : ℝ) : Prop where
  load : EachChain v (c (n,.source f)) src (srcOps f) (source_split f) x ε L
  route : ∀ u, MixFits f (sent src x c n f v.g v.t) u B (pairs P.k) 0
  store : EachChain v (c (n,.deliver f)) src (dstOps f) (target_split f) (mixed src x c n f) ε L
  fits : ∀ z, Grid.focus (componentBits P.k)
    (Grid.aspect (atView v (received src x c n f) z) + Grid.aspect (atView v a z))

def freeCost (P : Parent) (B L ε : ℝ) :=
  lineCost P (L * ε + lineCost P (mixCost P.k B (L * ε)))

theorem free_gap {B L ε : ℝ} (hb : 0 ≤ B) (hl : 0 ≤ L) (he : 0 ≤ ε)
    (h : FreeReady v c src x n f a B L ε) :
    gap v (free c src n x a f) (extract v a + freeQ (extract v x) f) ≤ freeCost P B L ε := by
  have start : Near v.part (x v.g v.t) (extract v x) 0 := by
    intro w b z; simp [extract]
  have e := along_gap v _ _ _ _ _ _ he le_rfl h.load start
  rw [show lineCost P 0 = 0 by simp [lineCost],add_zero] at e
  have m := distribute_gap v.part f _ _ hb (mul_nonneg hl he) e h.route
  have hm : 0 ≤ mixCost P.k B (L * ε) := by unfold mixCost delta; positivity
  have y := along_gap v _ _ _ _ _ _ he hm h.store m
  rw [free_received,free_ideal]
  apply gap_of_point _ _ _ (by unfold lineCost; positivity)
  intro z
  let u := atView v (received src x c n f) z
  let t := atView v a z
  have add : component v.part (u + t) = component v.part u + component v.part t := by
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
      component_sum v.part [u,t] (by simpa [u,t] using h.fits z)
  rw [show atView v (received src x c n f + a) z = u + t from rfl,add]
  simp only [Pi.add_apply,Rat.cast_add]
  rw [add_comm (component v.part u : ℂ)]
  change ‖(component v.part t : ℂ) + _ - ((component v.part t : ℂ) + _)‖ ≤ _
  rw [add_sub_add_left_eq_sub]
  exact y v.w v.b z

#print axioms free_gap
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

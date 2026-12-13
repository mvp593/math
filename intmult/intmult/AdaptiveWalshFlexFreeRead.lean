/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexIncident
import AdaptiveWalshStrokeFreeQ

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.NearSquareRoot KernelPass FixedPoint Matrix
open OAI.Computability.NearSquareRoot.KernelPass.Rect.Binary
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
open private p queries_eq queryWeight rectangleDelivery from AdaptiveWalshSharedPencil
open scoped Classical
noncomputable section
set_option maxHeartbeats 410000
variable {k h : ℕ}

theorem free_read (f : Rect k) (x : RationalRows k h)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (y : Addr (A k) h) :
    freeQ x f w b (Gauge.reindex w h y) =
      if w ∈ bitTargets f.val then
        ∑ j : Fin (p k+1), ∑ v, if v ∈ bitSources f.val then
          (queryWeight k b (j.cast (queries_eq k)) * hermiteFractionValue (walshRectangleAtCoefficientWord k (.inr f))) *
            action k j w v (Gauge.changeRows x v b) y else 0
      else 0 := by
  rw [free_exact]
  simp only [delivery,rectangleDelivery]
  split
  next hw =>
    simp only [mulVec_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro v _
    split
    next hv =>
      simp only [mulVec_smul,Pi.smul_apply,smul_eq_mul,mulVec_mulVec,← Matrix.mul_assoc]
      let C := walshFreeKernelFactors (p k) f
      have eq : oneRow ((C.target w).eval h) * oneRow ((C.middle j w v).eval h) *
          oneRow ((C.source v).eval h) = Charged.routed (geo k) (p k) h j w v :=
        freeGeometry_factors (geo k) f (BinaryQuery.physical (p k+1) ((geo k).D-1)) (1,0)
          h j w v (Set.mem_toFinset.mpr hv) (Set.mem_toFinset.mpr hw)
      rw [eq,incident]
    next => simp only [mulVec_zero,smul_zero,Pi.zero_apply]
  next => rfl

#print axioms free_read
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexIncident
import AdaptiveWalshStrokeQuery

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.NearSquareRoot KernelPass FixedPoint Matrix
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
open private p queries_eq queryWeight from AdaptiveWalshSharedPencil
open private chargedQuery from AdaptiveWalshScheduledDescriptorFilm
open scoped Classical
noncomputable section
set_option maxHeartbeats 410000
variable {k h : ℕ}

theorem query_read (r : Lookup.ChargedRow k) (j : Fin (p k+1)) (x : RationalRows k h)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (y : Addr (A k) h) :
    queryQ r j x w b (Gauge.reindex w h y) =
      if w ∈ chargedEndpoint r then
        ∑ v, if v ∈ chargedEndpoint r then
          (queryWeight k b (j.cast (queries_eq k)) * hermiteFractionValue (walshRectangleAtCoefficientWord k (.inl r))) *
            action k j w v (Gauge.changeRows x v b) y else 0
      else 0 := by
  rw [query_exact,chargedQuery]
  split
  next hw =>
    simp only [mulVec_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro v _
    split
    next hv =>
      simp only [mulVec_smul,Pi.smul_apply,smul_eq_mul,mulVec_mulVec,← Matrix.mul_assoc]
      let C := walshChargedKernelFactors (p k) r
      have eq : oneRow ((C.output j w).eval h) * oneRow ((C.common j).eval h) *
          oneRow ((C.input j v).eval h) = Charged.routed (geo k) (p k) h j w v :=
        Charged.rectangleData_factors (geo k) (p k) _ h j w v
          (Set.mem_toFinset.mpr hv) (Set.mem_toFinset.mpr hw)
      rw [eq,incident]
    next => simp only [mulVec_zero,Pi.zero_apply]
  next => rfl

#print axioms query_read
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

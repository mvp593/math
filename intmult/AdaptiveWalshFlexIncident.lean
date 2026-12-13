/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexGaugeRead
import AdaptiveWalshFlexLiftRead

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.NearSquareRoot KernelPass Matrix
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
open private p axes_eq from AdaptiveWalshSharedPencil
noncomputable section
set_option maxHeartbeats 390000
variable {k h : ℕ}

private abbrev addrEq {k h : ℕ} := Equiv.cast (congrArg (fun a => Addr a h) (axes_eq k))

theorem incident (j : Fin (p k+1)) (w v : WalshFilmLabel k) (x : RationalRows k h)
    (b : Fin (walshShiftCount k)) (y : Addr (A k) h) :
    (Charged.routed (geo k) (p k) h j w v *ᵥ (fun t => x v b (addrEq (k:=k) (h:=h) t)))
      ((addrEq (k:=k) (h:=h)).symm (Gauge.reindex w h y)) = action k j w v (Gauge.changeRows x v b) y := by
  symm
  apply Fintype.sum_equiv ((Gauge.reindex v h).trans (addrEq (k:=k) (h:=h)).symm)
  intro i
  exact congrArg₂ (· * ·) (Gauge.routed_read j w v y i).symm
    (congrArg (x v b) ((addrEq (k:=k) (h:=h)).apply_symm_apply (Gauge.reindex v h i)).symm)

#print axioms incident
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

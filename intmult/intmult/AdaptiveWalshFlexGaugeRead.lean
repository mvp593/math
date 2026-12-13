/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCommute
import AdaptiveWalshFlexPortKernel
import AdaptiveWalshFreeMiddleExecution

namespace AdaptiveTape.SharedExecution.Gauge
open OAI.Computability.NearSquareRoot KernelPass BinaryQuery Matrix
open OAI.LinearAlgebra.FiniteFourier AstraPredict.Pencil.Film.Port
open private G from AdaptiveWalshGeneratedQueryFilm
open private p axes_eq from AdaptiveWalshSharedPencil
open private address from AdaptiveWalshFreeMiddleExecution
noncomputable section
set_option maxHeartbeats 490000
variable {k h : ℕ}

private theorem expose_cast {n a : ℕ} (e : n = a) (y : Addr a h) (i : Fin h × Fin 2) :
    expose h ((Equiv.cast (congrArg (fun d => Addr d h) e)).symm y) i =
      resize e.symm (expose h y i) := by
  subst a; rfl

theorem outside_agrees (j : Fin (p k+1)) (w : WalshFilmLabel k)
    (y : Addr (WalshGeneratedAxes k) h) (i : Fin h × Fin 2) :
    Charged.chart (G k) j w (expose h ((address k h).symm (reindex w h y)) i) =
      outside (k:=k) j w (expose h y i) := by
  have e : (address k h).symm (reindex w h y) = switch w h ((address k h).symm y) :=
    (address k h).symm_apply_apply _
  rw [e]
  exact (agrees (walshGeneratedLabelCharts _ _ w) ((G k).labelCharts w) j
    (expose h ((address k h).symm y) i)).trans
    (congrArg (walshGeneratedChargedChart _ _ _ j w) (expose_cast (axes_eq k) y i))

theorem routed_read (j : Fin (p k+1)) (w v : WalshFilmLabel k)
    (y x : Addr (WalshGeneratedAxes k) h) :
    Charged.routed (G k) (p k) h j w v ((address k h).symm (reindex w h y))
      ((address k h).symm (reindex v h x)) = rationalLift h (transfer k j w v) y x := by
  rw [Charged.routed,← Charged.transfer_eq]
  apply congrArg rationalPart
  unfold lift
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg₂ (primeCommonKernel (C := Fin 1) KernelNormalization.binaryRoot (G k).form 1 (G k).D)
    (outside_agrees j w y i) (outside_agrees j v x i)

#print axioms routed_read
end
end AdaptiveTape.SharedExecution.Gauge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

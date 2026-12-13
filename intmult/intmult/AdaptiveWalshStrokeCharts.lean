/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeSigned

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil
open OAI.Computability.NearSquareRoot KernelPass KernelNormalization FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical Matrix
open private p axes_eq from AdaptiveWalshSharedPencil
open private commonOpsAt from AdaptiveWalshChargedRectangleExecution
open private generatedSource_transport from AdaptiveWalshFreeSourceFactor
noncomputable section
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 1024
variable {a h k : ℕ}

def Signed.act (s : Signed a) {α : Type} [Neg α] (x : Addr a h → α) (y : Addr a h) :=
  if s.sign y = 1 then x (s.pull y) else -x (s.pull y)

theorem Wing.act {l : List (SourceOp a)} (w : Wing l) (x : Addr a h → ℂ) :
    w.chart.act x = complexPlan h (sourcePlan l) *ᵥ x := by
  funext y
  rw [w.read,Signed.act]
  rcases w.chart.unit y with e|e <;> norm_num [e]

def spine (axes : List (Fin a)) (x : Addr a h → ℂ) :=
  complexPlan h (fullConversion axes.reverse) *ᵥ x

variable {l : List (SourceOp a)}

theorem Wings.eval (w : Wings l) (x : Addr a h → ℂ) :
    w.left.chart.act (spine (sourceAxes l) (w.right.chart.act x)) =
      complexPlan h (sourcePlan l) *ᵥ x := by
  rw [w.left.act,w.right.act,spine,mulVec_mulVec,mulVec_mulVec,w.action]

def translated (k : ℕ) (plan : Plan (WalshFilmAxes k (p k)) 1 1) : Plan (A k) 1 1 :=
  cast (congrArg (fun n => Plan n 1 1) (axes_eq k)) plan

theorem source_eval (f : Rect k) (v : WalshFilmLabel k) (x : Addr (A k) h → ℂ) :
    let w := (source_split f v).wings
    w.left.chart.act (spine (generatedSourceAxes f v) (w.right.chart.act x)) =
      complexPlan h (translated k ((walshFreeKernelFactors (p k) f).source v)) *ᵥ x := by
  intro w
  exact (w.eval x).trans (congrArg (· *ᵥ x) (generatedSource_transport (axes_eq k) _ _ h
    (generatedSource_eval (p k) f v h)))

theorem target_eval (f : Rect k) (v : WalshFilmLabel k) (x : Addr (A k) h → ℂ) :
    let w := (target_split f v).wings
    w.left.chart.act (spine (generatedTargetAxes f v) (w.right.chart.act x)) =
      complexPlan h (translated k ((walshFreeKernelFactors (p k) f).target v)) *ᵥ x := by
  intro w
  exact (w.eval x).trans (congrArg (· *ᵥ x) (generatedSource_transport (axes_eq k) _ _ h
    (generatedTarget_eval (p k) f v h)))

theorem common_eval (r : ChargedRectangle (2*walshHalfLabels k) (walshAlphabetExponent k) (walshHalfLabels k))
    (j : Fin (p k+1)) (x : Addr (A k) h → ℂ) :
    let w := (common_split k).wings
    w.left.chart.act (spine (sourceAxes (commonOpsAt k)) (w.right.chart.act x)) =
      complexPlan h (translated k ((walshChargedKernelFactors (p k) r).common j)) *ᵥ x := by
  intro w
  exact (w.eval x).trans (congrArg (· *ᵥ x) (generatedSource_transport (axes_eq k) _ _ h
    (chargedCommonOps_eval (p k) r j h)))

#print axioms source_eval
#print axioms target_eval
#print axioms common_eval
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

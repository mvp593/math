/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeCharts

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical Matrix
open private p axes_eq from AdaptiveWalshSharedPencil
open private projected_cast from AdaptiveWalshFreeRectangleExecution
open private address from AdaptiveWalshFreeMiddleExecution
open private commonOpsAt from AdaptiveWalshChargedRectangleExecution
noncomputable section
set_option maxHeartbeats 660000
set_option synthInstance.maxSize 1024
variable {a k h : ℕ}

abbrev Line (k h : ℕ) := Addr (A k) h → ℚ
abbrev Factor (k : ℕ) := Plan (WalshFilmAxes k (p k)) 1 1

def applyQ (P : Factor k) (x : Line k h) : Line k h := fun z =>
  (oneRow (P.eval h) *ᵥ (fun t => x (address k h t))) ((address k h).symm z)

def spineQ (axes : List (Fin a)) (x : Addr a h → ℚ) :=
  oneRow ((fullConversion axes.reverse).eval h) *ᵥ x

def up (x : Addr a h → ℚ) := fun z => (x z : ℂ)

theorem up_act (s : Signed a) (x : Addr a h → ℚ) : up (s.act x) = s.act (up x) := by
  funext z; simp only [up,Signed.act]; split <;> simp

theorem up_spine (axes : List (Fin a)) (x : Addr a h → ℚ) :
    up (spineQ axes x) = spine axes (up x) := by
  funext z
  simp only [up,spineQ,spine,complexPlan,mulVec,dotProduct,Matrix.map_apply,Rat.coe_castHom,
    Rat.cast_sum,Rat.cast_mul]

theorem up_apply (P : Factor k) (x : Line k h) :
    up (applyQ P x) = complexPlan h (translated k P) *ᵥ up x := by
  funext z; exact (projected_cast (axes_eq k) P x z).symm

theorem up_inj : Function.Injective (up (a := a) (h := h)) := by
  intro x y e; funext z; exact Rat.cast_injective (congrFun e z : (x z : ℂ) = y z)

def useQ {l : List (SourceOp a)} (w : Wings l) (x : Addr a h → ℚ) :=
  w.left.chart.act (spineQ (sourceAxes l) (w.right.chart.act x))

theorem sourceQ (f : Rect k) (v : WalshFilmLabel k) (x : Line k h) :
    useQ (source_split f v).wings x = applyQ ((walshFreeKernelFactors (p k) f).source v) x := by
  apply up_inj
  rw [useQ,up_act,up_spine,up_act,up_apply]
  exact source_eval f v _

theorem targetQ (f : Rect k) (v : WalshFilmLabel k) (x : Line k h) :
    useQ (target_split f v).wings x = applyQ ((walshFreeKernelFactors (p k) f).target v) x := by
  apply up_inj
  rw [useQ,up_act,up_spine,up_act,up_apply]
  exact target_eval f v _

theorem commonQ (r : ChargedRectangle (2*walshHalfLabels k) (walshAlphabetExponent k) (walshHalfLabels k))
    (j : Fin (p k+1)) (x : Line k h) :
    useQ (common_split k).wings x = applyQ ((walshChargedKernelFactors (p k) r).common j) x := by
  apply up_inj
  rw [useQ,up_act,up_spine,up_act,up_apply]
  exact common_eval r j _

#print axioms sourceQ
#print axioms targetQ
#print axioms commonQ
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

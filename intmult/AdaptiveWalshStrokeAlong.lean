/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeMix

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape
noncomputable section
set_option maxHeartbeats 740000
set_option synthInstance.maxSize 1024
variable {P : Parent} (v : View P) (prog : P.Programs) (src : CoreSource)
    (opsAt : WalshFilmLabel P.k → List (SourceOp (A P.k))) (d : ∀ w, Split (opsAt w))
    (x : Panel P) (y : Sheet P)

def beforeR : Panel P := fun g t w b => (d w).wings.right.chart.act (x g t w b)

def along : Panel P := fun g t w b => (d w).wings.left.chart.act (fun z =>
  advance prog src (sourceAxes (opsAt w)) (w,b) (lane (beforeR opsAt d x) w b) (g,z,t))

def alongQ : Sheet P := fun w b => useQ (d w).wings (y w b)

def EachChain (ε L : ℝ) := ∀ w b,
  Chain v prog src (w,b) (lane (beforeR opsAt d x) w b) (sourceAxes (opsAt w)) ε ∧
    ((sourceAxes (opsAt w)).length : ℝ) ≤ L

theorem along_gap {ε L η : ℝ} (he : 0 ≤ ε) (hη : 0 ≤ η) (h : EachChain v prog src opsAt d x ε L)
    (near : Near v.part (x v.g v.t) y η) :
    Near v.part (along prog src opsAt d x v.g v.t) (alongQ (P := P) opsAt d y)
      (L * ε + lineCost P η) := by
  intro w b z
  let u := lane (beforeR opsAt d x) w b
  let t := (d w).wings.right.chart.act (y w b)
  have initial : ‖lineVec (slice v u) - lineVec t‖ ≤ lineCost P η := by
    unfold lineCost
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)]
    apply sum_norm_sq_le_of_bound _ _ hη
    intro i
    exact (signed_gap (d w).wings.right.chart v.part (x v.g v.t w b) (y w b) i).trans_le (near w b _)
  have e := (chain_error v prog src (w,b) u _ (h w b).1 t).trans
    (add_le_add (mul_le_mul_of_nonneg_right (h w b).2 he) initial)
  unfold along alongQ useQ
  rw [signed_gap]
  exact (PiLp.norm_apply_le _ _).trans e

variable (c : Calls P) (n : ℕ) (f : Rect P.k)

def sent := along (c (n,.source f)) src (srcOps f) (source_split f) x

def mixed : Panel P := fun g t => distribute f (sent src x c n f g t)

def received := along (c (n,.deliver f)) src (dstOps f) (target_split f) (mixed src x c n f)

theorem free_received (a : Panel P) : free c src n x a f = received src x c n f + a := rfl

theorem free_ideal : freeQ (extract v x) f = alongQ (P := P) (dstOps f) (target_split f)
    (distributeQ f (alongQ (P := P) (srcOps f) (source_split f) (extract v x))) := rfl

#print axioms along_gap
#print axioms free_received
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

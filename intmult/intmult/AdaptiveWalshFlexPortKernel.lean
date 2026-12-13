/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCenter

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.NearSquareRoot KernelPass KernelNormalization
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical Matrix
open private dictionaryDot axes_split from AdaptiveWalshChargedPlans
open private p axes_eq from AdaptiveWalshSharedPencil
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
variable {k : ℕ}

def register (k : ℕ) :=
  (resize ((axes_eq k).symm.trans (axes_split (walshHalfLabels k) (walshAlphabetExponent k) (p k)))).trans
    (splitBits (extentD k+extentD k) (p k+p k))

theorem regroup (out : Bool) (x : Physical (extentD k) (p k)) :
    register k ((inside k out).symm x) = flatten (extentD k) (p k) out x := by
  change register k ((register k).symm (flatten (extentD k) (p k) out x)) = _
  exact LinearEquiv.apply_symm_apply _ _

def transfer (k : ℕ) (j : Fin (p k+1)) (w v : WalshFilmLabel k) :=
  Charged.transfer (walshRoutingGeometry (walshHalfLabels k) (walshAlphabetExponent k)).form
    (extentD k) (outside (k:=k) j w) (outside (k:=k) j v)

/-- The literal two generated signed permutations straddle just the active
Walsh prefix. In particular the choice of label bases is shared by every
rectangle, not an independent choice for the two sides. -/
theorem exact_transfer (j : Fin (p k+1)) (w v : WalshFilmLabel k) :
    (leave k j w).mat * partialChart (register k) (register k) * (enter k j v).mat = transfer k j w v := by
  ext y x
  rw [sandwich]
  let U := outside (k:=k) j w y
  let V := outside (k:=k) j v x
  change character (chirp U) * partialChart (register k) (register k)
    ((inside k true).symm U) ((inside k false).symm V) *
    character (chirp (inside k false ((inside k false).symm V))) = _
  rw [LinearEquiv.apply_symm_apply]
  unfold partialChart
  rw [regroup,regroup]
  refine Eq.trans ?_ (kernel _ (dictionaryDot (walshHalfLabels k) (walshAlphabetExponent k)) U V).symm
  split_ifs <;> first | rfl | contradiction

#print axioms exact_transfer
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

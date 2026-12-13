/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCutEnd
import AdaptiveWalshFlexPortKernel
import AdaptiveWalshFreeCharts

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.NearSquareRoot KernelPass KernelNormalization
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
open private dictionaryDot axes_split from AdaptiveWalshChargedPlans
open private p axes_eq from AdaptiveWalshSharedPencil
noncomputable section
set_option maxHeartbeats 600000
variable {k h c : ℕ}

abbrev geo (k : ℕ) := walshRoutingGeometry (walshHalfLabels k) (walshAlphabetExponent k)
abbrev cuts (f : Rect k) := walshGeneratedFreeSharedCharts f.val
abbrev spanSize (f : Rect k) := Module.finrank (ZMod 2) ((geo k).targetSpan f.val)

def freeSlots (k h c : ℕ) (dim : h+c = extentD k) :=
  let e : A k = (h+h)+(c+c+(p k+p k)) := by
    have z : A k = extentD k + extentD k + (p k+p k) :=
      (axes_eq k).symm.trans (axes_split (walshHalfLabels k) (walshAlphabetExponent k) (p k))
    omega
  (resize e).trans ((splitBits (h+h) (c+c+(p k+p k))).trans
    ((LinearEquiv.refl _ (Bits (h+h))).prodCongr (splitBits (c+c) (p k+p k))))

def portEnd (out : Bool) (u : Cut (extentD k) h c) (dim : h+c = extentD k)
    (v : WalshFilmLabel k) (axis : ∀ z, (u z).2 = 0 → (geo k).form ((geo k).vector v) z = 0)
    (j : Fin (p k+1)) : FreeEnd (A k) (h+h) (c+c) (p k+p k) := by
  let l := walshGeneratedLabelCharts (walshHalfLabels k) (walshAlphabetExponent k) v
  refine cutEnd (n:=tailD k) l.first l.second out u ?_ ?_ (resize (axes_eq k).symm) (freeSlots k h c dim) j
  · intro x y
    exact (dictionaryDot (walshHalfLabels k) (walshAlphabetExponent k) x y).symm.trans (l.pair x y)
  · intro z hz
    exact ⟨(l.coordinate z).1.trans (axis z hz),(l.coordinate z).2.trans (axis z hz)⟩

def sourceEnd (f : Rect k) {v : WalshFilmLabel k} (hv : v ∈ bitSources f.val) (j : Fin (p k+1)) :=
  portEnd (k:=k) (h:=spanSize f) (c:=(cuts f).c) false (cuts f).primal (cuts f).dim_eq v
    (fun x hx => (geo k).targetSpan_le_sourceKer f.val f.property hv ((cuts f).mem_primal x |>.mpr hx)) j

def targetEnd (f : Rect k) {w : WalshFilmLabel k} (hw : w ∈ bitTargets f.val) (j : Fin (p k+1)) :=
  portEnd (k:=k) (h:=(cuts f).c) (c:=spanSize f) true
    ((cuts f).dual.trans (LinearEquiv.prodComm _ _ _)) ((Nat.add_comm _ _).trans (cuts f).dim_eq) w
    (fun x hx => (geo k).orthogonal_targetSpan_le_targetKer f.val hw ((cuts f).mem_dual x |>.mpr hx)) j

#print axioms sourceEnd
#print axioms targetEnd
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

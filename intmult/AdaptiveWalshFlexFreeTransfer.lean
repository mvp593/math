/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexFreePort
import AdaptiveWalshFlexMatch

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.NearSquareRoot KernelPass KernelNormalization
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
open private dictionaryDot from AdaptiveWalshChargedPlans
open private p axes_eq from AdaptiveWalshSharedPencil
noncomputable section
set_option maxHeartbeats 640000
variable {k : ℕ}

theorem port_matches {h c : ℕ} (out : Bool) (u : Cut (extentD k) h c) (dim : h+c = extentD k)
    (v : WalshFilmLabel k) (axis : ∀ z, (u z).2 = 0 → (geo k).form ((geo k).vector v) z = 0)
    (j : Fin (p k+1)) :
    let T := portEnd (k:=k) out u dim v axis
    Matches out u (outside (k:=k) j v) (T j) (T 0) := by
  let l := walshGeneratedLabelCharts (walshHalfLabels k) (walshAlphabetExponent k) v
  exact cut_matches (n:=tailD k) l.first l.second out u
    (fun x y => (dictionaryDot (walshHalfLabels k) (walshAlphabetExponent k) x y).symm.trans (l.pair x y))
    (fun z hz => ⟨(l.coordinate z).1.trans (axis z hz),(l.coordinate z).2.trans (axis z hz)⟩)
    (resize (axes_eq k).symm) (freeSlots k h c dim) j

theorem pair_transfer {h c : ℕ} (u : Cut (extentD k) h c) (t : Cut (extentD k) c h)
    (dim : h+c = extentD k) (rev : c+h = extentD k)
    (dual : ∀ x y, (geo k).form x y = (u x).1 ⬝ᵥ (t y).2 + (u x).2 ⬝ᵥ (t y).1)
    (w v : WalshFilmLabel k)
    (hw : ∀ z, (t z).2 = 0 → (geo k).form ((geo k).vector w) z = 0)
    (hv : ∀ z, (u z).2 = 0 → (geo k).form ((geo k).vector v) z = 0)
    (j : Fin (p k+1)) :
    let T := portEnd (k:=k) true t rev w hw
    let S := portEnd (k:=k) false u dim v hv
    (T 0).back.mat * ((T 0).fourier *
      ((FreeEnd.bridge (T j) (S j)).mat * (S 0).fourier)) * (S 0).front.mat = transfer k j w v := by
  intro T S
  exact matches_kernel (h:=h) (c:=c) (d:=extentD k) (m:=p k)
    (geo k).form (dictionaryDot (walshHalfLabels k) (walshAlphabetExponent k))
    u t dim dual (outside (k:=k) j v) (outside (k:=k) j w)
    (T j) (T 0) (S j) (S 0) (port_matches (k:=k) true t rev w hw j)
    (port_matches (k:=k) false u dim v hv j)

/-- Both outer changes of basis and the two partial transforms are fixed
for the rectangle. Only the signed middle map depends on the query. -/
theorem free_transfer (f : Rect k) {w v : WalshFilmLabel k} (hw : w ∈ bitTargets f.val)
    (hv : v ∈ bitSources f.val) (j : Fin (p k+1)) :
    (targetEnd f hw 0).back.mat * ((targetEnd f hw 0).fourier *
      ((FreeEnd.bridge (targetEnd f hw j) (sourceEnd f hv j)).mat * (sourceEnd f hv 0).fourier)) *
      (sourceEnd f hv 0).front.mat = transfer k j w v := by
  exact pair_transfer (k:=k) (h:=spanSize f) (c:=(cuts f).c)
    (cuts f).primal ((cuts f).dual.trans (LinearEquiv.prodComm _ _ _)) (cuts f).dim_eq
    ((Nat.add_comm _ _).trans (cuts f).dim_eq) (cuts f).pair w v
    (fun x hx => (geo k).orthogonal_targetSpan_le_targetKer f.val hw ((cuts f).mem_dual x |>.mpr hx))
    (fun x hx => (geo k).targetSpan_le_sourceKer f.val f.property hv ((cuts f).mem_primal x |>.mpr hx)) j

#print axioms free_transfer
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

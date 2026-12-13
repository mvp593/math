/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePre
import AdaptiveNativeStrokeCross

namespace AdaptiveTape.NativeSite.AstraMint.StrokeScript
open AstraPivot StrokePre
noncomputable section
set_option maxHeartbeats 500000
variable {p k n m : ℕ} {hp : 0 < p} {r : Key k hp} (b : Pin r) (i : Pt r) (c : ZMod n)

def signed (hc : c * p = 1) : Script (Compiles.left (m := m) (mid b i c))
    (2*width p k) (3*width p k + 1) := by
  by_cases hz : phi b i c (vecA b) = 0
  · let a := gather (m := m) false (anchor b) (psi b i c) ((psi_spike b i c).trans hz)
    exact a.retarget (congrArg (Compiles.left (m := m))
      (show gatherPsi b i c = mid b i c from funext fun _ => (mid_of_zero b i c hz).symm))
      le_rfl (Nat.le_succ _)
  · have hn := (b.determinant i c hc).resolve_left hz
    let a : Script (Compiles.left (m := m) (neg b i c)) 0 1 := ⟨[.signL (anchor b)],rfl,le_rfl,le_rfl⟩
    let z := gather (m := m) false (anchor b) (chi b i c) (chi_spike_zero b i c hn)
    exact (a.join z).retarget (congrArg (Compiles.left (m := m))
      (show gatherChi b i c ∘ neg b i c = mid b i c from funext fun _ => (mid_of_ne b i c hz).symm))
      (by omega) (by omega)

def early (hc : c * p = 1) : Script (Compiles.left (m := m) (earlyFn b i c))
    (6*width p k) (9*width p k + 1) := by
  let a := fan (m := m) (anchor b) (-(uA b : Reserve p k n)) (by rw [Pi.neg_apply,uA_anchor,neg_zero])
  let z := fan (m := m) (anchor b) (uA b : Reserve p k n) (uA_anchor b)
  exact ((a.join (signed b i c hc)).join z).retarget rfl (by omega) (by omega)

def prepare [NeZero n] (hc : c * p = 1) :
    Script (Compiles.twin (m := m) ⇑((b.make c hc).prep i)) (15*width p k) (22*width p k + 1) :=
  ((early (m := m) b i c hc).join (cross b)).retarget
    (congrArg (Compiles.twin (m := m)) (prep_eq b i c hc).symm) (by omega) (by omega)

#print axioms signed
#print axioms early
#print axioms prepare
end
end AdaptiveTape.NativeSite.AstraMint.StrokeScript
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

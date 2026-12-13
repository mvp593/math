/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierStripe
import AdaptiveNativePencilExact

/-! Recover each `evalPaths` matrix separately from the universal scalar
query law. In particular, the zero-query path matrix is NOT set to 1. -/
namespace AdaptiveTape.NativeFourier
open NativeMatch NativeCycle NativeSite NativeLarge NativePairLoop.Path
noncomputable section
set_option maxHeartbeats 1000000
variable {p : ℕ} [Fact p.Prime] {l : Limits}

private theorem constant (a : Compiler l) (w m : ℕ) (f : Formula) (s : ℕ) :
    action (p := p) a w m 0 f s = evalPathsLinearMap (M := p) a w (f.paths s 0) := by
  rw [NativeMatch.action,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp [Formula.termVal]
  · intro q _ h
    simp [Formula.termVal,h]

private theorem coordinate (a : Compiler l) (w m : ℕ) (f : Formula) (s q : ℕ)
    (h0 : q ≠ 0) (hq : q < m+1) :
    action (p := p) a w m (Pi.single q 1) f s - action a w m 0 f s =
      evalPathsLinearMap (M := p) a w (f.paths s q) := by
  rw [NativeMatch.action,NativeMatch.action,← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem q (Finset.mem_range.mpr hq)]
  · simp [Formula.termVal,h0]
  · intro j _ h
    simp [Formula.termVal,Pi.single_eq_of_ne h]

namespace Pencil
variable (a : Slice)

/-- The outer ordinal is the live prefix followed by the padded clock,
independent of the unpadded private radix count of this shift. -/
abbrev outer := a.P * capacity a.m
abbrev Data := Vec a.p a.limits.n

def watch (t : (Fin a.S → ZMod a.p) →ₗ[ZMod a.p] ZMod a.p) : Module.End (ZMod a.p) (Data a) :=
  observe (outer a) t

def coeff (w s q : ℕ) : Module.End (ZMod a.p) (Data a) :=
  evalPathsLinearMap (M := a.p) a.layout.compiler w (a.tree.paths s q)

theorem observe_action (w s : ℕ) (hs : s < a.tree.stageLen)
    (t : (Fin a.S → ZMod a.p) →ₗ[ZMod a.p] ZMod a.p)
    (x : ℕ → ZMod a.p) (y : Data a) :
    watch a t (action a.layout.compiler w a.m x a.tree s y) =
      action a.layout.compiler w a.m x a.tree s (watch a t y) :=
  observe_commute a.post a.layout.count t _ _ (matches_tree a (sum_law _ _) w x s hs) y

theorem observe_coeff (w s q : ℕ) (hs : s < a.tree.stageLen) (hq : q < a.m+1)
    (t : (Fin a.S → ZMod a.p) →ₗ[ZMod a.p] ZMod a.p) (y : Data a) :
    watch a t (coeff a w s q y) = coeff a w s q (watch a t y) := by
  unfold coeff
  by_cases h : q = 0
  · subst q
    rw [← constant a.layout.compiler w a.m]
    exact observe_action a w s hs t _ y
  · rw [← coordinate a.layout.compiler w a.m _ _ _ h hq]
    rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, observe_action a w s hs t,
      observe_action a w s hs t]

#print axioms observe_coeff
end Pencil
end
end AdaptiveTape.NativeFourier
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

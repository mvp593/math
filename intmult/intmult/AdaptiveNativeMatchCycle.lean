/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatchProduct
import AdaptiveNativeInterRun
import AdaptiveNativeInterSingle
import Mathlib.Data.List.Forall2

namespace AdaptiveTape.NativeMatch
open NativeCycle NativePairLoop.Path NativeLarge NativeSite
open OAI.LinearAlgebra.FiniteFourier
noncomputable section
set_option maxHeartbeats 1600000
variable {p b N P S : ℕ} [Fact p.Prime]

/-- Corresponding stages transport the full cycle at every offset. Neither
spectator is restricted, so the result holds on the entire padded bank. -/
theorem transfer_cycle (hn : P*b*S = N)
    (L : List (Module.End (ZMod p) (Vec p N)))
    (R : List (Module.End (ZMod p) (Vec p b)))
    (hlen : L.length = R.length)
    (h : ∀ i, i < R.length → ∀ u v y,
      (L[i]?.getD 1) (embed hn u v y) = embed hn u v ((R[i]?.getD 1) y))
    {a : ZMod p} (hc : Cycles R a) : Cycles L a := by
  let rel := fun (r : Module.End (ZMod p) (Vec p b)) (l : Module.End (ZMod p) (Vec p N)) =>
    ∀ u v y, l (embed hn u v y) = embed hn u v (r y)
  have hr : List.Forall₂ rel R L := by
    refine List.forall₂_iff_get.mpr ⟨hlen.symm, fun i hi hj => ?_⟩
    have H := h i hi
    rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at H
    exact H
  intro U V he
  rw [he] at hr
  have hr' := List.rel_append (List.forall₂_drop_append R U V hr) (List.forall₂_take_append R U V hr)
  have H := hc (R.take U.length) (R.drop U.length) (List.take_append_drop _ _).symm
  apply end_eq_smul_one_of_embed hn
  intro u v y
  rw [reverse_prod_embed_apply hn u v _ _ hr'.length_eq.symm _ y, H]
  · rfl
  · intro i hi z
    have hj := hi.trans_le hr'.length_eq.le
    rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
    exact hr'.get hi hj u v z

def physical (a : Slice) (w : ℕ) (sign : Fin a.m → ZMod 2) :=
  (List.range a.tree.stageLen).map
    (action a.layout.compiler w a.m (affineQuery (signField (K := ZMod a.p) sign)) a.tree)

theorem slice_cycle (a : Slice) (w : ℕ) (sign : Fin a.m → ZMod 2)
    (h2 : (2 : ZMod a.p) ≠ 0)
    (h : Matches a.layout.compiler w a.m (affineQuery (signField (K := ZMod a.p) sign))
      a.tree a.layout.valid a.layout.count) :
    Cycles (physical a w sign)
      (binaryPredictorValue ((a.start : ZMod 2) - ∑ j, a.β j)
        (shiftedCount sign a.β) a.start (largeG a.m) : ZMod a.p) := by
  refine transfer_cycle a.layout.count _ _ ?_ ?_ (a.cycle h2 sign)
  · rw [physical,List.length_map,List.length_range,Pencil.len]
  · intro i hi u v y
    rw [Pencil.len] at hi
    rw [physical,List.getElem?_map,List.getElem?_eq_getElem (by simpa using hi),
      List.getElem_range,Option.map_some,Option.getD_some]
    exact h i hi u v y

#print axioms transfer_cycle
#print axioms slice_cycle
end
end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

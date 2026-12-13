/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatchStage
import AdaptiveNativeMatchEmbed
import AdaptiveNativeInterLeft
import AdaptiveNativeInterRight
import AdaptiveNativeInterLeftCol
import AdaptiveNativeInterRightCol
import AdaptiveNativeInterLeftEmb
import AdaptiveNativeInterRightEmb

namespace AdaptiveTape.NativeMatch
open NativeCycle NativePairLoop.Path NativeLarge
noncomputable section
set_option maxHeartbeats 1200000
variable {p m n P S N : ℕ} [Fact p.Prime]

theorem lift_left (hn : P * (m*n) * S = N) (hl : P*m*(n*S) = N)
    (T : Module.End (ZMod p) (Vec p N)) (F : Module.End (ZMod p) (Vec p m))
    (H : ∀ u v y, T (embed hl u v y) = embed hl u v (F y))
    (u : Fin P) (v : Fin S) (y : Vec p (m*n)) :
    T (embed hn u v y) = embed hn u v (conjByEquivFun (prodBasis m n) (leftTensorEnd F) y) := by
  apply linearMap_embed_apply
  intro t
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective t
  rw [column_inter_left (hl := hl), ← embed_single, H]
  exact ((embed_left_supported hn u v _ j (F (Pi.single i 1))
    (fun k r => conjByEquivFun_prodBasis_leftTensorEnd_single_apply F i k j r 1)).trans
    (sum_column_inter_left (hl := hl) u j v _)).symm

theorem lift_right (hn : P * (m*n) * S = N) (hr : P*m*n*S = N)
    (T : Module.End (ZMod p) (Vec p N)) (F : Module.End (ZMod p) (Vec p n))
    (H : ∀ u v y, T (embed hr u v y) = embed hr u v (F y))
    (u : Fin P) (v : Fin S) (y : Vec p (m*n)) :
    T (embed hn u v y) = embed hn u v (conjByEquivFun (prodBasis m n) (rightTensorEnd F) y) := by
  apply linearMap_embed_apply
  intro t
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective t
  rw [column_inter_right (hr := hr), ← embed_single, H]
  exact ((embed_right_supported hn u v i (F (Pi.single j 1)) _
    (fun k r => conjByEquivFun_prodBasis_rightTensorEnd_single_apply F i k j r 1)).trans
    (sum_column_inter_right (hr := hr) u i v _)).symm

abbrev axes (p : ℕ) := largeRadixProd (phaseRadixAt p)

theorem matches_prod {l : Limits} (a : Compiler l) (w q : ℕ) (x : ℕ → ZMod p)
    {f g : Formula} {hf : f.valid} {hg : g.valid}
    (hn : P * (axes p f * axes p g) * S = l.n)
    {hl : P * axes p f * (axes p g * S) = l.n}
    {hr : P * axes p f * axes p g * S = l.n}
    (L : Matches a w q x f hf hl) (R : Matches a w q x g hg hr) :
    Matches a w q x (.prod f g) ⟨hf,hg⟩ (P := P) (S := S) hn := by
  intro s hs u v y
  change s < f.stageLen + g.stageLen at hs
  change Vec p (axes p f * axes p g) at y
  change action a w q x (.prod f g) s (embed hn u v y) =
    embed hn u v ((((realize x f hf).prod (realize x g hg)).ops[s]?.getD 1) y)
  rw [action_prod]
  by_cases h : s < f.stageLen
  · rw [if_pos h,pencil_prod_ops_getElem?_left _ _ h]
    have hi : s < (realize x f hf).ops.length := by rw [Pencil.len]; exact h
    rw [List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]
    apply lift_left hn hl
    simpa only [List.getElem?_eq_getElem hi,Option.getD_some] using L s h
  · rw [if_neg h,pencil_prod_ops_getElem?_right _ _ (Nat.le_of_not_lt h)]
    have hi : s - f.stageLen < (realize x g hg).ops.length := by rw [Pencil.len]; omega
    rw [List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]
    apply lift_right hn hr
    simpa only [List.getElem?_eq_getElem hi,Option.getD_some] using R (s - f.stageLen) (by omega)

#print axioms matches_prod
end
end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

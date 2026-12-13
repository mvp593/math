/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimForm
import AdaptiveNativeSlimIn
import AdaptiveNativeSlimRecover

namespace AdaptiveTape.NativeFourier.Batch
open NativeGood NativeLiveFrame.Radices Matrix
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 512
variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
  (g : Generated p B.m) (hp : 2 < p)

/-- First take the checks in physical order. Only the thin result is routed. -/
theorem slim_forward (x y : Fin n → ZMod p) (r : Fin B.span) (d : Fin B.S) :
    B.unpack g (B.inCheck p (B.form hn x y)) r d =
      (B.H g *ᵥ ((g.setup hp).ι ∘ B.T hn (r,d) x),
       B.H g *ᵥ ((g.setup hp).ι ∘ B.T hn (r,d) y)) := by
  have hm (v : Fin n → ZMod p) : B.T hn (r,d) ((g.setup hp).ι ∘ v) =
      (g.setup hp).ι ∘ B.T hn (r,d) v :=
    funext (B.T_map hn (g.setup hp).ι.toAddMonoidHom (r,d) v)
  apply Prod.ext
  · funext t
    have he := fun k => (B.unpack_form_checkBank hn g hp x y r k t).1
    rw [B.unpack_inCheck_fst g hp,funext he,B.checkBank_read,hm]
  · funext t
    have he := fun k => (B.unpack_form_checkBank hn g hp x y r k t).2
    rw [B.unpack_inCheck_snd g hp,funext he,B.checkBank_read,hm]

include hp in
theorem slim_decoded (hs : p ≤ B.m+2) (x : Fin n → ZMod p) (r : Fin B.span) (d : Fin B.S) :
    B.unpack g (B.decode p (B.inCheck p (B.form hn (B.predict hn x) x))) r d =
      (B.slice (g.setup hp) hn x (r,d)).solved :=
  recover_correct hn g hp hs x (r,d) (B.inCheck p (B.form hn (B.predict hn x) x) r d)
    (B.slim_forward hn g hp (B.predict hn x) x r d)

#print axioms slim_forward
#print axioms slim_decoded
end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

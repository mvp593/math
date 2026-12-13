/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI

namespace AdaptiveTape.NativeFourier.Batch

open scoped Matrix
open AstraSolve NativeLiveFrame.Radices

set_option maxHeartbeats 1500000

variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
  (g : Generated p B.m) (hp : 2 < p)

/-- Unpacking the spatial form applies the Hermite check matrix, in the
extension, to the base-field spatial banks embedded by `ι`.  This is
`AstraSolve.Setup.forward_correct` for `g.solver`, with the two residue
banks read back by `Presentation.read_residues`. -/
theorem unpack_form (x y : Fin n → ZMod p) (r : Fin B.span) (d : Fin B.S) :
    B.unpack g (B.form hn x y) r d =
      (B.H g *ᵥ ((g.setup hp).ι ∘ B.spatial hn x r d),
       B.H g *ᵥ ((g.setup hp).ι ∘ B.spatial hn y r d)) := by
  have hfc := g.solver.forward_correct B.arity (g.setup hp).root
    (residueBuffer (B.spatial hn x r d), residueBuffer (B.spatial hn y r d))
  have h₁ : (pairVec g.P.d g.P.α B.R
        (residueBuffer (B.spatial hn x r d),
         residueBuffer (B.spatial hn y r d))).1 =
      (g.setup hp).ι ∘ B.spatial hn x r d :=
    g.P.read_residues _
  have h₂ : (pairVec g.P.d g.P.α B.R
        (residueBuffer (B.spatial hn x r d),
         residueBuffer (B.spatial hn y r d))).2 =
      (g.setup hp).ι ∘ B.spatial hn y r d :=
    g.P.read_residues _
  rw [show g.solver.P = g.P from rfl] at hfc
  dsimp only at hfc
  rw [h₁, h₂] at hfc
  exact hfc

/-- Componentwise form of `unpack_form`: the `t`-th unpacked check of `x`
(resp. `y`) is the check bank applied to the embedded input. -/
theorem unpack_form_checkBank (x y : Fin n → ZMod p) (r : Fin B.span)
    (d : Fin B.S) (t : Fin B.thin) :
    (B.unpack g (B.form hn x y) r d).1 t =
        B.checkBank hn (B.H g) ((g.setup hp).ι ∘ x) t r d ∧
      (B.unpack g (B.form hn x y) r d).2 t =
        B.checkBank hn (B.H g) ((g.setup hp).ι ∘ y) t r d := by
  rw [B.unpack_form hn g hp x y r d]
  constructor <;> rfl

#print axioms unpack_form
#print axioms unpack_form_checkBank

end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

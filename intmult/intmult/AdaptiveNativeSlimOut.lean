/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI

namespace AdaptiveTape.NativeFourier.Batch

variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
variable (g : Generated p B.m) (hp : 2 < p)

include hp in
theorem unpack_outCheck_fst (a : B.Sheet) (r : Fin B.span) (d : Fin B.S)
    (t : Fin B.thin) :
    (B.unpack g (B.outCheck p a) r d).1 t =
      simultaneousSwapSpectrumInverse B.swaps.ops
        (fun k => (B.unpack g a r k).1 t) d := by
  have hctx : (AstraSolve.Setup.context p B.m).1.1 = g.P.d := by
    have h := g.solver.context_eq B.arity (g.setup hp).root
    rw [h]
    rfl
  have hpair := g.P.valid.read_outward (g.setup hp).twoK B.swaps.ops (a r) t d
  have h1 := (Prod.mk.inj hpair).1
  dsimp only [] at h1
  calc (B.unpack g (B.outCheck p a) r d).1 t
      = (AstraSolve.pairVec g.P.d g.P.α B.thin
          (AstraSolve.outward g.P.d B.thin B.swaps.ops (a r) d)).1 t := by
        simp only [unpack, outCheck, hctx]
    _ = simultaneousSwapSpectrumInverse B.swaps.ops
          (fun k => (AstraSolve.pairVec g.P.d g.P.α B.thin (a r k)).1 t) d := h1
    _ = simultaneousSwapSpectrumInverse B.swaps.ops
          (fun k => (B.unpack g a r k).1 t) d := rfl

include hp in
theorem unpack_outCheck_snd (a : B.Sheet) (r : Fin B.span) (d : Fin B.S)
    (t : Fin B.thin) :
    (B.unpack g (B.outCheck p a) r d).2 t =
      simultaneousSwapSpectrumInverse B.swaps.ops
        (fun k => (B.unpack g a r k).2 t) d := by
  have hctx : (AstraSolve.Setup.context p B.m).1.1 = g.P.d := by
    have h := g.solver.context_eq B.arity (g.setup hp).root
    rw [h]
    rfl
  have hpair := g.P.valid.read_outward (g.setup hp).twoK B.swaps.ops (a r) t d
  have h2 := (Prod.mk.inj hpair).2
  dsimp only [] at h2
  calc (B.unpack g (B.outCheck p a) r d).2 t
      = (AstraSolve.pairVec g.P.d g.P.α B.thin
          (AstraSolve.outward g.P.d B.thin B.swaps.ops (a r) d)).2 t := by
        simp only [unpack, outCheck, hctx]
    _ = simultaneousSwapSpectrumInverse B.swaps.ops
          (fun k => (AstraSolve.pairVec g.P.d g.P.α B.thin (a r k)).2 t) d := h2
    _ = simultaneousSwapSpectrumInverse B.swaps.ops
          (fun k => (B.unpack g a r k).2 t) d := rfl

#print axioms unpack_outCheck_fst
#print axioms unpack_outCheck_snd

end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

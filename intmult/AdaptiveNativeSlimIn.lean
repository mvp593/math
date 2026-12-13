/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI

namespace AdaptiveTape.NativeFourier.Batch
open NativeGood

variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
variable (g : Generated p B.m) (hp : 2 < p)

include hp in
theorem unpack_inCheck_fst (a : B.Sheet) (r : Fin B.span) (d : Fin B.S)
    (t : Fin B.thin) :
    (B.unpack g (B.inCheck p a) r d).1 t =
      B.swaps.read d (fun k => (B.unpack g a r k).1 t) := by
  have hhead : (AstraSolve.Setup.context p B.m).1.1 = g.P.d := by
    rw [g.solver.context_eq B.arity (g.setup hp).root]
    rfl
  have h2 : (2 : Extension p B.m) ≠ 0 := (g.setup hp).twoK
  have key := g.P.valid.read_inward h2 B.swaps.ops (a r) t d
  have h1 := (Prod.mk.inj key).1
  unfold unpack inCheck
  rw [hhead]
  exact h1

include hp in
theorem unpack_inCheck_snd (a : B.Sheet) (r : Fin B.span) (d : Fin B.S)
    (t : Fin B.thin) :
    (B.unpack g (B.inCheck p a) r d).2 t =
      B.swaps.read d (fun k => (B.unpack g a r k).2 t) := by
  have hhead : (AstraSolve.Setup.context p B.m).1.1 = g.P.d := by
    rw [g.solver.context_eq B.arity (g.setup hp).root]
    rfl
  have h2 : (2 : Extension p B.m) ≠ 0 := (g.setup hp).twoK
  have key := g.P.valid.read_inward h2 B.swaps.ops (a r) t d
  have h2' := (Prod.mk.inj key).2
  unfold unpack inCheck
  rw [hhead]
  exact h2'

#print axioms unpack_inCheck_fst
#print axioms unpack_inCheck_snd

end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

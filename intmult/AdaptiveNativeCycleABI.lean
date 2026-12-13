/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ClockAdvance
import AdaptiveNativePencilScalar

namespace AdaptiveTape.NativeCycle
open NativePairLoop.Path
noncomputable section
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- Stages are stored in execution order, so the endomorphism of a list
is its reversed product. Every split is a permitted cyclic starting point. -/
def Cycles (l : List (Module.End R M)) (a : R) : Prop :=
  ∀ u v, l = u ++ v → (v ++ u).reverse.prod = a • (1 : Module.End R M)

def padded (l : List (Module.End R M)) (b : ℕ) := l ++ List.replicate (b-l.length) 1

def stages {b : ℕ} (l : List (Module.End R M)) : ZMod b → Module.End R M :=
  fun i => l[i.val]?.getD 1

def clockList {b : ℕ} (q : R) (l r : List (Module.End R M)) :
    List (Module.End R (ClockRows b M)) :=
  List.replicate b (leftAdvance (stages (b := b) l) + rightAdvance q (stages (b := b) r))

#print axioms clockList
end
end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

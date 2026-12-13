/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleMap
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Algebra.Equiv

namespace AdaptiveTape.NativeCycle

noncomputable section

variable {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- Conjugation of endomorphisms of `M` by the coordinate equivalence
`Basis.equivFun` of a finite basis `b`, as an `R`-algebra equivalence
`Module.End R M ≃ₐ[R] Module.End R (ι → R)`. -/
def conjByEquivFun [Finite ι] (b : Module.Basis ι R M) :
    Module.End R M ≃ₐ[R] Module.End R (ι → R) :=
  b.equivFun.conjAlgEquiv R

/-- The conjugated endomorphism is `b.equivFun ∘ f ∘ b.equivFun.symm`. -/
theorem conjByEquivFun_apply [Finite ι] (b : Module.Basis ι R M) (f : Module.End R M) :
    conjByEquivFun b f =
      b.equivFun.toLinearMap ∘ₗ f ∘ₗ b.equivFun.symm.toLinearMap :=
  LinearEquiv.conjAlgEquiv_apply _ _

/-- Transport of `Cycles` along conjugation by `Basis.equivFun`:
if the list `l` of endomorphisms of `M` is a cycle with scalar `a`,
then its image under conjugation by `b.equivFun` is a cycle with the
same scalar `a` on `ι → R`. This is `Cycles.map` applied to the
algebra homomorphism underlying `conjByEquivFun b`. -/
theorem Cycles.basisConj [Finite ι] (b : Module.Basis ι R M)
    {l : List (Module.End R M)} {a : R} (h : Cycles l a) :
    Cycles (l.map (conjByEquivFun b).toAlgHom) a :=
  h.map (conjByEquivFun b).toAlgHom

/-- Explicit coordinate formula for a conjugated endomorphism: at
coordinate `i`, `(conjByEquivFun b f) x` is the finite sum over `j` of the
`i`-th `b.repr`-entry of `f (b j)` times the input coordinate `x j`. -/
theorem conjByEquivFun_apply_coord [Fintype ι] (b : Module.Basis ι R M)
    (f : Module.End R M) (x : ι → R) (i : ι) :
    (conjByEquivFun b f) x i = ∑ j, b.repr (f (b j)) i * x j := by
  have hx : b.equivFun.symm x = ∑ j, x j • b j := b.equivFun_symm_apply x
  have h1 : (conjByEquivFun b f) x = b.equivFun (f (∑ j, x j • b j)) := by
    rw [conjByEquivFun_apply]
    simp [hx]
  rw [h1, map_sum, map_sum]
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [Module.Basis.equivFun_apply, mul_comm]

/-- The transported-list version of the coordinate formula: each element
of the mapped list acts at coordinate `i` by the finite `repr` sum. -/
theorem conjByEquivFun_map_apply_coord [Fintype ι] (b : Module.Basis ι R M)
    (f : Module.End R M) (x : ι → R) (i : ι) :
    ((conjByEquivFun b).toAlgHom f) x i = ∑ j, b.repr (f (b j)) i * x j :=
  conjByEquivFun_apply_coord b f x i

#print axioms conjByEquivFun_apply
#print axioms Cycles.basisConj
#print axioms conjByEquivFun_apply_coord
#print axioms conjByEquivFun_map_apply_coord

end

end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleABI
import Mathlib.LinearAlgebra.TensorProduct.Tower

namespace AdaptiveTape.NativeCycle

open scoped TensorProduct

noncomputable section

variable {R S M : Type} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M]

/-- Splitting a mapped list: any decomposition of `l.map f` as `u ++ v`
comes from a decomposition of `l` (take/drop at the length of `u`). -/
private theorem exists_map_split {α β : Type*} (f : α → β) {l : List α}
    {u v : List β} (h : l.map f = u ++ v) :
    ∃ u0 v0 : List α, l = u0 ++ v0 ∧ u = u0.map f ∧ v = v0.map f := by
  refine ⟨l.take u.length, l.drop u.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · rw [List.map_take, h]
    exact (List.take_left).symm
  · rw [List.map_drop, h]
    simp

/-- Base change of a cycle: if every cyclic rotation of `l` multiplies to
`a • 1` over `R`, then every cyclic rotation of the base-changed list
multiplies to `(algebraMap R S a) • 1` over `S`, on `S ⊗[R] M`. -/
theorem Cycles.baseChange {l : List (Module.End R M)} {a : R} (h : Cycles l a) :
    Cycles (l.map fun f => LinearMap.baseChange S f) (algebraMap R S a) := by
  intro u v huv
  obtain ⟨u0, v0, hl, hu, hv⟩ := exists_map_split (fun f => LinearMap.baseChange S f) huv
  have hmain := h u0 v0 hl
  -- The mapped rotation is the image, under the base-change algebra hom,
  -- of the original rotation product.
  have hprod :
      ((v ++ u).reverse).prod
        = Module.End.baseChangeHom R S M ((v0 ++ u0).reverse.prod) := by
    have hfun : (fun f => LinearMap.baseChange S f)
        = ⇑(Module.End.baseChangeHom R S M) := rfl
    rw [hfun] at hu hv
    rw [map_list_prod, List.map_reverse, List.map_append, ← hu, ← hv]
  rw [hprod, hmain]
  -- The algebra hom sends `a • 1` to `(algebraMap R S a) • 1`.
  rw [map_smul, map_one]
  exact algebra_compatible_smul S a (1 : Module.End S (S ⊗[R] M))

/-- Base change preserves commuting endomorphisms. -/
theorem baseChange_commute {f g : Module.End R M} (h : Commute f g) :
    Commute (LinearMap.baseChange S f) (LinearMap.baseChange S g) := by
  have hmul := congrArg (Module.End.baseChangeHom R S M) h.eq
  rw [map_mul, map_mul] at hmul
  exact hmul

/-- Alias: `Commute` after base change. -/
theorem Commute.baseChange {f g : Module.End R M} (h : Commute f g) :
    Commute (LinearMap.baseChange S f) (LinearMap.baseChange S g) :=
  baseChange_commute h

#print axioms Cycles.baseChange
#print axioms baseChange_commute
#print axioms Commute.baseChange

end

end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

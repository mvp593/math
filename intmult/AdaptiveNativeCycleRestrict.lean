/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleABI

namespace AdaptiveTape.NativeCycle

/-- Restricting scalars in a cycle: if every cyclic rotation of `l` has
`S`-linear product equal to `(algebraMap R S a) • 1`, then every cyclic
rotation of the `R`-restricted list has product `a • 1`. -/
theorem Cycles.restrictScalars {R S M : Type} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module S M] [Module R M]
    [IsScalarTower R S M] {l : List (Module.End S M)} {a : R}
    (h : Cycles l (algebraMap R S a)) :
    Cycles (l.map (fun f => LinearMap.restrictScalars R f)) a := by
  classical
  intro u v huv
  -- Restriction of scalars preserves products of endomorphisms.
  have hprod : ∀ xs : List (Module.End S M),
      (xs.map (fun f => LinearMap.restrictScalars R f)).prod =
        LinearMap.restrictScalars R xs.prod := by
    intro xs
    induction xs with
    | nil =>
        ext x
        rfl
    | cons f xs ih =>
        simp only [List.map_cons, List.prod_cons, ih]
        ext x
        rfl
  -- Split `l` at the same point where `u` splits the mapped list.
  set k := u.length with hk
  have hk_le : u.length ≤
      (l.map (fun f => LinearMap.restrictScalars R f)).length := by
    rw [huv]
    simp
  have htake : (l.map (fun f => LinearMap.restrictScalars R f)).take k = u := by
    have : k = u.length := hk
    rw [huv, this, List.take_left]
  have hdrop : (l.map (fun f => LinearMap.restrictScalars R f)).drop k = v := by
    have : k = u.length := hk
    rw [huv, this, List.drop_left]
  have hu' : (l.take k).map (fun f => LinearMap.restrictScalars R f) = u := by
    rw [List.map_take]
    exact htake
  have hv' : (l.drop k).map (fun f => LinearMap.restrictScalars R f) = v := by
    rw [List.map_drop]
    exact hdrop
  have hsplit : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
  have hS := h (l.take k) (l.drop k) hsplit
  calc (v ++ u).reverse.prod
      = (((l.drop k ++ l.take k).reverse).map
          (fun f => LinearMap.restrictScalars R f)).prod := by
        simp only [← hv', ← hu', List.reverse_append, List.map_append,
          List.map_reverse]
    _ = LinearMap.restrictScalars R ((l.drop k ++ l.take k).reverse.prod) := hprod _
    _ = LinearMap.restrictScalars R
          ((algebraMap R S a) • (1 : Module.End S M)) := by rw [hS]
    _ = a • (1 : Module.End R M) := by
        ext x
        simp [algebraMap_smul]

#print axioms Cycles.restrictScalars

end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

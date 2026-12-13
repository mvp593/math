/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleABI

namespace AdaptiveTape.NativeCycle

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- Product (concatenation) of two cyclic stage lists: if every cyclic
rotation of `l` has reversed product `a • 1` and every cyclic rotation of
`r` has reversed product `c • 1`, then every cyclic rotation of `l ++ r`
has reversed product `(a * c) • 1`.

In the intended use (handoff chapter 03, "Product" case) the stages of the
two children act on separate registers, hence commute pointwise
(`hcomm`); in fact the cyclic hypotheses alone already force the result:
a rotation of `l ++ r` either splits inside `l` (leaving a full rotation
of `r`, whose reversed product is `c • 1`, to be moved past by centrality
of scalars) or splits inside `r` (symmetrically). -/
theorem Cycles.append {l r : List (Module.End R M)} {a c : R}
    (hl : Cycles l a) (hr : Cycles r c)
    (hcomm : ∀ x ∈ l, ∀ y ∈ r, Commute x y) :
    Cycles (l ++ r) (a * c) := by
  intro u v huv
  -- The full reversed products of the two children.
  have hrevL : l.reverse.prod = a • (1 : Module.End R M) := by
    simpa using hl [] l (by simp)
  have hrevR : r.reverse.prod = c • (1 : Module.End R M) := by
    simpa using hr [] r (by simp)
  rcases List.append_eq_append_iff.mp huv.symm with ⟨w, hw1, hw2⟩ | ⟨w, hw1, hw2⟩
  · -- Case 1: `l = u ++ w` and `v = w ++ r` (the split point lies in `l`).
    have e1 : u.reverse.prod * w.reverse.prod = a • (1 : Module.End R M) := by
      simpa [List.reverse_append, List.prod_append] using hl u w hw1
    rw [hw2]
    simp only [List.append_assoc, List.reverse_append, List.prod_append]
    rw [hrevR, smul_mul_assoc, mul_smul_comm, one_mul, e1, smul_smul, mul_comm]
  · -- Case 2: `u = l ++ w` and `r = w ++ v` (the split point lies in `r`).
    have e2 : w.reverse.prod * v.reverse.prod = c • (1 : Module.End R M) := by
      have h := hr w v hw2
      simpa [List.reverse_append, List.prod_append] using h
    rw [hw1]
    simp only [List.append_assoc, List.reverse_append, List.prod_append]
    rw [hrevL, smul_mul_assoc, mul_smul_comm, one_mul, e2, smul_smul]

#print axioms Cycles.append

end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleABI
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace AdaptiveTape.NativeCycle

noncomputable section

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- An algebra homomorphism between endomorphism algebras over the same
scalar ring `R` transports a cyclic scalar product: every cyclic rotation
of the mapped list is the image of the corresponding rotation of the
original list, hence again `a • 1`. -/
theorem Cycles.map (F : Module.End R M →ₐ[R] Module.End R N) {l : List (Module.End R M)}
    {a : R} (h : Cycles l a) : Cycles (l.map F) a := by
  intro u' v' huv'
  set n := u'.length with hn
  have hnle : n ≤ l.length := by
    have hlen := congrArg List.length huv'
    simp [hn] at hlen ⊢
    omega
  have hu : u' = (l.take n).map F := by
    rw [List.map_take, huv']
    exact List.take_left.symm
  have hv : v' = (l.drop n).map F := by
    rw [List.map_drop, huv']
    exact List.drop_left.symm
  have hsplit : l = l.take n ++ l.drop n := (List.take_append_drop n l).symm
  have hcyc := h (l.take n) (l.drop n) hsplit
  have hFsmul : F (a • (1 : Module.End R M)) = a • (1 : Module.End R N) := by
    rw [show a • (1 : Module.End R M) = algebraMap R (Module.End R M) a from
      (Algebra.algebraMap_eq_smul_one a).symm, F.commutes,
      Algebra.algebraMap_eq_smul_one]
  calc ((v' ++ u').reverse).prod
      = F (((l.drop n) ++ (l.take n)).reverse.prod) := by
        rw [hu, hv, ← List.map_append, ← List.map_reverse, ← map_list_prod]
    _ = F (a • (1 : Module.End R M)) := by rw [hcyc]
    _ = a • (1 : Module.End R N) := hFsmul

/-- The singleton list consisting of the scalar endomorphism `a • 1` is a
cycle with scalar `a`: its only splits are the two trivial ones, and in
both cases the (reversed) product is `a • 1`. -/
theorem Cycles.singleton (a : R) : Cycles [a • (1 : Module.End R M)] a := by
  intro u v h
  cases u with
  | nil =>
    simp only [List.nil_append] at h
    subst h
    simp
  | cons x xs =>
    cases xs with
    | nil =>
      cases v with
      | nil =>
        simp only [List.append_nil] at h
        simp [List.head_eq_of_cons_eq h]
      | cons y ys => simp at h
    | cons y ys => simp at h

#print axioms Cycles.map
#print axioms Cycles.singleton

end

end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

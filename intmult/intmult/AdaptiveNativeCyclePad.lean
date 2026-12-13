/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleABI

namespace AdaptiveTape.NativeCycle

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- A list all of whose entries are the identity has product `1`. -/
private lemma prod_eq_one_of_forall_one (l : List (Module.End R M))
    (h : ∀ x ∈ l, x = 1) : l.prod = 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have hx : x = 1 := h x (by simp)
      have hxs : ∀ y ∈ xs, y = 1 := fun y hy => h y (List.mem_cons_of_mem x hy)
      simp [List.prod_cons, hx, ih hxs]

/-- The reversed product of an identity-only list is `1`. -/
private lemma reverse_prod_eq_one_of_forall_one (l : List (Module.End R M))
    (h : ∀ x ∈ l, x = 1) : l.reverse.prod = 1 :=
  prod_eq_one_of_forall_one l.reverse (fun x hx => h x (List.mem_reverse.mp hx))

/-- Padding to length `b` (when `l.length ≤ b`) has length exactly `b`. -/
theorem length_padded (l : List (Module.End R M)) {b : ℕ} (h : l.length ≤ b) :
    (padded l b).length = b := by
  unfold padded
  rw [List.length_append, List.length_replicate]
  omega

/-- Padding a list of stages by identity stages preserves its cyclic product:
inserting identity replicates into the execution order does not change the
scalar obtained at any cyclic starting point.  (For `b ≤ l.length` the
replicate count is `0`, so this is also the unpadded statement.) -/
theorem cycles_padded {l : List (Module.End R M)} {a : R} (hl : Cycles l a) (b : ℕ) :
    Cycles (padded l b) a := by
  intro u v huv
  unfold padded at huv
  rcases List.append_eq_append_iff.mp huv with ⟨m, hum, hmv⟩ | ⟨m, hlm, hmv⟩
  · -- `u = l ++ m` and `m ++ v` is all identities.
    have hm : ∀ x ∈ m, x = 1 := by
      intro x hx
      have hx' : x ∈ m ++ v := List.mem_append_left v hx
      rw [← hmv] at hx'
      exact List.mem_replicate.mp hx' |>.2
    have hv : ∀ x ∈ v, x = 1 := by
      intro x hx
      have hx' : x ∈ m ++ v := List.mem_append_right m hx
      rw [← hmv] at hx'
      exact List.mem_replicate.mp hx' |>.2
    subst hum
    calc (v ++ (l ++ m)).reverse.prod
        = (m.reverse.prod * l.reverse.prod) * v.reverse.prod := by
          rw [List.reverse_append, List.reverse_append, List.prod_append, List.prod_append]
      _ = l.reverse.prod := by
          rw [reverse_prod_eq_one_of_forall_one m hm,
            reverse_prod_eq_one_of_forall_one v hv, one_mul, mul_one]
      _ = a • (1 : Module.End R M) := by
          have := hl l [] (by simp)
          simpa using this
  · -- `l = u ++ m` and `v = m ++ replicate _ 1`.
    subst hmv
    calc ((m ++ List.replicate (b - l.length) 1) ++ u).reverse.prod
        = u.reverse.prod *
            ((List.replicate (b - l.length) (1 : Module.End R M)).reverse.prod *
              m.reverse.prod) := by
          rw [List.reverse_append, List.reverse_append, List.prod_append, List.prod_append]
      _ = u.reverse.prod * m.reverse.prod := by
          rw [List.reverse_replicate, List.prod_replicate, one_pow, one_mul]
      _ = (m ++ u).reverse.prod := by
          rw [List.reverse_append, List.prod_append]
      _ = a • (1 : Module.End R M) := hl u m hlm

#print axioms cycles_padded
#print axioms length_padded

end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleABI

namespace AdaptiveTape.NativeCycle

noncomputable section

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- The product (in reverse-list order) of a list all of whose entries are `T`
is `T` raised to the length of the list. This is proved directly by induction,
so it applies in the noncommutative endomorphism ring and includes length `0`. -/
private theorem prod_reverse_eq_pow_of_forall_eq
    (T : Module.End R M) :
    ∀ l : List (Module.End R M), (∀ x ∈ l, x = T) →
      l.reverse.prod = T ^ l.length := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x xs ih =>
      intro hx
      have hxT : x = T := hx x (by simp)
      have hxs : ∀ y ∈ xs, y = T := fun y hy => hx y (by simp [hy])
      simp [List.reverse_cons, List.prod_append, hxT, ih hxs, pow_succ]

/-- Replicate one stage `T` exactly `b` times. If `T ^ b = a • 1`, then every
cyclic rotation of the replicated list has reverse product `a • 1`.

This includes `b = 0`: then the hypothesis is `1 = a • 1`, and the empty
rotation has product `1`, so the conclusion is precisely that hypothesis. -/
theorem Cycles.replicate (T : Module.End R M) (b : ℕ) {a : R}
    (hT : T ^ b = a • (1 : Module.End R M)) :
    Cycles (List.replicate b T) a := by
  intro u v huv
  have hmem : ∀ x ∈ v ++ u, x = T := by
    intro x hx
    have hx' : x ∈ u ++ v := by
      simp only [List.mem_append] at hx ⊢
      tauto
    rw [← huv] at hx'
    exact (List.mem_replicate.mp hx').2
  have hlen : (v ++ u).length = b := by
    have h := congrArg List.length huv
    simp only [List.length_append, List.length_replicate] at h
    rw [List.length_append]
    omega
  calc (v ++ u).reverse.prod = T ^ (v ++ u).length :=
        prod_reverse_eq_pow_of_forall_eq T (v ++ u) hmem
    _ = T ^ b := by rw [hlen]
    _ = a • (1 : Module.End R M) := hT

/-- Negate exactly the first stage of a nonempty stage list, presented here
with the list in cons form. Every cyclic rotation product then changes sign:
in a rotation in which the negated stage is at the head of the rotated list
the sign appears at the right end of the reversed product, and in every other
rotation it appears in the middle; in both cases the factor `(-T)` replaces
`T` in the same position of the reversed product. The resulting scalar is
`-a`. -/
theorem Cycles.negate {T : Module.End R M} {ts : List (Module.End R M)} {a : R}
    (h : Cycles (T :: ts) a) :
    Cycles ((-T) :: ts) (-a) := by
  intro u v huv
  -- The original, unnegated rotation obtained from the same split position.
  cases u with
  | nil =>
      -- `v = (-T) :: ts`; compare with the split `[] ++ (T :: ts)`.
      simp only [List.nil_append] at huv
      subst huv
      have horig := h [] (T :: ts) rfl
      simp only [List.append_nil] at horig ⊢
      calc ((-T) :: ts).reverse.prod
          = ts.reverse.prod * (-T) := by
            simp [List.reverse_cons, List.prod_append]
        _ = - (ts.reverse.prod * T) := by rw [mul_neg]
        _ = - ((T :: ts).reverse.prod) := by
            congr 1
            simp [List.reverse_cons, List.prod_append]
        _ = - (a • (1 : Module.End R M)) := by rw [horig]
        _ = (-a) • (1 : Module.End R M) := by rw [neg_smul]
  | cons x u' =>
      -- From `(x :: u') ++ v = (-T) :: ts`, `x = -T` and `u' ++ v = ts`.
      simp only [List.cons_append, List.cons.injEq] at huv
      obtain ⟨rfl, huv'⟩ := huv
      have horig := h (T :: u') v (by
        rw [List.cons_append]
        exact congrArg (T :: ·) huv')
      calc (v ++ ((-T) :: u')).reverse.prod
          = (u'.reverse.prod * (-T)) * v.reverse.prod := by
            simp [List.reverse_append, List.reverse_cons, List.prod_append,
              mul_assoc]
        _ = - ((u'.reverse.prod * T) * v.reverse.prod) := by
            rw [mul_neg, neg_mul]
        _ = - ((v ++ (T :: u')).reverse.prod) := by
            congr 1
            simp [List.reverse_append, List.reverse_cons, List.prod_append,
              mul_assoc]
        _ = - (a • (1 : Module.End R M)) := by rw [horig]
        _ = (-a) • (1 : Module.End R M) := by rw [neg_smul]

/-- General nonempty form of `Cycles.negate`: negating the head stage of any
nonempty list negates its cyclic scalar. -/
theorem Cycles.negate_of_ne_nil {l : List (Module.End R M)} {a : R}
    (h : Cycles l a) (hl : l ≠ []) :
    Cycles (match l with
      | [] => ([] : List (Module.End R M))
      | T :: ts => (-T) :: ts) (-a) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons T ts => exact Cycles.negate h

#print axioms Cycles.replicate
#print axioms Cycles.negate
#print axioms Cycles.negate_of_ne_nil

end

end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

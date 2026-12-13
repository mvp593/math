/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePrepareOrder
import AdaptiveNativeStrokeFunctionOrder

/-! # Link `StrokePrepareOrder.rank` to `FunctionOrder.posEquiv`, and bank perms

Chapters 03/04 of `intmult-handoff/completion-proof` (deterministic order
by construction; trace/list order): the generic, route-free content.

For every finite type `α`, every noncomputable-effective ordering list
`xs` permuting `Finset.univ.toList`, and every `a : α`, the first-index
tally `AdaptiveTape.StrokeMinor.PrepareOrder35.rank xs a` is exactly the
position `((FunctionOrder.posEquiv hx).symm a).val` of `a` in `xs`.

Moreover the generic sum-append and product banks preserve the
permutation-of-univ property in each factor:
`sumBank xs ys ~ univ.toList` for `α ⊕ β` and
`prodBank xs ys ~ univ.toList` for `α × β`, for arbitrary finite
`α, β` and factor lists permuting `univ.toList`.  No route-specific
(preparation/align) facts are used.  All parameters vary universally;
nothing is specialised to a particular size. -/

namespace AdaptiveTape.StrokeMinor.RankLinkSlim37

open AdaptiveTape.StrokeMinor.PrepareOrder35
open AdaptiveTape.StrokeMinor.FunctionOrder

noncomputable section

/-- **Rank–position link**: for `xs` permuting `Finset.univ.toList`, the
`PrepareOrder35.rank` tally of `a` is the `Fin xs.length` position of
`a` under `FunctionOrder.posEquiv hx`, read back as a natural. -/
theorem rank_eq_posEquiv_symm_val {α : Type} [Fintype α] [DecidableEq α]
    {xs : List α} (hx : xs.Perm Finset.univ.toList) (a : α) :
    AdaptiveTape.StrokeMinor.PrepareOrder35.rank xs a =
      ((AdaptiveTape.StrokeMinor.FunctionOrder.posEquiv hx).symm a).val := by
  have hget : xs.get ((AdaptiveTape.StrokeMinor.FunctionOrder.posEquiv hx).symm a) = a := by
    rw [← AdaptiveTape.StrokeMinor.FunctionOrder.posEquiv_apply]
    exact Equiv.apply_symm_apply _ _
  have h := AdaptiveTape.StrokeMinor.PrepareOrder35.rank_get
    (AdaptiveTape.StrokeMinor.FunctionOrder.nodup hx)
    ((AdaptiveTape.StrokeMinor.FunctionOrder.posEquiv hx).symm a)
  rw [hget] at h
  exact h

/-- The position equivalence sends the rank index back to `a`. -/
theorem posEquiv_rank_eq {α : Type} [Fintype α] [DecidableEq α]
    {xs : List α} (hx : xs.Perm Finset.univ.toList) (a : α) :
    AdaptiveTape.StrokeMinor.FunctionOrder.posEquiv hx
        ⟨AdaptiveTape.StrokeMinor.PrepareOrder35.rank xs a,
          by
            rw [rank_eq_posEquiv_symm_val hx a]
            exact ((AdaptiveTape.StrokeMinor.FunctionOrder.posEquiv hx).symm a).isLt⟩ = a := by
  have hlt : AdaptiveTape.StrokeMinor.PrepareOrder35.rank xs a < xs.length := by
    have := ((AdaptiveTape.StrokeMinor.FunctionOrder.posEquiv hx).symm a).isLt
    rwa [rank_eq_posEquiv_symm_val hx a]
  rw [AdaptiveTape.StrokeMinor.FunctionOrder.posEquiv_apply, List.get_eq_getElem]
  exact AdaptiveTape.StrokeMinor.PrepareOrder35.get_rank hlt

/-- **`sumBank` preserves `Perm Finset.univ.toList`** in each factor,
for arbitrary finite types `α, β`. -/
theorem perm_sumBank_univ {α β : Type} [Fintype α] [Fintype β]
    {xs : List α} {ys : List β}
    (hx : xs.Perm Finset.univ.toList) (hy : ys.Perm Finset.univ.toList) :
    (AdaptiveTape.StrokeMinor.PrepareOrder35.sumBank xs ys).Perm
      (Finset.univ : Finset (α ⊕ β)).toList := by
  refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun z => ?_
  · exact AdaptiveTape.StrokeMinor.PrepareOrder35.nodup_sumBank
      (AdaptiveTape.StrokeMinor.PrepareOrder35.nodup_of_perm_univ hx)
      (AdaptiveTape.StrokeMinor.PrepareOrder35.nodup_of_perm_univ hy)
  · constructor
    · intro _
      simp
    · intro _
      cases z with
      | inl a =>
        have ha : a ∈ xs :=
          AdaptiveTape.StrokeMinor.PrepareOrder35.mem_of_perm_univ hx a
        unfold AdaptiveTape.StrokeMinor.PrepareOrder35.sumBank
        exact List.mem_append_left _ (List.mem_map_of_mem ha)
      | inr b =>
        have hb : b ∈ ys :=
          AdaptiveTape.StrokeMinor.PrepareOrder35.mem_of_perm_univ hy b
        unfold AdaptiveTape.StrokeMinor.PrepareOrder35.sumBank
        exact List.mem_append_right _ (List.mem_map_of_mem hb)

/-- **`prodBank` preserves `Perm Finset.univ.toList`** in each factor,
for arbitrary finite types `α, β`. -/
theorem perm_prodBank_univ {α β : Type} [Fintype α] [Fintype β]
    {xs : List α} {ys : List β}
    (hx : xs.Perm Finset.univ.toList) (hy : ys.Perm Finset.univ.toList) :
    (AdaptiveTape.StrokeMinor.PrepareOrder35.prodBank xs ys).Perm
      (Finset.univ : Finset (α × β)).toList := by
  refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun z => ?_
  · exact AdaptiveTape.StrokeMinor.PrepareOrder35.nodup_prodBank
      (AdaptiveTape.StrokeMinor.PrepareOrder35.nodup_of_perm_univ hx)
      (AdaptiveTape.StrokeMinor.PrepareOrder35.nodup_of_perm_univ hy)
  · constructor
    · intro _
      simp
    · intro _
      obtain ⟨a, b⟩ := z
      unfold AdaptiveTape.StrokeMinor.PrepareOrder35.prodBank
      exact List.mem_product.mpr
        ⟨AdaptiveTape.StrokeMinor.PrepareOrder35.mem_of_perm_univ hx a,
          AdaptiveTape.StrokeMinor.PrepareOrder35.mem_of_perm_univ hy b⟩

/-- Combined link: rank equals the `posEquiv` position in each factor,
and both banks permute `univ.toList`.  All types and lists vary. -/
theorem rankLink_and_bankPerms {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {xs : List α} {ys : List β}
    (hx : xs.Perm Finset.univ.toList) (hy : ys.Perm Finset.univ.toList)
    (a : α) (b : β) :
    AdaptiveTape.StrokeMinor.PrepareOrder35.rank xs a =
        ((AdaptiveTape.StrokeMinor.FunctionOrder.posEquiv hx).symm a).val ∧
      AdaptiveTape.StrokeMinor.PrepareOrder35.rank ys b =
        ((AdaptiveTape.StrokeMinor.FunctionOrder.posEquiv hy).symm b).val ∧
      (AdaptiveTape.StrokeMinor.PrepareOrder35.sumBank xs ys).Perm
        (Finset.univ : Finset (α ⊕ β)).toList ∧
      (AdaptiveTape.StrokeMinor.PrepareOrder35.prodBank xs ys).Perm
        (Finset.univ : Finset (α × β)).toList :=
  ⟨rank_eq_posEquiv_symm_val hx a, rank_eq_posEquiv_symm_val hy b,
    perm_sumBank_univ hx hy, perm_prodBank_univ hx hy⟩

#print axioms rank_eq_posEquiv_symm_val
#print axioms posEquiv_rank_eq
#print axioms perm_sumBank_univ
#print axioms perm_prodBank_univ
#print axioms rankLink_and_bankPerms

end

end AdaptiveTape.StrokeMinor.RankLinkSlim37
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeSupport
import AdaptiveNativeStrokeFunctionOrder
import AdaptiveNativeStrokeIncident

/-! # Effective outer order of `FarRectangles.LabelKey h p k hp`

Support first (the deterministic `StrokeSupport.supportList`), then, for
each support `s`, the `List.product` of

* all active functions `↑s.val → FarRectangles.Key h p k hp`, listed by
  `StrokeFunctionOrder.functionsList` along the coordinate list
  `StrokeIncident.coords (fun i => i ∈ s.val)`, using an assumed
  equivalence `FarRectangles.Key h p k hp ≃ Fin M`, and
* all inactive functions `{i // i ∉ s.val} → FarRectangles.Word h k`,
  listed by `functionsList` along
  `coords (fun i => i ∉ s.val)`, using an assumed equivalence
  `FarRectangles.Word h k ≃ Fin N`.

The coordinate-list permutations are assumed (exactly as instructed);
the permutation property of `functionsList` itself is proved here from
the packed-digit definition, so no `StrokeFunctionWire` import is needed.
All of `h p k M N hp` and the equivalences vary.  No polynomial layer.
-/

namespace AdaptiveTape.StrokeMinor.OuterOrder

open OAI.Computability.NearSquareRoot
open AdaptiveTape.AstraPivot
open AdaptiveTape.StrokeMinor.SupportCover
open AdaptiveTape.StrokeMinor.FunctionOrder
open AdaptiveTape.StrokeMinor.Incidence

noncomputable section

variable {h p k M N : ℕ} {hp : 0 < p}

/-- Fintype instance for inner rectangle keys (unfold the sigma/product/pi
abbreviation; needed for the function types over a support). -/
noncomputable instance keyFintypeInst : Fintype (FarRectangles.Key h p k hp) := by
  classical
  unfold FarRectangles.Key
  infer_instance

/-- Fintype instance for words. -/
noncomputable instance wordFintypeInst : Fintype (FarRectangles.Word h k) := by
  classical
  unfold FarRectangles.Word
  infer_instance

/-- `functionsList` (packed digits along a permuting list `l`, values
transported along `e : V ≃ Fin M`) permutes all functions `U → V`.
Proved directly from the digit definition; this is the content queued
as `StrokeFunctionWire.functions_perm`, proved here in place. -/
theorem functionsList_perm_univ {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [Fintype (U → V)] {l : List U}
    (hl : l.Perm Finset.univ.toList) (e : V ≃ Fin M) :
    (functionsList hl e).Perm Finset.univ.toList := by
  -- Candidate inverse of the packed-digit map.
  set g : (U → V) → Fin (M ^ l.length) :=
    fun f => (Digits.packEquiv M l.length) (fun j => e (f (l.get j))) with hg
  have hleft : Function.LeftInverse g (digitFun hl e) := by
    intro i
    have hfun : (fun j => e (digitFun hl e i (l.get j)))
        = (Digits.packEquiv M l.length).symm i := by
      funext j
      show e (digitFun hl e i (l.get j))
        = (Digits.packEquiv M l.length).symm i j
      unfold digitFun
      rw [posEquiv_symm_get hl j]
      simp
    show g (digitFun hl e i) = i
    rw [hg]
    simp only [hfun]
    exact Equiv.apply_symm_apply _ _
  have hright : Function.RightInverse g (digitFun hl e) := by
    intro f
    funext u
    have hget : l.get ((posEquiv hl).symm u) = u := by
      have h := Equiv.apply_symm_apply (posEquiv hl) u
      rw [posEquiv_apply] at h
      exact h
    show digitFun hl e (g f) u = f u
    simp only [digitFun, hg, Equiv.symm_apply_apply, hget, Equiv.symm_apply_apply]
  have hbij : Function.Bijective (digitFun hl e) :=
    Function.bijective_iff_has_inverse.mpr ⟨g, hleft, hright⟩
  refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList Finset.univ)).mpr fun f => ?_
  · unfold functionsList
    exact List.nodup_ofFn.mpr hbij.injective
  · simp only [Finset.mem_toList, Finset.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := hbij.surjective f
    exact List.mem_ofFn.mpr ⟨i, hi⟩

/-- Active functions for a support `s`, in `coords` order, via
`functionsList` with the assumed inner-key equivalence. -/
def activeList (eKey : FarRectangles.Key h p k hp ≃ Fin M)
    (hAct : ∀ s : FarRectangles.Support h p,
      (coords (fun i => i ∈ s.val)).Perm Finset.univ.toList)
    (s : FarRectangles.Support h p) :
    List (↑s.val → FarRectangles.Key h p k hp) :=
  functionsList (hAct s) eKey

/-- Inactive word functions for a support `s`, in `coords` order, via
`functionsList` with the assumed word equivalence. -/
def inactiveList (eWord : FarRectangles.Word h k ≃ Fin N)
    (hInact : ∀ s : FarRectangles.Support h p,
      (coords (fun i => i ∉ s.val)).Perm Finset.univ.toList)
    (s : FarRectangles.Support h p) :
    List ({i : Fin h // i ∉ s.val} → FarRectangles.Word h k) :=
  functionsList (hInact s) eWord

/-- The explicit outer order of all `FarRectangles.LabelKey h p k hp`:
support first in `supportList` order; within each support, the
`List.product` of the active inner-key functions (slow coordinate)
with the inactive word functions. -/
def outerList (eKey : FarRectangles.Key h p k hp ≃ Fin M)
    (eWord : FarRectangles.Word h k ≃ Fin N)
    (hAct : ∀ s : FarRectangles.Support h p,
      (coords (fun i => i ∈ s.val)).Perm Finset.univ.toList)
    (hInact : ∀ s : FarRectangles.Support h p,
      (coords (fun i => i ∉ s.val)).Perm Finset.univ.toList) :
    List (FarRectangles.LabelKey h p k hp) :=
  (supportList h p).sigma fun s =>
    List.product (activeList eKey hAct s) (inactiveList eWord hInact s)

theorem activeList_perm_univ (eKey : FarRectangles.Key h p k hp ≃ Fin M)
    (hAct : ∀ s : FarRectangles.Support h p,
      (coords (fun i => i ∈ s.val)).Perm Finset.univ.toList)
    (s : FarRectangles.Support h p) :
    (activeList eKey hAct s).Perm Finset.univ.toList :=
  functionsList_perm_univ (hAct s) eKey

theorem inactiveList_perm_univ (eWord : FarRectangles.Word h k ≃ Fin N)
    (hInact : ∀ s : FarRectangles.Support h p,
      (coords (fun i => i ∉ s.val)).Perm Finset.univ.toList)
    (s : FarRectangles.Support h p) :
    (inactiveList eWord hInact s).Perm Finset.univ.toList :=
  functionsList_perm_univ (hInact s) eWord

theorem outerList_nodup (eKey : FarRectangles.Key h p k hp ≃ Fin M)
    (eWord : FarRectangles.Word h k ≃ Fin N)
    (hAct : ∀ s : FarRectangles.Support h p,
      (coords (fun i => i ∈ s.val)).Perm Finset.univ.toList)
    (hInact : ∀ s : FarRectangles.Support h p,
      (coords (fun i => i ∉ s.val)).Perm Finset.univ.toList) :
    (outerList eKey eWord hAct hInact).Nodup := by
  unfold outerList
  refine List.Nodup.sigma nodup_supportList fun s => ?_
  refine List.Nodup.product ?_ ?_
  · exact ((activeList_perm_univ eKey hAct s).nodup_iff).mpr
      (Finset.nodup_toList Finset.univ)
  · exact ((inactiveList_perm_univ eWord hInact s).nodup_iff).mpr
      (Finset.nodup_toList Finset.univ)

theorem mem_outerList (eKey : FarRectangles.Key h p k hp ≃ Fin M)
    (eWord : FarRectangles.Word h k ≃ Fin N)
    (hAct : ∀ s : FarRectangles.Support h p,
      (coords (fun i => i ∈ s.val)).Perm Finset.univ.toList)
    (hInact : ∀ s : FarRectangles.Support h p,
      (coords (fun i => i ∉ s.val)).Perm Finset.univ.toList)
    (r : FarRectangles.LabelKey h p k hp) :
    r ∈ outerList eKey eWord hAct hInact := by
  obtain ⟨s, fa, fi⟩ := r
  have hfa : fa ∈ activeList eKey hAct s :=
    (activeList_perm_univ eKey hAct s).symm.subset
      (Finset.mem_toList.mpr (Finset.mem_univ fa))
  have hfi : fi ∈ inactiveList eWord hInact s :=
    (inactiveList_perm_univ eWord hInact s).symm.subset
      (Finset.mem_toList.mpr (Finset.mem_univ fi))
  exact List.mem_sigma.mpr ⟨mem_supportList s, List.mem_product.mpr ⟨hfa, hfi⟩⟩

/-- **Headline**: the explicit support-first / product-of-functions
list `outerList` is a permutation of all
`FarRectangles.LabelKey h p k hp`, for arbitrary `h p k M N hp` and
assumed equivalences `eKey`, `eWord` and coordinate-list permutations. -/
theorem outerList_perm_univ (eKey : FarRectangles.Key h p k hp ≃ Fin M)
    (eWord : FarRectangles.Word h k ≃ Fin N)
    (hAct : ∀ s : FarRectangles.Support h p,
      (coords (fun i => i ∈ s.val)).Perm Finset.univ.toList)
    (hInact : ∀ s : FarRectangles.Support h p,
      (coords (fun i => i ∉ s.val)).Perm Finset.univ.toList) :
    (outerList eKey eWord hAct hInact).Perm Finset.univ.toList := by
  refine (List.perm_ext_iff_of_nodup
    (outerList_nodup eKey eWord hAct hInact)
    (Finset.nodup_toList Finset.univ)).mpr fun r => ?_
  simp only [Finset.mem_toList, Finset.mem_univ, iff_true]
  exact mem_outerList eKey eWord hAct hInact r

#print axioms functionsList_perm_univ
#print axioms outerList_nodup
#print axioms mem_outerList
#print axioms outerList_perm_univ

end

end AdaptiveTape.StrokeMinor.OuterOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

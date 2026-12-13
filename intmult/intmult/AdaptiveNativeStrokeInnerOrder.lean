/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFunctionOrder
import AdaptiveNativeStrokeSupport
import AdaptiveNativeStrokeIncident

/-! # Effective inner order of all `FarRectangles.Key h p k hp`

Chapters 03/04 order discipline (completion-proof): explicit lists built
by construction, support first, then the `(first,second)` letter pair,
then all active-coordinate rectangle functions (anchor excluded), then
all inactive-coordinate letter functions.  All parameters
`h p k M N hp l eLetter ekey` vary universally.

`InnerOrderSlim35` avoids StrokeFunctionWire: the needed
`functionsList` permutation is proved locally below from
`StrokeFunctionOrder.FunctionOrder.functionsList`/`digitFun`.
No `Poly` layer here (separate worker). -/

namespace AdaptiveTape.StrokeMinor.InnerOrderSlim35

open OAI.Computability.NearSquareRoot
open AdaptiveTape.StrokeMinor

noncomputable section

variable {h p k M N : ℕ} {hp : 0 < p}

abbrev Letter (k : ℕ) := LetterRectangles.Letter k
abbrev ActIdx {h p : ℕ} (hp : 0 < p) (s : FarRectangles.Support h p) : Type :=
  ↥(s.val.erase (FarRectangles.anchor hp s).val)
abbrev InactIdx {h p : ℕ} (s : FarRectangles.Support h p) : Type :=
  {i : Fin h // i ∉ s.val}


/-- `Incidence.coords` for any decidable predicate permutes `univ`. -/
theorem coords_perm {hh : ℕ} (P : Fin hh → Prop) [DecidablePred P] :
    (Incidence.coords P).Perm Finset.univ.toList := by
  have hnd : (Incidence.coords P).Nodup := by
    unfold Incidence.coords
    apply List.Nodup.filterMap _ (List.nodup_finRange hh)
    intro a a' b ha hb
    rw [Option.mem_def] at ha hb
    by_cases haP : P a <;> by_cases ha'P : P a' <;>
      simp [haP, ha'P] at ha hb
    exact congrArg Subtype.val (ha.trans hb.symm)
  refine (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr fun x => ?_
  simp [Incidence.mem_coords x]

theorem mem_of_perm_univ {α : Type*} [Fintype α] {l : List α}
    (hl : l.Perm Finset.univ.toList) (x : α) : x ∈ l :=
  hl.symm.subset (Finset.mem_toList.mpr (Finset.mem_univ x))

theorem perm_univ_of_nodup_mem {α : Type*} [Fintype α] {l : List α}
    (hnd : l.Nodup) (hmem : ∀ x : α, x ∈ l) :
    l.Perm Finset.univ.toList :=
  (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr fun x => by
    simp [hmem x]

/-- Local proof of `StrokeFunctionWire.functions_perm` for
`FunctionOrder.functionsList` (no downstream import). -/
theorem functionsList_perm_local {U V : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq V] [Fintype (U → V)] {Mm : ℕ} {ll : List U}
    (hll : ll.Perm Finset.univ.toList) (ee : V ≃ Fin Mm) :
    (FunctionOrder.functionsList hll ee).Perm Finset.univ.toList := by
  have hinj : Function.Injective (FunctionOrder.digitFun hll ee) := by
    intro i j hij
    apply Equiv.injective (AdaptiveTape.AstraPivot.Digits.packEquiv Mm ll.length).symm
    funext t
    have h := congrFun hij (FunctionOrder.posEquiv hll t)
    simp only [FunctionOrder.digitFun, Equiv.symm_apply_apply] at h
    exact ee.symm.injective h
  have hnd : (FunctionOrder.functionsList hll ee).Nodup :=
    List.nodup_ofFn.mpr hinj
  refine (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr fun f => ?_
  simp only [Finset.mem_toList, Finset.mem_univ, iff_true]
  apply List.mem_ofFn.mpr
  refine ⟨(AdaptiveTape.AstraPivot.Digits.packEquiv Mm ll.length)
    (fun t => ee (f (FunctionOrder.posEquiv hll t))), ?_⟩
  funext u
  show ee.symm ((AdaptiveTape.AstraPivot.Digits.packEquiv Mm ll.length).symm
      ((AdaptiveTape.AstraPivot.Digits.packEquiv Mm ll.length) _)
      ((FunctionOrder.posEquiv hll).symm u)) = f u
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have hpos := FunctionOrder.posEquiv_apply hll ((FunctionOrder.posEquiv hll).symm u)
  rw [Equiv.apply_symm_apply] at hpos
  rw [hpos]
  exact Equiv.symm_apply_apply _ _

theorem hlAct (hp : 0 < p) (s : FarRectangles.Support h p) :
    (Incidence.coords (fun i => i ∈ s.val.erase (FarRectangles.anchor hp s).val)).Perm
      Finset.univ.toList := by
  apply perm_univ_of_nodup_mem
  · exact (coords_perm _).nodup_iff.mpr (Finset.nodup_toList _)
  · intro x; exact Incidence.mem_coords x

theorem hlInact (s : FarRectangles.Support h p) :
    (Incidence.coords (fun i => i ∉ s.val)).Perm Finset.univ.toList :=
  coords_perm _

/-- Ordered tail for fixed support: letter pair, then active functions,
then inactive functions, innermost last. -/
def keyTail (hp : 0 < p) (l : List (Letter k)) (eLetter : Letter k ≃ Fin M)
    (ekey : LetterRectangles.Key k ≃ Fin N) (s : FarRectangles.Support h p) :
    List ((Letter k × Letter k) × (ActIdx hp s → LetterRectangles.Key k) ×
      (InactIdx s → Letter k)) :=
  (List.product l l).flatMap fun pr =>
    (FunctionOrder.functionsList (hlAct hp s) ekey).flatMap fun fa =>
      List.map (fun fi => (pr, fa, fi))
        (FunctionOrder.functionsList (hlInact s) eLetter)

/-- All far rectangle keys: support (`StrokeSupport.supportList`) first,
then `keyTail`.  All parameters vary. -/
def keysList (hp : 0 < p) (l : List (Letter k)) (eLetter : Letter k ≃ Fin M)
    (ekey : LetterRectangles.Key k ≃ Fin N) :
    List (FarRectangles.Key h p k hp) :=
  (SupportCover.supportList h p).flatMap fun s =>
    List.map (fun t => (⟨s, t⟩ : FarRectangles.Key h p k hp)) (keyTail hp l eLetter ekey s)

theorem pairList_perm {l : List (Letter k)} (hl : l.Perm Finset.univ.toList) :
    (List.product l l).Perm Finset.univ.toList := by
  apply perm_univ_of_nodup_mem
  · exact (FunctionOrder.nodup hl).product (FunctionOrder.nodup hl)
  · intro x
    obtain ⟨a, b⟩ := x
    rw [show l.product l = l ×ˢ l from rfl, List.mem_product]
    exact ⟨mem_of_perm_univ hl a, mem_of_perm_univ hl b⟩

theorem keyTail_perm (hp : 0 < p) {l : List (Letter k)}
    (hl : l.Perm Finset.univ.toList) (eLetter : Letter k ≃ Fin M)
    (ekey : LetterRectangles.Key k ≃ Fin N) (s : FarRectangles.Support h p) :
    (keyTail hp l eLetter ekey s).Perm Finset.univ.toList := by
  have hActPerm := functionsList_perm_local (hlAct hp s) ekey
  have hInactPerm := functionsList_perm_local (hlInact s) eLetter
  have hActNodup : (FunctionOrder.functionsList (hlAct hp s) ekey).Nodup :=
    (List.Perm.nodup_iff hActPerm).mpr (Finset.nodup_toList _)
  have hInactNodup : (FunctionOrder.functionsList (hlInact s) eLetter).Nodup :=
    (List.Perm.nodup_iff hInactPerm).mpr (Finset.nodup_toList _)
  have hPairNodup : (List.product l l).Nodup := (pairList_perm hl).nodup_iff.mpr
    (Finset.nodup_toList _)
  apply perm_univ_of_nodup_mem
  · -- Nodup by nested `nodup_flatMap`: disjoint fibres at each level.
    rw [keyTail, List.nodup_flatMap]
    constructor
    · intro pr _
      rw [List.nodup_flatMap]
      constructor
      · intro fa _
        apply List.Nodup.map _ hInactNodup
        intro x y hxy
        exact congrArg Prod.snd (congrArg Prod.snd hxy)
      · apply List.Pairwise.imp _ hActNodup
        intro fa fa' hne
        rw [Function.onFun, List.disjoint_left]
        intro t ht ht'
        obtain ⟨fi, _, rfl⟩ := List.mem_map.mp ht
        obtain ⟨fi', _, hfi'⟩ := List.mem_map.mp ht'
        exact hne (congrArg Prod.fst (congrArg Prod.snd hfi')).symm
    · apply List.Pairwise.imp _ hPairNodup
      intro pr pr' hne
      rw [Function.onFun, List.disjoint_left]
      intro t ht ht'
      obtain ⟨fa, _, hfa⟩ := List.mem_flatMap.mp ht
      obtain ⟨fa', _, hfa'⟩ := List.mem_flatMap.mp ht'
      obtain ⟨fi, _, hfi⟩ := List.mem_map.mp hfa
      obtain ⟨fi', _, hfi'⟩ := List.mem_map.mp hfa'
      exact hne ((congrArg Prod.fst hfi).trans (congrArg Prod.fst hfi').symm)
  · intro t
    obtain ⟨pr, fa, fi⟩ := t
    rw [keyTail]
    exact List.mem_flatMap.mpr ⟨pr, mem_of_perm_univ (pairList_perm hl) pr,
      List.mem_flatMap.mpr ⟨fa, mem_of_perm_univ hActPerm fa,
        List.mem_map.mpr ⟨fi, mem_of_perm_univ hInactPerm fi, rfl⟩⟩⟩

/-- **Headline**: the explicit `keysList` (support, letter pair, active
functions excluding anchor, inactive functions) permutes all
`FarRectangles.Key h p k hp`, for all varying parameters. -/
theorem keysList_perm_univ {hh : ℕ} (hp : 0 < p) {l : List (Letter k)}
    (hl : l.Perm Finset.univ.toList) (eLetter : Letter k ≃ Fin M)
    (ekey : LetterRectangles.Key k ≃ Fin N) :
    (@keysList hh p k M N hp l eLetter ekey).Perm Finset.univ.toList := by
  apply perm_univ_of_nodup_mem
  · rw [keysList, List.nodup_flatMap]
    constructor
    · intro s _
      apply List.Nodup.map _ ((keyTail_perm hp hl eLetter ekey s).nodup_iff.mpr
        (Finset.nodup_toList _))
      intro x y hxy
      exact eq_of_heq (Sigma.mk.inj_iff.mp hxy).2
    · apply List.Pairwise.imp _ SupportCover.nodup_supportList
      intro s s' hne
      rw [Function.onFun, List.disjoint_left]
      intro t ht ht'
      obtain ⟨u, _, hu⟩ := List.mem_map.mp ht
      obtain ⟨u', _, hu'⟩ := List.mem_map.mp ht'
      have h1 : t.1 = s := by rw [← hu]
      have h2 : t.1 = s' := by rw [← hu']
      exact hne (h1.symm.trans h2)
  · intro r
    obtain ⟨s, pr, fa, fi⟩ := r
    rw [keysList]
    exact List.mem_flatMap.mpr ⟨s, SupportCover.mem_supportList s,
      List.mem_map.mpr ⟨(pr, fa, fi),
        mem_of_perm_univ (keyTail_perm hp hl eLetter ekey s) (pr, fa, fi), rfl⟩⟩

#print axioms keysList_perm_univ
#print axioms keyTail_perm
#print axioms coords_perm
#print axioms functionsList_perm_local

end
end AdaptiveTape.StrokeMinor.InnerOrderSlim35
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

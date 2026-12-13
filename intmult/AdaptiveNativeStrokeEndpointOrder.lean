/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.InterchangeStageLedger

/-!
# Explicit effective enumerations of stage endpoints and rank terms

For the rectangles of `Interchange.StageLedger`
(`OAI.Computability.NearSquareRoot.Interchange.StageLedger`), the endpoint
type `Endpoint r side = Σ v, Incident r side v` and the rank-term type
`RankTerm r side sel = Σ s, Option (Incident r side (sel s))` are enumerated
explicitly, in blocks:

* endpoints: for each label `v` in an arbitrary permutation list `Llist` of
  `Finset.univ`, every incident rectangle key at `v`, filtered from an
  arbitrary permutation list `Blist` of `Finset.univ` for `B`;
* rank terms: for each selected index `s` in an arbitrary permutation list
  `Hlist` of `Finset.univ`, first the singleton term `none`, then every
  incident rectangle key at `sel s`, filtered from `Blist`.

No order on `Llist`, `Blist` or `Hlist` is assumed: each is only required to
be a permutation of `Finset.univ.toList`.  Both blocks are proved to be
permutations of the corresponding `Finset.univ.toList`, for arbitrary
`L B S`, rectangle family `r`, side, and selector `sel`.  This is the pure
list-level content behind the endpoint/rank enumerations used by the five
`StageRoute` table layers (`partials`, `mix`, `scatter`, `collect`,
`finishTable`); no polynomial/price execution is claimed here.
-/

namespace AdaptiveTape.StrokeMinor.EndpointOrder

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.Interchange.StageLedger

noncomputable section

variable {L B S : Type*} [DecidableEq L] [Fintype L] [Fintype B] [Fintype S]

/-- The optional incident key at `v` determined by a rectangle index `b`. -/
def incidentOption (r : B → Rectangle L) (side : Bool) (v : L) (b : B) :
    Option (Incident r side v) :=
  if h : v ∈ if side then (r b).destinations else (r b).sources then
    some ⟨b, h⟩
  else
    none

theorem incidentOption_eq_some {r : B → Rectangle L} {side : Bool} {v : L} {b : B}
    {x : Incident r side v} :
    incidentOption r side v b = some x ↔ b = x.1 := by
  unfold incidentOption
  by_cases h : v ∈ if side then (r b).destinations else (r b).sources
  · rw [dif_pos h]
    constructor
    · intro hx
      exact congrArg Subtype.val (Option.some.inj hx)
    · intro hx
      subst hx
      exact congrArg some (Subtype.ext rfl)
  · rw [dif_neg h]
    constructor
    · intro hcontra
      cases hcontra
    · intro hb
      subst hb
      exact False.elim (h x.2)

/-- All incident rectangle keys at `v`, filtered from the list `Blist`. -/
def incidentKeys (r : B → Rectangle L) (side : Bool) (v : L) (Blist : List B) :
    List (Incident r side v) :=
  Blist.filterMap (incidentOption r side v)

theorem mem_incidentKeys {r : B → Rectangle L} {side : Bool} {v : L} {Blist : List B}
    {x : Incident r side v} :
    x ∈ incidentKeys r side v Blist ↔ x.1 ∈ Blist := by
  constructor
  · intro hx
    rw [incidentKeys, List.mem_filterMap] at hx
    obtain ⟨b, hb, hfb⟩ := hx
    have := incidentOption_eq_some.mp hfb
    rwa [← this]
  · intro hx
    rw [incidentKeys, List.mem_filterMap]
    refine ⟨x.1, hx, ?_⟩
    exact incidentOption_eq_some.mpr rfl

theorem nodup_incidentKeys {r : B → Rectangle L} {side : Bool} {v : L} {Blist : List B}
    (hBlist : Blist.Nodup) : (incidentKeys r side v Blist).Nodup := by
  apply List.Nodup.filterMap _ hBlist
  intro a a' y ha ha'
  have h1 : a = y.1 := incidentOption_eq_some.mp ha
  have h2 : a' = y.1 := incidentOption_eq_some.mp ha'
  rw [h1, h2]

/-- Membership in a permutation list of `Finset.univ`. -/
theorem mem_of_perm_univ {α : Type*} [Fintype α] {l : List α}
    (hl : List.Perm l Finset.univ.toList) (a : α) : a ∈ l :=
  (List.Perm.mem_iff hl).mpr (Finset.mem_toList.mpr (Finset.mem_univ a))

/-- Injectivity of `Sigma.mk v` on incident keys. -/
theorem injective_sigmaMk_incident {r : B → Rectangle L} {side : Bool} (v : L) :
    Function.Injective (Sigma.mk v : Incident r side v → Endpoint r side) := by
  intro x y h
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

/-- The explicit effective endpoint enumeration: labels in `Llist` order,
each contributing its incident keys filtered from `Blist`. -/
def endpointList (r : B → Rectangle L) (side : Bool) (Llist : List L) (Blist : List B) :
    List (Endpoint r side) :=
  Llist.flatMap fun v => (incidentKeys r side v Blist).map (Sigma.mk v)

theorem nodup_endpointList {r : B → Rectangle L} {side : Bool} {Llist : List L}
    {Blist : List B} (hL : Llist.Nodup) (hB : Blist.Nodup) :
    (endpointList r side Llist Blist).Nodup := by
  rw [endpointList, List.nodup_flatMap]
  refine ⟨fun v _ => (nodup_incidentKeys hB).map (injective_sigmaMk_incident v), ?_⟩
  apply hL.pairwise_of_forall_ne
  intro v _ w _ hne
  rw [Function.onFun, List.disjoint_left]
  intro e hev hew
  rw [List.mem_map] at hev hew
  obtain ⟨_, _, hv⟩ := hev
  obtain ⟨_, _, hw⟩ := hew
  apply hne
  have h1 : e.1 = v := by rw [← hv]
  have h2 : e.1 = w := by rw [← hw]
  rw [← h1, h2]

theorem endpointList_perm_univ {r : B → Rectangle L} {side : Bool} {Llist : List L}
    {Blist : List B} (hL : List.Perm Llist Finset.univ.toList)
    (hB : List.Perm Blist Finset.univ.toList) :
    List.Perm (endpointList r side Llist Blist) (Finset.univ : Finset (Endpoint r side)).toList := by
  have hnodup : (endpointList r side Llist Blist).Nodup :=
    nodup_endpointList (hL.nodup_iff.mpr (Finset.nodup_toList _))
      (hB.nodup_iff.mpr (Finset.nodup_toList _))
  rw [List.perm_ext_iff_of_nodup hnodup (Finset.nodup_toList _)]
  intro e
  constructor
  · intro _
    exact Finset.mem_toList.mpr (Finset.mem_univ e)
  · intro _
    obtain ⟨v, b⟩ := e
    rw [endpointList, List.mem_flatMap]
    refine ⟨v, mem_of_perm_univ hL v, ?_⟩
    rw [List.mem_map]
    exact ⟨b, mem_incidentKeys.mpr (mem_of_perm_univ hB b.1), rfl⟩

/-- One rank block: the singleton `none` first, then the incident terms at
the selected label `sel s`, filtered from `Blist`. -/
def rankTerms (r : B → Rectangle L) (side : Bool) (sel : S → L) (s : S) (Blist : List B) :
    List (RankTerm r side sel) :=
  ⟨s, none⟩ :: (incidentKeys r side (sel s) Blist).map (fun b => ⟨s, some b⟩)

/-- The explicit effective rank enumeration over `Hlist`. -/
def rankList (r : B → Rectangle L) (side : Bool) (sel : S → L) (Hlist : List S)
    (Blist : List B) : List (RankTerm r side sel) :=
  Hlist.flatMap (fun s => rankTerms r side sel s Blist)

theorem injective_sigmaMk_some {r : B → Rectangle L} {side : Bool} {sel : S → L} (s : S) :
    Function.Injective
      (fun b : Incident r side (sel s) => (⟨s, some b⟩ : RankTerm r side sel)) := by
  intro x y h
  have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact Option.some.inj h2

theorem fst_eq_of_mem_rankTerms {r : B → Rectangle L} {side : Bool} {sel : S → L} {s : S}
    {Blist : List B} {t : RankTerm r side sel} (ht : t ∈ rankTerms r side sel s Blist) :
    t.1 = s := by
  rw [rankTerms, List.mem_cons, List.mem_map] at ht
  rcases ht with rfl | ⟨_, _, rfl⟩
  · rfl
  · rfl

theorem nodup_rankTerms {r : B → Rectangle L} {side : Bool} {sel : S → L} {s : S}
    {Blist : List B} (hB : Blist.Nodup) : (rankTerms r side sel s Blist).Nodup := by
  rw [rankTerms, List.nodup_cons]
  refine ⟨?_, (nodup_incidentKeys hB).map (injective_sigmaMk_some s)⟩
  intro hmem
  rw [List.mem_map] at hmem
  obtain ⟨b, _, hb⟩ := hmem
  have h2 := eq_of_heq (Sigma.mk.inj_iff.mp hb).2
  simp at h2

theorem nodup_rankList {r : B → Rectangle L} {side : Bool} {sel : S → L} {Hlist : List S}
    {Blist : List B} (hH : Hlist.Nodup) (hB : Blist.Nodup) :
    (rankList r side sel Hlist Blist).Nodup := by
  rw [rankList, List.nodup_flatMap]
  refine ⟨fun s _ => nodup_rankTerms hB, ?_⟩
  apply hH.pairwise_of_forall_ne
  intro s _ t _ hne
  rw [Function.onFun, List.disjoint_left]
  intro e hes het
  apply hne
  have h1 : e.1 = s := fst_eq_of_mem_rankTerms hes
  have h2 : e.1 = t := fst_eq_of_mem_rankTerms het
  rw [← h1, h2]

theorem rankList_perm_univ {r : B → Rectangle L} {side : Bool} {sel : S → L}
    {Hlist : List S} {Blist : List B} (hH : List.Perm Hlist Finset.univ.toList)
    (hB : List.Perm Blist Finset.univ.toList) :
    List.Perm (rankList r side sel Hlist Blist) (Finset.univ : Finset (RankTerm r side sel)).toList := by
  have hnodup : (rankList r side sel Hlist Blist).Nodup :=
    nodup_rankList (hH.nodup_iff.mpr (Finset.nodup_toList _))
      (hB.nodup_iff.mpr (Finset.nodup_toList _))
  rw [List.perm_ext_iff_of_nodup hnodup (Finset.nodup_toList _)]
  intro t
  constructor
  · intro _
    exact Finset.mem_toList.mpr (Finset.mem_univ t)
  · intro _
    obtain ⟨s, o⟩ := t
    rw [rankList, List.mem_flatMap]
    refine ⟨s, mem_of_perm_univ hH s, ?_⟩
    rw [rankTerms]
    cases o with
    | none => exact List.mem_cons_self
    | some b =>
      apply List.mem_cons_of_mem
      rw [List.mem_map]
      exact ⟨b, mem_incidentKeys.mpr (mem_of_perm_univ hB b.1), rfl⟩

#print axioms incidentOption_eq_some
#print axioms mem_incidentKeys
#print axioms nodup_incidentKeys
#print axioms endpointList_perm_univ
#print axioms rankList_perm_univ

end

end AdaptiveTape.StrokeMinor.EndpointOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

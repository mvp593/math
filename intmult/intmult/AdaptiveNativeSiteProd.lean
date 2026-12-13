/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleJoin
import AdaptiveNativeCycleMap
import AdaptiveNativeCycleTensor

namespace AdaptiveTape.NativeSite

open NativePairLoop.Path
open NativeCycle
open scoped TensorProduct

noncomputable section

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The stage list on `M ⊗[R] N` obtained by placing the `M`-stages on the
left tensor factor and the `N`-stages on the right tensor factor
(handoff chapter 03, product case). -/
def siteList (l : List (Module.End R M)) (r : List (Module.End R N)) :
    List (Module.End R (M ⊗[R] N)) :=
  (l.map (leftTensorEnd (R := R) (M := M) (N := N))) ++
    (r.map (rightTensorEnd (R := R) (M := M) (N := N)))

theorem length_siteList (l : List (Module.End R M)) (r : List (Module.End R N)) :
    (siteList l r).length = l.length + r.length := by
  simp [siteList]

/-- Main product theorem: the site list is cyclic with scalar `a * c`. -/
theorem cycles_siteList {l : List (Module.End R M)} {r : List (Module.End R N)}
    {a c : R} (hl : Cycles l a) (hr : Cycles r c) :
    Cycles (siteList l r) (a * c) := by
  refine Cycles.append (Cycles.map leftTensorEnd hl) (Cycles.map rightTensorEnd hr) ?_
  intro x hx y hy
  obtain ⟨x', -, rfl⟩ := List.mem_map.mp hx
  obtain ⟨y', -, rfl⟩ := List.mem_map.mp hy
  exact left_right_commute x' y'

theorem siteList_getElem_left {l : List (Module.End R M)} {r : List (Module.End R N)}
    {i : ℕ} (hi : i < l.length) (h : i < (siteList l r).length) :
    (siteList l r)[i] =
      (l.map (leftTensorEnd (R := R) (M := M) (N := N)))[i]'(by
        simp only [List.length_map]; exact hi) := by
  have hi' : i < (l.map (leftTensorEnd (R := R) (M := M) (N := N))).length := by
    simp only [List.length_map]; exact hi
  simp only [siteList, List.getElem_append_left hi']

theorem siteList_getElem_right {l : List (Module.End R M)} {r : List (Module.End R N)}
    {i j : ℕ} (h : i < (siteList l r).length) (hi : i = l.length + j) :
    (siteList l r)[i] =
      (r.map (rightTensorEnd (R := R) (M := M) (N := N)))[j]'(by
        simp only [List.length_map]; simp [siteList] at h; omega) := by
  subst hi
  have hle : (l.map (leftTensorEnd (R := R) (M := M) (N := N))).length ≤ l.length + j := by
    simp only [List.length_map]; omega
  have h2 := List.getElem_append_right (as := l.map (leftTensorEnd (R := R) (M := M) (N := N)))
    (bs := r.map (rightTensorEnd (R := R) (M := M) (N := N))) hle (h₂ := h)
  simp only [List.length_map, Nat.add_sub_cancel_left] at h2
  exact h2

theorem siteList_getElem?_left {l : List (Module.End R M)} {r : List (Module.End R N)}
    {i : ℕ} (hi : i < l.length) :
    (siteList l r)[i]? =
      Option.map (leftTensorEnd (R := R) (M := M) (N := N)) l[i]? := by
  have hi' : i < (l.map (leftTensorEnd (R := R) (M := M) (N := N))).length := by
    simp only [List.length_map]; exact hi
  simp only [siteList, List.getElem?_append_left hi', List.getElem?_map]

theorem siteList_getElem?_right {l : List (Module.End R M)} {r : List (Module.End R N)}
    {i : ℕ} (hi : l.length ≤ i) :
    (siteList l r)[i]? =
      Option.map (rightTensorEnd (R := R) (M := M) (N := N)) r[i - l.length]? := by
  have hle : (l.map (leftTensorEnd (R := R) (M := M) (N := N))).length ≤ i := by
    simp only [List.length_map]; exact hi
  simp only [siteList, List.getElem?_append_right hle, List.length_map, List.getElem?_map]

#print axioms length_siteList
#print axioms cycles_siteList
#print axioms siteList_getElem_left
#print axioms siteList_getElem_right
#print axioms siteList_getElem?_left
#print axioms siteList_getElem?_right

end

end AdaptiveTape.NativeSite
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

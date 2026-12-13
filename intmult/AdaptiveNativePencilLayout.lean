/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePencilTree

namespace AdaptiveTape.NativePairLoop.Path

namespace Formula

/-- Preorder renumbering of sum-node ids into the interval starting at `k`.
For a sum, the node itself gets `k`, its left subtree starts at `k+1`, and
its right subtree starts after the left subtree's whole `treeSize` block.
For a product, the left subtree occupies `[k, k+u.treeSize)` and the right
subtree starts at `k+u.treeSize`.  Leaves carry no node ids. -/
def renumber (k : ℕ) : Formula → Formula
  | .leaf cs => .leaf cs
  | .prod u v => .prod (renumber k u) (renumber (k + u.treeSize) v)
  | .sum _ b u v => .sum k b (renumber (k + 1) u) (renumber (k + 1 + u.treeSize) v)

/-- Ids occurring at sum nodes, in preorder. -/
def sumIds : Formula → List ℕ
  | .leaf _ => []
  | .prod u v => u.sumIds ++ v.sumIds
  | .sum id _ u v => id :: (u.sumIds ++ v.sumIds)

/-- The (renumbered) ids touched by `f` when laid out starting at `k`. -/
def touchedIds (k : ℕ) (f : Formula) : List ℕ := (renumber k f).sumIds

/-- The clock id carried by a token, if any.  Coefficient tokens carry none. -/
def tokId : Tok → Option ℕ
  | .coeff _ _ => none
  | .clockTest id _ _ _ => some id
  | .phase id => some id
  | .advance id _ => some id

theorem treeSize_renumber (k : ℕ) (f : Formula) :
    (renumber k f).treeSize = f.treeSize := by
  induction f generalizing k with
  | leaf cs => rfl
  | prod u v hu hv => simp [renumber, treeSize, hu, hv]
  | sum id b u v hu hv => simp [renumber, treeSize, hu, hv]

theorem grade_renumber (k : ℕ) (f : Formula) :
    (renumber k f).grade = f.grade := by
  induction f generalizing k with
  | leaf cs => rfl
  | prod u v hu hv => simp [renumber, grade, hu, hv]
  | sum id b u v hu hv => simp [renumber, grade, hu, hv]

theorem stageLen_renumber (k : ℕ) (f : Formula) :
    (renumber k f).stageLen = f.stageLen := by
  induction f generalizing k with
  | leaf cs => rfl
  | prod u v hu hv => simp [renumber, stageLen, hu, hv]
  | sum id b u v hu hv => simp [renumber, stageLen, hu, hv]

theorem valid_renumber (k : ℕ) (f : Formula) : f.valid → (renumber k f).valid := by
  induction f generalizing k with
  | leaf cs => intro _; trivial
  | prod u v hu hv =>
    intro h
    simp only [renumber, valid] at h ⊢
    exact ⟨hu k h.1, hv _ h.2⟩
  | sum id b u v hu hv =>
    intro h
    simp only [renumber, valid] at h ⊢
    refine ⟨hu _ h.1, hv _ h.2.1, ?_⟩
    have hu' := stageLen_renumber (k + 1) u
    have hv' := stageLen_renumber (k + 1 + u.treeSize) v
    rw [hu', hv']
    exact h.2.2

/-- Every renumbered sum id lies in `[k, k + f.treeSize)`. -/
theorem touchedIds_mem_bounds {k : ℕ} {f : Formula} {i : ℕ}
    (hi : i ∈ touchedIds k f) : k ≤ i ∧ i < k + f.treeSize := by
  induction f generalizing k with
  | leaf cs => simp [touchedIds, renumber, sumIds] at hi
  | prod u v hu hv =>
    simp only [touchedIds, renumber, sumIds, List.mem_append] at hi
    rcases hi with hi | hi
    · obtain ⟨h1, h2⟩ := hu hi
      simp only [treeSize]
      omega
    · obtain ⟨h1, h2⟩ := hv hi
      simp only [treeSize] at *
      omega
  | sum id b u v hu hv =>
    simp only [touchedIds, renumber, sumIds, List.mem_cons, List.mem_append] at hi
    rcases hi with rfl | hi | hi
    · simp only [treeSize]
      omega
    · obtain ⟨h1, h2⟩ := hu hi
      simp only [treeSize]
      omega
    · obtain ⟨h1, h2⟩ := hv hi
      simp only [treeSize] at *
      omega

/-- Touched (renumbered) sum ids are pairwise distinct. -/
theorem touchedIds_nodup (k : ℕ) (f : Formula) : (touchedIds k f).Nodup := by
  induction f generalizing k with
  | leaf cs => simp [touchedIds, renumber, sumIds]
  | prod u v hu hv =>
    have hdisj : List.Disjoint (touchedIds k u) (touchedIds (k + u.treeSize) v) := by
      intro i hi1 hi2
      have h1 := touchedIds_mem_bounds hi1
      have h2 := touchedIds_mem_bounds hi2
      omega
    simp only [touchedIds, renumber, sumIds]
    rw [List.nodup_append]
    exact ⟨hu k, hv _, fun a ha b hb hab => hdisj ha (hab ▸ hb)⟩
  | sum id b u v hu hv =>
    have hdisj : List.Disjoint (touchedIds (k + 1) u)
        (touchedIds (k + 1 + u.treeSize) v) := by
      intro i hi1 hi2
      have h1 := touchedIds_mem_bounds hi1
      have h2 := touchedIds_mem_bounds hi2
      omega
    have hnot : k ∉ touchedIds (k + 1) u ++ touchedIds (k + 1 + u.treeSize) v := by
      intro hmem
      rw [List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · have := (touchedIds_mem_bounds hmem).1; omega
      · have := (touchedIds_mem_bounds hmem).1; omega
    simp only [touchedIds, renumber, sumIds]
    rw [List.nodup_cons]
    refine ⟨hnot, ?_⟩
    rw [List.nodup_append]
    exact ⟨hu _, hv _, fun a ha b hb hab => hdisj ha (hab ▸ hb)⟩

/-- A clock token in a decorated clause either uses the decorating node's id,
or is already a clock token of the underlying clause. -/
theorem tokId_mem_decorate {id b : ℕ} {right : Bool} {y : Clause} {t : Tok} {i : ℕ}
    (ht : t ∈ (decorate id b right y).ops) (h : tokId t = some i) :
    i = id ∨ t ∈ y.ops := by
  by_cases hr : right
  · simp [hr, decorate] at ht
    rcases ht with rfl | rfl | rfl | ht
    · left; simp [tokId] at h; exact h.symm ▸ rfl
    · left; simp [tokId] at h; exact h.symm ▸ rfl
    · left; simp [tokId] at h; exact h.symm ▸ rfl
    · right; exact ht
  · simp [hr, decorate] at ht
    rcases ht with rfl | rfl | ht
    · left; simp [tokId] at h; exact h.symm ▸ rfl
    · left; simp [tokId] at h; exact h.symm ▸ rfl
    · right; exact ht

/-- Padding clauses contain only a coefficient token, hence no clock token. -/
theorem tokId_pad {n b q : ℕ} {y : Clause} (hy : y ∈ pad n b q) {t : Tok} {i : ℕ}
    (ht : t ∈ y.ops) (h : tokId t = some i) : False := by
  unfold pad at hy
  by_cases hq : q = 0 ∧ n < b
  · simp [hq] at hy
    obtain rfl := hy
    simp at ht
    obtain rfl := ht
    simp [tokId] at h
  · simp [hq] at hy

/-- Every clock token in any clause of `f` uses a sum-node id of `f`. -/
theorem clockId_mem_clauses {f : Formula} {q : ℕ} {x : Clause}
    (hx : x ∈ f.clauses q) {t : Tok} {i : ℕ}
    (ht : t ∈ x.ops) (h : tokId t = some i) : i ∈ f.sumIds := by
  induction f generalizing q x with
  | leaf cs =>
    simp only [clauses, List.mem_map, List.mem_filter] at hx
    obtain ⟨c, -, rfl⟩ := hx
    simp at ht
    obtain rfl := ht
    simp [tokId] at h
  | prod u v hu hv =>
    simp only [clauses, List.mem_append, List.mem_map] at hx
    simp only [sumIds, List.mem_append]
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact Or.inl (hu hx ht)
    · exact Or.inr (hv hy ht)
  | sum id b u v hu hv =>
    simp only [clauses, List.mem_append, List.mem_map] at hx
    simp only [sumIds, List.mem_cons, List.mem_append]
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · rcases tokId_mem_decorate ht h with rfl | ht'
      · exact Or.inl rfl
      · right
        left
        rcases hy with hy | hy
        · exact hu hy ht'
        · exact absurd (tokId_pad hy ht' h) (by simp)
    · rcases tokId_mem_decorate ht h with rfl | ht'
      · exact Or.inl rfl
      · right
        right
        rcases hy with hy | hy
        · exact hv hy ht'
        · exact absurd (tokId_pad hy ht' h) (by simp)

/-- Every clock token in any path of `f` uses a sum-node id of `f`. -/
theorem clockId_mem_paths_sumIds {f : Formula} {s q : ℕ} {p : List Tok}
    (hp : p ∈ f.paths s q) {t : Tok} {i : ℕ}
    (ht : t ∈ p) (h : tokId t = some i) : i ∈ f.sumIds := by
  unfold paths at hp
  simp only [List.mem_map, List.mem_filter] at hp
  obtain ⟨x, ⟨hx, -⟩, rfl⟩ := hp
  exact clockId_mem_clauses hx ht h

/-- Main layout statement for the renumbered formula: every clock token in
every path uses a touched id, those ids are pairwise distinct, and each lies
in `[k, k + f.treeSize)`. -/
theorem renumber_paths_clockId {k : ℕ} {f : Formula} {s q : ℕ} {p : List Tok}
    (hp : p ∈ (renumber k f).paths s q) {t : Tok} {i : ℕ}
    (ht : t ∈ p) (h : tokId t = some i) :
    i ∈ touchedIds k f ∧ k ≤ i ∧ i < k + f.treeSize ∧ (touchedIds k f).Nodup := by
  have hmem : i ∈ touchedIds k f := clockId_mem_paths_sumIds hp ht h
  obtain ⟨hlo, hhi⟩ := touchedIds_mem_bounds hmem
  exact ⟨hmem, hlo, hhi, touchedIds_nodup k f⟩

#print axioms treeSize_renumber
#print axioms grade_renumber
#print axioms stageLen_renumber
#print axioms valid_renumber
#print axioms touchedIds_nodup
#print axioms touchedIds_mem_bounds
#print axioms clockId_mem_clauses
#print axioms renumber_paths_clockId

end Formula
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

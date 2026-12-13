/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePencilTree

namespace AdaptiveTape.NativePairLoop.Path

namespace Formula

/-- A token list ends with exactly one coefficient token, for query `q`,
and every earlier token is not a coefficient token at all. -/
def CoeffLast (q : ℕ) (ops : List Tok) : Prop :=
  ∃ pref, ∃ c : ℤ, ops = pref ++ [Tok.coeff q c] ∧
    ∀ t ∈ pref, ∀ a b, t ≠ Tok.coeff a b

theorem not_coeff_append_left {q : ℕ} {pre ops : List Tok}
    (hpre : ∀ t ∈ pre, ∀ a b, t ≠ Tok.coeff a b) (h : CoeffLast q ops) :
    CoeffLast q (pre ++ ops) := by
  obtain ⟨pref, c, rfl, hnc⟩ := h
  refine ⟨pre ++ pref, c, by rw [List.append_assoc], ?_⟩
  intro t ht
  rw [List.mem_append] at ht
  rcases ht with ht | ht
  · exact hpre t ht
  · exact hnc t ht

theorem treeSize_pos (f : Formula) : 0 < f.treeSize := by
  induction f with
  | leaf cs => simp [treeSize]
  | prod u v hu hv => simp [treeSize]
  | sum id b u v hu hv => simp [treeSize]

theorem decorate_pre_not_coeff (id b : ℕ) (right : Bool) (y : Clause) :
    ∀ t ∈ [Tok.clockTest id right y.lo y.hi] ++
        (if right then [Tok.phase id] else []) ++ [Tok.advance id right],
      ∀ a b', t ≠ Tok.coeff a b' := by
  intro t ht a b' hEq
  rw [hEq] at ht
  by_cases hr : right <;> simp [hr] at ht

theorem decorate_coeffLast {q : ℕ} (id b : ℕ) (right : Bool) (y : Clause)
    (h : CoeffLast q y.ops) :
    CoeffLast q (decorate id b right y).ops := by
  have hpre := decorate_pre_not_coeff id b right y
  have heq : (decorate id b right y).ops =
      ([Tok.clockTest id right y.lo y.hi] ++
        (if right then [Tok.phase id] else []) ++
        [Tok.advance id right]) ++ y.ops := by
    simp [decorate, List.append_assoc]
  rw [heq]
  exact not_coeff_append_left hpre h

theorem decorate_length_le (id b : ℕ) (right : Bool) (y : Clause) :
    (decorate id b right y).ops.length ≤ y.ops.length + 3 := by
  by_cases hr : right <;> simp [decorate, hr]

theorem pad_coeffLast_length {n b q : ℕ} {y : Clause} (hy : y ∈ pad n b q) :
    CoeffLast q y.ops ∧ y.ops.length ≤ 1 := by
  unfold pad at hy
  by_cases h : q = 0 ∧ n < b
  · simp [h] at hy
    obtain rfl := hy
    obtain rfl := h.1
    exact ⟨⟨[], 1, rfl, by simp⟩, by simp⟩
  · simp [h] at hy

/-- Every generated clause (before stage filtering) ends in a unique
coefficient for the requested query, and its token list is short. -/
theorem clauses_coeffLast_length (f : Formula) (q : ℕ) (x : Clause)
    (hx : x ∈ f.clauses q) :
    CoeffLast q x.ops ∧ x.ops.length ≤ 3 * f.treeSize := by
  induction f generalizing q x with
  | leaf cs =>
    simp only [clauses, List.mem_map, List.mem_filter] at hx
    obtain ⟨c, ⟨-, hc⟩, rfl⟩ := hx
    have hcq : c.1 = q := of_decide_eq_true hc
    constructor
    · refine ⟨[], c.2, ?_, by simp⟩
      simp [hcq]
    · simp only [treeSize, List.length_singleton]; omega
  | prod u v hu hv =>
    simp only [clauses, List.mem_append, List.mem_map] at hx
    rcases hx with hx | hx
    · obtain ⟨hgood, hlen⟩ := hu q x hx
      refine ⟨hgood, ?_⟩
      have : 0 < v.treeSize := treeSize_pos v
      simp only [treeSize]; omega
    · obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨hgood, hlen⟩ := hv q y hy
      refine ⟨hgood, ?_⟩
      have h1 : 0 < u.treeSize := treeSize_pos u
      have h2 : (Clause.offset u.stageLen y).ops.length = y.ops.length := rfl
      rw [h2]
      simp only [treeSize]; omega
  | sum id b u v hu hv =>
    simp only [clauses, List.mem_append, List.mem_map] at hx
    have hpu : 0 < u.treeSize := treeSize_pos u
    have hpv : 0 < v.treeSize := treeSize_pos v
    rcases hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := hx
      have hygood : CoeffLast q y.ops := by
        rcases hy with hy | hy
        · exact (hu q y hy).1
        · exact (pad_coeffLast_length hy).1
      have hylen : y.ops.length ≤ 3 * u.treeSize := by
        rcases hy with hy | hy
        · exact (hu q y hy).2
        · have := (pad_coeffLast_length hy).2; omega
      refine ⟨decorate_coeffLast id b false y hygood, ?_⟩
      have hlen := decorate_length_le id b false y
      simp only [treeSize]; omega
    · obtain ⟨y, hy, rfl⟩ := hx
      have hygood : CoeffLast q y.ops := by
        rcases hy with hy | hy
        · exact (hv q y hy).1
        · exact (pad_coeffLast_length hy).1
      have hylen : y.ops.length ≤ 3 * v.treeSize := by
        rcases hy with hy | hy
        · exact (hv q y hy).2
        · have := (pad_coeffLast_length hy).2; omega
      refine ⟨decorate_coeffLast id b true y hygood, ?_⟩
      have hlen := decorate_length_le id b true y
      simp only [treeSize]; omega

/-- Main path bound together with the unique terminal coefficient. -/
theorem path_length_le_coeffLast (f : Formula) (s q : ℕ) (path : List Tok)
    (hpath : path ∈ f.paths s q) :
    CoeffLast q path ∧ path.length ≤ 3 * f.treeSize := by
  simp only [paths, List.mem_map, List.mem_filter] at hpath
  obtain ⟨x, ⟨hx, -⟩, rfl⟩ := hpath
  exact clauses_coeffLast_length f q x hx

theorem path_length_le (f : Formula) (s q : ℕ) (path : List Tok)
    (hpath : path ∈ f.paths s q) :
    path.length ≤ 3 * f.treeSize :=
  (path_length_le_coeffLast f s q path hpath).2

theorem path_coeffLast (f : Formula) (s q : ℕ) (path : List Tok)
    (hpath : path ∈ f.paths s q) : CoeffLast q path :=
  (path_length_le_coeffLast f s q path hpath).1

/-- Expanded form: the last token is `Tok.coeff q c`, all preceding tokens
are non-coefficient tokens. -/
theorem path_last_coeff (f : Formula) (s q : ℕ) (path : List Tok)
    (hpath : path ∈ f.paths s q) :
    ∃ pref, ∃ c : ℤ, path = pref ++ [Tok.coeff q c] ∧
      ∀ t ∈ pref, ∀ a b, t ≠ Tok.coeff a b := by
  obtain ⟨pref, c, h1, h2⟩ := path_coeffLast f s q path hpath
  exact ⟨pref, c, h1, h2⟩

/-- The identity query `A₀`, i.e. `q = 0`: every such path still ends with
a unique `Tok.coeff 0 c`, with no other coefficient token. -/
theorem A0_path_coeffLast (f : Formula) (s : ℕ) (path : List Tok)
    (hpath : path ∈ f.paths s 0) : CoeffLast 0 path :=
  path_coeffLast f s 0 path hpath

theorem pad_A0_mem {n b : ℕ} (h : n < b) :
    (⟨n, b, [Tok.coeff 0 1]⟩ : Clause) ∈ pad n b 0 := by
  simp [pad, h]

/-- A padded identity (`A₀`) path really occurs at a sum node: for stages
in `[u.stageLen, b)` at query `0`, the decorated pad clause is a path. -/
theorem A0_sum_pad_path {id b s : ℕ} {u v : Formula}
    (hstage : u.stageLen ≤ s) (hs : s < b) :
    (decorate id b false ⟨u.stageLen, b, [Tok.coeff 0 1]⟩).ops ∈
      (Formula.sum id b u v).paths s 0 ∧
    CoeffLast 0 (decorate id b false ⟨u.stageLen, b, [Tok.coeff 0 1]⟩).ops := by
  have hb : u.stageLen < b := lt_of_le_of_lt hstage hs
  constructor
  · simp only [paths, List.mem_map, List.mem_filter]
    refine ⟨decorate id b false ⟨u.stageLen, b, [Tok.coeff 0 1]⟩, ⟨?_, ?_⟩, rfl⟩
    · simp only [clauses, List.mem_append, List.mem_map]
      left
      exact ⟨⟨u.stageLen, b, [Tok.coeff 0 1]⟩, by
        simp [pad, hb], rfl⟩
    · simp [Clause.active, decorate, hs]
  · exact decorate_coeffLast id b false _ ⟨[], 1, rfl, by simp⟩

theorem stageLen_eq_grade_of_valid (f : Formula) (h : f.valid) :
    f.stageLen = f.grade := by
  induction f with
  | leaf cs => rfl
  | prod u v ihu ihv =>
    obtain ⟨hu, hv⟩ := h
    simp [stageLen, grade, ihu hu, ihv hv]
  | sum id b u v ihu ihv =>
    obtain ⟨hu, hv, hb⟩ := h
    simp only [stageLen, grade]
    rw [hb, ihu hu, ihv hv]

#print axioms path_length_le_coeffLast
#print axioms path_length_le
#print axioms path_coeffLast
#print axioms A0_path_coeffLast
#print axioms A0_sum_pad_path
#print axioms stageLen_eq_grade_of_valid

end Formula
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeElementary

namespace AdaptiveTape.NativePairLoop.Path.Formula.Final
open OAI.LinearAlgebra.FiniteFourier

theorem join_valid {u v : Formula} (hu : u.valid) (hv : v.valid) :
    (join u v).valid := by
  simp [join, valid, hu, hv]

theorem join_grade (u v : Formula) :
    (join u v).grade = max u.grade v.grade := by
  simp [join, grade]

theorem join_treeSize (u v : Formula) :
    (join u v).treeSize = 1 + u.treeSize + v.treeSize := by
  simp [join, treeSize]

theorem collect_valid {l : List Formula} (h : ∀ f ∈ l, f.valid) :
    (collect l).valid := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    have hx : x.valid := h x (by simp)
    have ih' : (collect xs).valid :=
      ih (fun f hf => h f (by simp [hf]))
    have : collect (x :: xs) = join x (collect xs) := rfl
    rw [this]
    exact join_valid hx ih'

theorem collect_grade_le {G : ℕ} {l : List Formula}
    (h : ∀ f ∈ l, f.grade ≤ G) :
    (collect l).grade ≤ max 1 G := by
  induction l with
  | nil =>
    show (Formula.leaf ([] : List (ℕ × ℤ))).grade ≤ max 1 G
    simp [grade]
  | cons x xs ih =>
    have hx : x.grade ≤ G := h x (by simp)
    have ih' : (collect xs).grade ≤ max 1 G :=
      ih (fun f hf => h f (by simp [hf]))
    have hcc : collect (x :: xs) = join x (collect xs) := rfl
    rw [hcc, join_grade]
    exact max_le (le_trans hx (le_max_right 1 G)) ih'

theorem collect_treeSize_le {L : ℕ} {l : List Formula}
    (h : ∀ f ∈ l, f.treeSize ≤ L) :
    (collect l).treeSize ≤ (l.length + 1) * (L + 1) := by
  induction l with
  | nil =>
    show (Formula.leaf ([] : List (ℕ × ℤ))).treeSize ≤ _
    simp [treeSize]
  | cons x xs ih =>
    have hx : x.treeSize ≤ L := h x (by simp)
    have ih' : (collect xs).treeSize ≤ (xs.length + 1) * (L + 1) :=
      ih (fun f hf => h f (by simp [hf]))
    have hcc : collect (x :: xs) = join x (collect xs) := rfl
    rw [hcc, join_treeSize]
    simp only [List.length_cons]
    have key : 1 + x.treeSize + (collect xs).treeSize
        ≤ 1 + L + (xs.length + 1) * (L + 1) := by omega
    refine key.trans ?_
    ring_nf
    omega

theorem window_valid_grade {a : List Formula} {n : ℕ} {phase : ZMod 2}
    {start : ℤ} {g : ℕ}
    (h : ∀ j ≤ g, (elem n a j).valid ∧ (elem n a j).grade ≤ max 1 j) :
    (window a n phase start g).valid ∧
      (window a n phase start g).grade ≤ max 1 g := by
  have hvalid_inner : ∀ i ≤ g,
      (collect ((List.range (i + 1)).map fun j =>
        scale (signedBinomial (-start) (i - j)) (elem n a j))).valid := by
    intro i hi
    apply collect_valid
    intro f hf
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
    have hjg : j ≤ g := by have hjm := List.mem_range.mp hj; omega
    exact valid_scale _ _ (h j hjg).1
  have hgrade_inner : ∀ i ≤ g,
      (collect ((List.range (i + 1)).map fun j =>
        scale (signedBinomial (-start) (i - j)) (elem n a j))).grade
        ≤ max 1 g := by
    intro i hi
    have hle : (collect ((List.range (i + 1)).map fun j =>
        scale (signedBinomial (-start) (i - j)) (elem n a j))).grade
        ≤ max 1 (max 1 g) := by
      apply collect_grade_le
      intro f hf
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
      have hjg : j ≤ g := by have hjm := List.mem_range.mp hj; omega
      rw [grade_scale]
      exact le_trans (h j hjg).2 (max_le_max_left 1 hjg)
    exact le_trans hle (by simp)
  unfold window
  constructor
  · apply valid_scale
    apply collect_valid
    intro f hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    have hig : i ≤ g := by have him := List.mem_range.mp hi; omega
    exact valid_scale _ _ (hvalid_inner i hig)
  · rw [grade_scale]
    have hle : (collect ((List.range (g + 1)).map fun i =>
        scale ((-2 : ℤ) ^ i) (collect ((List.range (i + 1)).map fun j =>
          scale (signedBinomial (-start) (i - j)) (elem n a j))))).grade
        ≤ max 1 (max 1 g) := by
      apply collect_grade_le
      intro f hf
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
      have hig : i ≤ g := by have him := List.mem_range.mp hi; omega
      rw [grade_scale]
      exact hgrade_inner i hig
    exact le_trans hle (by simp)

theorem window_treeSize_le {a : List Formula} {n : ℕ} {phase : ZMod 2}
    {start : ℤ} {g L : ℕ}
    (h : ∀ j ≤ g, (elem n a j).treeSize ≤ L) :
    (window a n phase start g).treeSize ≤ 10 * (g + 1) ^ 2 * (L + 1) := by
  have hinner : ∀ i ≤ g,
      (collect ((List.range (i + 1)).map fun j =>
        scale (signedBinomial (-start) (i - j)) (elem n a j))).treeSize
        ≤ (i + 2) * (L + 1) := by
    intro i hi
    have hle := collect_treeSize_le (L := L)
      (l := (List.range (i + 1)).map fun j =>
        scale (signedBinomial (-start) (i - j)) (elem n a j)) (by
        intro f hf
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
        have hjg : j ≤ g := by have hjm := List.mem_range.mp hj; omega
        rw [treeSize_scale]
        exact h j hjg)
    simp only [List.length_map, List.length_range] at hle
    have : i + 1 + 1 = i + 2 := by omega
    rw [this] at hle
    exact hle
  unfold window
  rw [treeSize_scale]
  have houter := collect_treeSize_le (L := (g + 2) * (L + 1))
    (l := (List.range (g + 1)).map fun i =>
      scale ((-2 : ℤ) ^ i) (collect ((List.range (i + 1)).map fun j =>
        scale (signedBinomial (-start) (i - j)) (elem n a j)))) (by
      intro f hf
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
      have hig : i ≤ g := by have him := List.mem_range.mp hi; omega
      rw [treeSize_scale]
      refine le_trans (hinner i hig) ?_
      exact Nat.mul_le_mul_right _ (by omega))
  simp only [List.length_map, List.length_range] at houter
  refine le_trans houter ?_
  have h1 : (1 : ℕ) ≤ (g + 2) * (L + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : (g + 2) * (L + 1) + 1 ≤ 2 * ((g + 2) * (L + 1)) := by omega
  have h3 : g + 2 ≤ 2 * (g + 1) := by omega
  calc (g + 1 + 1) * ((g + 2) * (L + 1) + 1)
      = (g + 2) * ((g + 2) * (L + 1) + 1) := by ring
    _ ≤ (g + 2) * (2 * ((g + 2) * (L + 1))) :=
        Nat.mul_le_mul_left _ h2
    _ = 2 * (g + 2) ^ 2 * (L + 1) := by ring
    _ ≤ 2 * (2 * (g + 1)) ^ 2 * (L + 1) := by gcongr
    _ = 8 * (g + 1) ^ 2 * (L + 1) := by ring
    _ ≤ 10 * (g + 1) ^ 2 * (L + 1) := by
        exact Nat.mul_le_mul_right _ (by norm_num)

#print axioms window_valid_grade
#print axioms window_treeSize_le

end AdaptiveTape.NativePairLoop.Path.Formula.Final
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeElementary

namespace AdaptiveTape.NativePairLoop.Path.Formula
open OAI.LinearAlgebra.FiniteFourier

/-- `collect` is a right fold of `join`s over a leaf base, so its size is the
base leaf, one sum-node per list element, and the sum of the element sizes. -/
theorem collect_treeSize (L : List Formula) :
    (collect L).treeSize = 1 + L.length + (L.map treeSize).sum := by
  induction L with
  | nil => simp [collect, treeSize]
  | cons x xs ih =>
    have hcons : collect (x :: xs) = join x (collect xs) := rfl
    rw [hcons, join]
    simp only [treeSize, List.map_cons, List.sum_cons, List.length_cons]
    rw [ih]
    omega

theorem collect_treeSize_le (L : List Formula) {B : ℕ}
    (h : ∀ f ∈ L, f.treeSize ≤ B) :
    (collect L).treeSize ≤ 1 + L.length + L.length * B := by
  rw [collect_treeSize]
  have hsum : (L.map treeSize).sum ≤ L.length * B := by
    have := List.sum_le_card_nsmul (L.map treeSize) B (by
      intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨f, hf, rfl⟩ := hy
      exact h f hf)
    simpa using this
  omega

theorem elem_treeSize_le {g n i : ℕ} {a : List Formula}
    (hi : i ≤ g) (ha : ∀ f ∈ a, f.treeSize ≤ 3) :
    (elem n a i).treeSize ≤ 4 * (8 * (g + 1)) ^ n := by
  induction n generalizing i a with
  | zero =>
    have hP : (1 : ℕ) ≤ (8 * (g + 1)) ^ 0 := by simp
    by_cases h0 : i = 0
    · simp [elem, h0, treeSize]
    · by_cases h1 : i = 1
      · have hhead : (a.headD (.leaf [])).treeSize ≤ 3 := by
          cases a with
          | nil => simp [treeSize]
          | cons x xs =>
            simp only [List.headD_cons]
            exact ha x (by simp)
        have heq : elem 0 a i = a.headD (.leaf []) := by
          subst h1
          simp [elem, h0]
        rw [heq]
        omega
      · simp [elem, h0, h1, treeSize]
  | succ n ih =>
    by_cases h0 : i = 0
    · subst h0
      have hP : (1 : ℕ) ≤ (8 * (g + 1)) ^ (n + 1) :=
        Nat.one_le_pow _ _ (by omega)
      simp [elem, treeSize]
      nlinarith [hP]
    · -- Bound every piece in the collected list.
      have hpiece : ∀ f ∈ (List.range (i + 1)).map (fun j =>
            piece j (i - j) (elem n (a.take (a.length / 2)) j)
              (elem n (a.drop (a.length / 2)) (i - j))),
          f.treeSize ≤ 2 * (4 * (8 * (g + 1)) ^ n) + 1 := by
        intro f hf
        simp only [List.mem_map, List.mem_range] at hf
        obtain ⟨j, hj, rfl⟩ := hf
        have hjg : j ≤ g := le_trans (Nat.le_of_lt_succ hj) hi
        have hijg : i - j ≤ g := le_trans (Nat.sub_le i j) hi
        have h1 := ih (a := a.take (a.length / 2)) (i := j) hjg (fun f hf =>
          ha f (List.mem_of_mem_take hf))
        have h2 := ih (a := a.drop (a.length / 2)) (i := i - j) hijg (fun f hf =>
          ha f (List.mem_of_mem_drop hf))
        by_cases hj0 : j = 0
        · have hpe : piece j (i - j) (elem n (a.take (a.length / 2)) j)
              (elem n (a.drop (a.length / 2)) (i - j))
              = elem n (a.drop (a.length / 2)) (i - j) := by simp [piece, hj0]
          rw [hpe]; omega
        · by_cases hij0 : i - j = 0
          · have hpe : piece j (i - j) (elem n (a.take (a.length / 2)) j)
                (elem n (a.drop (a.length / 2)) (i - j))
                = elem n (a.take (a.length / 2)) j := by simp [piece, hj0, hij0]
            rw [hpe]; omega
          · have hpe : piece j (i - j) (elem n (a.take (a.length / 2)) j)
                (elem n (a.drop (a.length / 2)) (i - j))
                = Formula.prod (elem n (a.take (a.length / 2)) j)
                    (elem n (a.drop (a.length / 2)) (i - j)) := by
              simp [piece, hj0, hij0]
            rw [hpe]
            simp only [treeSize]
            omega
      have helem : elem (n + 1) a i =
          collect ((List.range (i + 1)).map (fun j =>
            piece j (i - j) (elem n (a.take (a.length / 2)) j)
              (elem n (a.drop (a.length / 2)) (i - j)))) := by
        simp [elem, h0]
      rw [helem]
      have hcoll := collect_treeSize_le _ hpiece
      simp only [List.length_map, List.length_range] at hcoll
      -- Final exponential step: length ≤ g+1 and B = 4*(8*(g+1))^n.
      have hP : (1 : ℕ) ≤ (8 * (g + 1)) ^ n :=
        Nat.one_le_pow _ _ (by omega)
      have hmono : 1 + (i + 1) + (i + 1) * (2 * (4 * (8 * (g + 1)) ^ n) + 1)
          ≤ 1 + (g + 1) + (g + 1) * (2 * (4 * (8 * (g + 1)) ^ n) + 1) := by
        gcongr
      refine le_trans hcoll (le_trans hmono ?_)
      have hsucc : 4 * (8 * (g + 1)) ^ (n + 1)
          = 32 * (g + 1) * (8 * (g + 1)) ^ n := by
        rw [pow_succ]; ring
      rw [hsucc]
      have htP1 : (1 : ℕ) ≤ (g + 1) * (8 * (g + 1)) ^ n :=
        Nat.mul_pos (by omega) (by omega)
      have htP2 : (g + 1) ≤ (g + 1) * (8 * (g + 1)) ^ n :=
        Nat.le_mul_of_pos_right _ (by omega)
      nlinarith [htP1, htP2]

#print axioms elem_treeSize_le
end AdaptiveTape.NativePairLoop.Path.Formula
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

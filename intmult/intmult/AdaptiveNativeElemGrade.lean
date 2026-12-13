/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeElementary

namespace AdaptiveTape.NativePairLoop.Path.Formula
open OAI.LinearAlgebra.FiniteFourier

/-- Monotonicity of `AllGradesLe` in the bound. -/
theorem allGradesLe_mono {G H : ℕ} (hGH : G ≤ H) :
    ∀ f : Formula, f.AllGradesLe G → f.AllGradesLe H := by
  intro f
  induction f with
  | leaf _ =>
      intro hh
      simp only [AllGradesLe] at hh ⊢
      omega
  | prod u v hu hv =>
      intro hh
      simp only [AllGradesLe] at hh ⊢
      exact ⟨hh.1.trans hGH, hu hh.2.1, hv hh.2.2⟩
  | sum _ _ u v hu hv =>
      intro hh
      simp only [AllGradesLe] at hh ⊢
      exact ⟨hh.1.trans hGH, hu hh.2.1, hv hh.2.2⟩

/-- A bound on every node grade bounds the root grade. -/
theorem grade_le_of_allGradesLe {G : ℕ} :
    ∀ f : Formula, f.AllGradesLe G → f.grade ≤ G := by
  intro f
  induction f with
  | leaf _ =>
      intro hh
      simp only [AllGradesLe, grade] at hh ⊢
      exact hh
  | prod u v _ _ =>
      intro hh
      simp only [AllGradesLe, grade] at hh ⊢
      exact hh.1
  | sum _ _ u v _ _ =>
      intro hh
      simp only [AllGradesLe, grade] at hh ⊢
      exact hh.1

theorem join_valid {u v : Formula} (hu : u.valid) (hv : v.valid) :
    (join u v).valid := by
  exact ⟨hu, hv, rfl⟩

theorem join_allGradesLe {G : ℕ} {u v : Formula}
    (hu : u.AllGradesLe G) (hv : v.AllGradesLe G) :
    (join u v).AllGradesLe G := by
  have hgu := grade_le_of_allGradesLe u hu
  have hgv := grade_le_of_allGradesLe v hv
  simp only [join, AllGradesLe]
  exact ⟨by omega, hu, hv⟩

theorem collect_valid : ∀ (l : List Formula),
    (∀ f ∈ l, f.valid) → (collect l).valid := by
  intro l
  induction l with
  | nil =>
      intro _
      show (Formula.leaf []).valid
      trivial
  | cons x xs ih =>
      intro hl
      have hx : x.valid := hl x (by simp)
      have hxs : (collect xs).valid :=
        ih (fun f hf => hl f (List.mem_cons_of_mem x hf))
      simp only [collect, List.foldr_cons]
      exact join_valid hx hxs

theorem collect_allGradesLe {G : ℕ} (hG : 1 ≤ G) :
    ∀ (l : List Formula), (∀ f ∈ l, f.AllGradesLe G) →
      (collect l).AllGradesLe G := by
  intro l
  induction l with
  | nil =>
      intro _
      simp only [collect, List.foldr_nil, AllGradesLe]
      exact hG
  | cons x xs ih =>
      intro hl
      have hx : x.AllGradesLe G := hl x (by simp)
      have hxs : (collect xs).AllGradesLe G :=
        ih (fun f hf => hl f (List.mem_cons_of_mem x hf))
      simp only [collect, List.foldr_cons]
      exact join_allGradesLe hx hxs

theorem piece_properties {i j : ℕ} (hji : j ≤ i) {u v : Formula}
    (hu : u.valid) (hgu : u.grade ≤ max 1 j) (hau : u.AllGradesLe (max 1 j))
    (hv : v.valid) (hgv : v.grade ≤ max 1 (i - j))
    (hav : v.AllGradesLe (max 1 (i - j))) :
    (piece j (i - j) u v).valid ∧
      (piece j (i - j) u v).grade ≤ max 1 i ∧
      (piece j (i - j) u v).AllGradesLe (max 1 i) := by
  have h1j : max 1 j ≤ max 1 i := by omega
  have h1k : max 1 (i - j) ≤ max 1 i := by omega
  have hau' := allGradesLe_mono h1j u hau
  have hav' := allGradesLe_mono h1k v hav
  unfold piece
  by_cases hj : j = 0
  · simp only [hj, ite_true]
    exact ⟨hv, hgv.trans h1k, hav'⟩
  · by_cases hk : i - j = 0
    · simp only [hj, hk, ite_false, ite_true]
      exact ⟨hu, hgu.trans h1j, hau'⟩
    · simp only [hj, hk, ite_false]
      have hsum : u.grade + v.grade ≤ max 1 i := by omega
      refine ⟨⟨hu, hv⟩, ?_, ?_⟩
      · simp only [grade]
        exact hsum
      · simp only [AllGradesLe]
        exact ⟨hsum, hau', hav'⟩

/-- Combined grade package for `elem`, by induction on the recursion depth.
Sub-lists obtained by `take`/`drop` inherit the hypothesis on `a`. -/
theorem elem_properties : ∀ (n : ℕ) (a : List Formula),
    (∀ f ∈ a, f.valid ∧ f.grade = 1 ∧ f.AllGradesLe 1) →
    ∀ i : ℕ, (elem n a i).valid ∧ (elem n a i).grade ≤ max 1 i ∧
      (elem n a i).AllGradesLe (max 1 i) := by
  intro n
  induction n with
  | zero =>
      intro a ha i
      by_cases hi0 : i = 0
      · subst hi0
        simp only [elem, ite_true]
        refine ⟨trivial, by simp [grade], ?_⟩
        simp only [AllGradesLe]
        omega
      · by_cases hi1 : i = 1
        · subst hi1
          simp only [elem, hi0, ite_true, ite_false]
          cases a with
          | nil =>
              simp only [List.headD_nil]
              refine ⟨trivial, by simp [grade], ?_⟩
              simp only [AllGradesLe]
              omega
          | cons x xs =>
              simp only [List.headD_cons]
              have hx := ha x (by simp)
              refine ⟨hx.1, by omega, ?_⟩
              exact allGradesLe_mono (by omega) x hx.2.2
        · simp only [elem, hi0, hi1, ite_false]
          refine ⟨trivial, by simp [grade], ?_⟩
          simp only [AllGradesLe]
          omega
  | succ n ih =>
      intro a ha i
      by_cases hi0 : i = 0
      · subst hi0
        simp only [elem, ite_true]
        refine ⟨trivial, by simp [grade], ?_⟩
        simp only [AllGradesLe]
        omega
      · have hG : 1 ≤ max 1 i := by omega
        have hstep : elem (n + 1) a i =
            collect ((List.range (i + 1)).map fun j =>
              piece j (i - j) (elem n (a.take (a.length / 2)) j)
                (elem n (a.drop (a.length / 2)) (i - j))) := by
          simp only [elem, hi0, ite_false]
        rw [hstep]
        have hmem : ∀ f ∈ (List.range (i + 1)).map (fun j =>
              piece j (i - j) (elem n (a.take (a.length / 2)) j)
                (elem n (a.drop (a.length / 2)) (i - j))),
            f.valid ∧ f.AllGradesLe (max 1 i) := by
          intro f hf
          obtain ⟨j, hj, hfj⟩ := List.mem_map.mp hf
          have hji : j ≤ i := Nat.le_of_lt_succ (List.mem_range.mp hj)
          have htake : ∀ g ∈ a.take (a.length / 2),
              g.valid ∧ g.grade = 1 ∧ g.AllGradesLe 1 :=
            fun g hg => ha g (List.mem_of_mem_take hg)
          have hdrop : ∀ g ∈ a.drop (a.length / 2),
              g.valid ∧ g.grade = 1 ∧ g.AllGradesLe 1 :=
            fun g hg => ha g (List.mem_of_mem_drop hg)
          have hu := ih _ htake j
          have hv := ih _ hdrop (i - j)
          have hp := piece_properties hji hu.1 hu.2.1 hu.2.2 hv.1 hv.2.1 hv.2.2
          subst hfj
          exact ⟨hp.1, hp.2.2⟩
        have hvalid := collect_valid _ (fun f hf => (hmem f hf).1)
        have hall := collect_allGradesLe hG _ (fun f hf => (hmem f hf).2)
        exact ⟨hvalid, grade_le_of_allGradesLe _ hall, hall⟩

theorem elem_valid (n : ℕ) (a : List Formula)
    (ha : ∀ f ∈ a, f.valid ∧ f.grade = 1 ∧ f.AllGradesLe 1) (i : ℕ) :
    (elem n a i).valid :=
  (elem_properties n a ha i).1

theorem elem_grade_le (n : ℕ) (a : List Formula)
    (ha : ∀ f ∈ a, f.valid ∧ f.grade = 1 ∧ f.AllGradesLe 1) (i : ℕ) :
    (elem n a i).grade ≤ max 1 i :=
  (elem_properties n a ha i).2.1

theorem elem_allGradesLe (n : ℕ) (a : List Formula)
    (ha : ∀ f ∈ a, f.valid ∧ f.grade = 1 ∧ f.AllGradesLe 1) (i : ℕ) :
    (elem n a i).AllGradesLe (max 1 i) :=
  (elem_properties n a ha i).2.2

#print axioms elem_valid
#print axioms elem_grade_le
#print axioms elem_allGradesLe
#print axioms allGradesLe_mono

end AdaptiveTape.NativePairLoop.Path.Formula
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

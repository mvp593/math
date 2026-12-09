/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.RevealQuadratic
import Submission.OAI.Probability.MatroidProphet.Reverse.SquareSum

/-! Sharp half-hazard bound from Chen §3. The successor transition is evaluated
with its actual frozen state, but requires only the bits left by the current query. -/

namespace TightCorner

open OAI.MatroidProphet Finset

attribute [local instance] Classical.propDecidable

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem depleted_le_successor (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D : ℕ → Set α) (G : ℕ → Finset α) (n : ℕ)
    (hG : Pairwise (fun i j => Disjoint (G i) (G j))) (q : α → ℝ)
    (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1) (d : α) (h : ℕ) (hh : h ≤ n)
    (k : ℤ) (S : ℕ → Set α) (closed : ReverseClosed M hE κ D k S) (C : Finset α) :
    let tree := reverseStepTree M hE κ k D S G n
    bitsFailure (reverseStayEvent M hE κ D S G k d h) q (univ \ tree.queried C) ∅ ≤
      reverseHazard M hE κ D G q d h (k-1) (tree.run C) := by
  dsimp only
  let tree := reverseStepTree M hE κ k D S G n
  let R := tree.run C
  let V := univ \ tree.queried C
  let next := reverseStepTree M hE κ (k-1) D R G n
  have hf : next.Fresh V := reverseStepTree_fresh M hE κ (k-1) D R G n hG V
    (reverseStepTree_remaining M hE κ k D S G n hG univ
      (fun _ _ => subset_univ _) closed C)
  rw [reverseHazard_eq_step M hE κ D G n hG q d h hh]
  change bitsFailure (reverseStayEvent M hE κ D S G k d h) q V ∅ ≤
    bitsExpectation q univ (fun T => if d ∉ next.run T h then 1 else 0)
  rw [bitsExpectation_restrict q univ V (subset_univ _) _ (by
    intro T T' hagree
    rw [next.run_congr V T T' hf hagree])]
  unfold bitsFailure
  apply bitsExpectation_mono q hq0 hq1
  intro T _
  simp only [empty_union]
  have hsub : next.run T h ⊆
      reverseNominal M hE κ D (fun j => (T : Set α) ∩ (G j : Set α)) S k h := by
    change (reverseStepTree M hE κ (k-1) D R G n).run T h ⊆ _
    rw [reverseStepTree_run_coordinate M hE κ (k-1) D R G n hG T hh]
    exact reverseNominal_mono M hE κ D _ _ R S (by omega)
      (fun _ => Set.Subset.rfl) (reverseStepTree_contracts M hE κ k D S G n closed C) h
  by_cases ha : d ∈ next.run T h
  · have hb : reverseStayEvent M hE κ D S G k d h T := hsub ha
    simp [ha, hb]
  · simp only [ha, not_false_eq_true, ite_true]
    split_ifs <;> norm_num

/-- Expected squared hazard remaining after survival is at least `p(1-p)`. -/
theorem reverse_step_quadratic (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D : ℕ → Set α) (G : ℕ → Finset α) (n : ℕ)
    (hG : Pairwise (fun i j => Disjoint (G i) (G j))) (q : α → ℝ)
    (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1) (d : α) (h : ℕ) (hh : h ≤ n)
    (k : ℤ) (S : ℕ → Set α) (closed : ReverseClosed M hE κ D k S) :
    let p := reverseHazard M hE κ D G q d h k S
    p * (1-p) ≤ bitsExpectation q univ (fun C =>
      squareHazardCost M hE κ D G q d h (k-1) ((reverseStepTree M hE κ k D S G n).run C) S) := by
  let tree := reverseStepTree M hE κ k D S G n
  let cert := reverseStayEvent M hE κ D S G k d h
  have hs (C : Finset α) (_ : C ⊆ univ) : d ∈ tree.run C h ↔ cert C := by
    change d ∈ (reverseStepTree M hE κ k D S G n).run C h ↔ _
    rw [reverseStepTree_run_coordinate M hE κ k D S G n hG C hh] <;> rfl
  apply le_trans (reveal_quadratic cert (reverseStayEvent_mono M hE κ D S G k d h)
    q hq0 hq1 (fun R : ℕ → Set α => d ∈ R h) tree univ
    (reverseStepTree_fresh M hE κ k D S G n hG univ (fun _ _ => subset_univ _)) hs)
  apply bitsExpectation_mono q hq0 hq1
  intro C _
  change (if d ∈ tree.run C h then bitsFailure cert q (univ \ tree.queried C) ∅ ^ 2 else 0) ≤
    squareHazardCost M hE κ D G q d h (k-1) (tree.run C) S
  by_cases ha : d ∈ tree.run C h
  · simp only [squareHazardCost, ha, ite_true]
    exact pow_le_pow_left₀ (bitsFailure_nonneg cert q hq0 hq1 _ _)
      (depleted_le_successor M hE κ D G n hG q hq0 hq1 d h hh k S closed C) 2
  · simp [squareHazardCost, ha]

private theorem reverse_potential_telescope (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D : ℕ → Set α) (G : ℕ → Finset α) (n : ℕ)
    (P : ℤ → (ℕ → Set α) → ℝ) (m : ℕ) (k : ℤ) (S : ℕ → Set α) (C : Finset α) :
    reverseCost M hE κ D G n (fun l R R' => P (l-1) R' - P l R) m k S C =
      P (k-m) (reverseFinal M hE κ D G n m k S C) - P k S := by
  induction m generalizing k S with
  | zero => simp [reverseCost, reverseFinal]
  | succ m ih =>
    rw [reverseCost, reverseFinal, ih]
    have ht : k - 1 - (m : ℤ) = k - ((m+1 : ℕ) : ℤ) := by omega
    rw [ht]
    ring

/-- The sharp bound, with no dyadic-band loss. -/
theorem path_squared_exit_mass_half (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D : ℕ → Set α) (G : ℕ → Finset α)
    (hG : Pairwise (fun i j => Disjoint (G i) (G j))) (q : α → ℝ)
    (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1)
    (d : α) (hd : d ∉ M.closure ∅) (h : ℕ) :
    (1 : ℝ) / 2 ≤ ∑ i ∈ range (pathHorizon h + 1),
      bitsExpectation q univ (pathExitSquare M hE κ D G q d h i) := by
  let H := pathHorizon h + 1
  let initial : ℕ → Set α := fun _ => Set.univ
  let P := fun k S => squareHazardCost M hE κ D G q d h k S S
  let f := fun k S S' => exitHazardCost M hE κ D G q d h k S S' +
    (-2 : ℝ) * squareHazardCost M hE κ D G q d h k S S'
  let g := fun k S S' => P (k-1) S' - P k S
  have hc := reverseClosed_univ M hE κ D (-1)
  have hstep (k : ℤ) (S : ℕ → Set α) (closed : ReverseClosed M hE κ D k S) :
      bitsExpectation q univ (fun C => f k S ((reverseStepTree M hE κ k D S G h).run C)) ≤
      bitsExpectation q univ (fun C => g k S ((reverseStepTree M hE κ k D S G h).run C)) := by
    let tree := reverseStepTree M hE κ k D S G h
    let p := reverseHazard M hE κ D G q d h k S
    change bitsExpectation q univ (fun C => f k S (tree.run C)) ≤
      bitsExpectation q univ (fun C => P (k-1) (tree.run C) - P k S)
    rw [show (fun C => P (k-1) (tree.run C) - P k S) =
      (fun C => P (k-1) (tree.run C) + -(P k S)) by
        funext C; exact sub_eq_add_neg _ _,
      bitsExpectation_add q univ (fun C => P (k-1) (tree.run C)) (fun _ => -(P k S)),
      bitsExpectation_const]
    by_cases ha : d ∈ S h
    · have hl : (fun C => f k S (tree.run C)) = fun _ => p + (-2 : ℝ) * p^2 := by
        funext C
        simp only [f, exitHazardCost, squareHazardCost, ha, ite_true, p]
      rw [hl, bitsExpectation_const]
      have hp : P k S = p^2 := by simp only [P, squareHazardCost, ha, ite_true, p]
      rw [hp]
      have hq := reverse_step_quadratic M hE κ D G h hG q hq0 hq1 d h le_rfl k S closed
      change p * (1-p) ≤ bitsExpectation q univ (fun C => P (k-1) (tree.run C)) at hq
      calc
        p + (-2) * p^2 = p * (1-p) + -(p^2) := by ring
        _ ≤ _ := add_le_add hq le_rfl
    · have hr : (fun C => P (k-1) (tree.run C)) = fun _ => 0 := by
        funext C
        have hb : d ∉ tree.run C h := fun hd' =>
          ha (reverseStepTree_contracts M hE κ k D S G h closed C h hd')
        simp [P, squareHazardCost, hb]
      rw [hr]
      simp [f, P, exitHazardCost, squareHazardCost, ha, bitsExpectation_const]
  have hb : reverseMeanCost M hE κ D G h q f H (-1) initial ≤
      reverseMeanCost M hE κ D G h q g H (-1) initial :=
    reverseMeanCost_le_of_step M hE κ D G h hG q hq0 hq1 _ _ hstep _ _ _ hc
  have hg : reverseMeanCost M hE κ D G h q g H (-1) initial ≤ 0 := by
    unfold reverseMeanCost
    rw [← bitsExpectation_const q univ 0]
    apply bitsExpectation_mono q hq0 hq1
    intro C _
    change reverseCost M hE κ D G h (fun l R R' => P (l-1) R' - P l R) H (-1) initial C ≤ 0
    rw [reverse_potential_telescope]
    have hz : P (-1-H) (reverseFinal M hE κ D G h H (-1) initial C) = 0 := by
      simp only [P, squareHazardCost, H, initial,
        reverseFinal_from_univ M hE κ D G h hG h le_rfl, hd, ite_false]
    rw [hz]
    exact sub_nonpos.mpr (by simp only [P, squareHazardCost]; split_ifs <;> positivity)
  have hbound := hb.trans hg
  change reverseMeanCost M hE κ D G h q (fun k S S' =>
    exitHazardCost M hE κ D G q d h k S S' +
    (-2 : ℝ) * squareHazardCost M hE κ D G q d h k S S') H (-1) initial ≤ 0 at hbound
  rw [reverseMeanCost_add, reverseMeanCost_mul,
    exitHazardCost_mean_eq_exit M hE κ D G h hG q hq0 hq1 d h le_rfl _ _ _ hc] at hbound
  change reverseMeanCost M hE κ D G h q (exitCost d h) (pathHorizon h+1) (-1)
    (fun _ => Set.univ) + (-2 : ℝ) * reverseMeanCost M hE κ D G h q
      (squareHazardCost M hE κ D G q d h) (pathHorizon h+1) (-1) (fun _ => Set.univ) ≤ 0 at hbound
  rw [reverse_exit_total_one M hE κ D G h hG q d hd h le_rfl,
    reverse_square_eq_path_sum M hE κ D G h hG q d h le_rfl] at hbound
  linarith

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

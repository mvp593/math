-- Repacked for the Big O Speedrun verifier (Submission layout, issue #321); see README.md.
import Submission.OAI.Combinatorics.ContingencyTables.Dense.PublishedCheeger
import Submission.ContingencyTablesStatement

namespace OAI

/-!
# Finite weighted Metropolis chain

The holding probability, stationary law, and cut flow are proved from
positive weights, symmetric proposals, and the proposal-degree bound.
Only the final Poincaré consequence uses the explicit published Cheeger input.
-/

namespace ContingencyTables.MetropolisChain

open CommonBasesFPRAS
open scoped BigOperators Classical

noncomputable section

variable {X : Type*} [Fintype X] [Nonempty X]









theorem chain_flow (w : X → ℝ) (hw : ∀ x, 0 < w x)
    (Adj : X → X → Prop) (hsym : ∀ x y, Adj x y ↔ Adj y x)
    (β : ℝ) (hβ : 0 ≤ β) (D : ℕ)
    (hdegree : ∀ x, (Finset.univ.filter (Adj x)).card ≤ D)
    (hproposal : (D : ℝ) * β ≤ 1 / 2) (x y : X) (hxy : x ≠ y) :
    let C := chain w hw Adj hsym β hβ D hdegree hproposal
    C.π x * C.P x y = if Adj x y then β * min (w x) (w y) / normalizer w else 0 := by
  change (w x / normalizer w) * (move w Adj β x y + if x = y then _ else 0) = _
  rw [ite_eq_right hxy, add_zero]
  unfold move
  split_ifs
  · have hx := accept_mass (w x) (w y) (hw x)
    calc
      _ = β * (w x * min 1 (w y / w x)) / normalizer w := by ring
      _ = _ := by rw [hx]
  · exact mul_zero _

theorem chain_cut_flow (w : X → ℝ) (hw : ∀ x, 0 < w x)
    (Adj : X → X → Prop) (hsym : ∀ x y, Adj x y ↔ Adj y x)
    (β : ℝ) (hβ : 0 ≤ β) (D : ℕ)
    (hdegree : ∀ x, (Finset.univ.filter (Adj x)).card ≤ D)
    (hproposal : (D : ℝ) * β ≤ 1 / 2) (S : Finset X) :
    let C := chain w hw Adj hsym β hβ D hdegree hproposal
    (∑ x ∈ S, ∑ y ∈ Sᶜ, C.π x * C.P x y) =
      (β / normalizer w) * (∑ x ∈ S, ∑ y ∈ Sᶜ, if Adj x y then min (w x) (w y) else 0) := by
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  have hxy : x ≠ y := fun h => (Finset.mem_compl.mp hy) (h ▸ hx)
  rw [chain_flow w hw Adj hsym β hβ D hdegree hproposal x y hxy]
  split_ifs <;> ring

theorem poincare_of_weighted_cut (w : X → ℝ) (hw : ∀ x, 0 < w x)
    (Adj : X → X → Prop) (hsym : ∀ x y, Adj x y ↔ Adj y x)
    (β : ℝ) (hβ : 0 ≤ β) (D : ℕ)
    (hdegree : ∀ x, (Finset.univ.filter (Adj x)).card ≤ D)
    (hproposal : (D : ℝ) * β ≤ 1 / 2)
    (hCheeger : PublishedInputs.FiniteCheeger X) (κ : ℝ) (hκ : 0 < κ)
    (hcut : ∀ S : Finset X,
      κ * min (∑ x ∈ S, w x) (∑ x ∈ Sᶜ, w x) ≤
        β * (∑ x ∈ S, ∑ y ∈ Sᶜ, if Adj x y then min (w x) (w y) else 0)) :
    ∀ f : X → ℝ,
      (chain w hw Adj hsym β hβ D hdegree hproposal).variance f ≤
        (2 / κ ^ 2) * (chain w hw Adj hsym β hβ D hdegree hproposal).energy f := by
  apply hCheeger _ κ hκ
  intro S
  rw [chain_cut_flow]
  change κ * min (∑ x ∈ S, w x / normalizer w) (∑ x ∈ Sᶜ, w x / normalizer w) ≤ _
  rw [← Finset.sum_div, ← Finset.sum_div, min_div_div_right (normalizer_pos w hw).le]
  have hz := normalizer_pos w hw
  have h := div_le_div_of_nonneg_right (hcut S) hz.le
  convert h using 1 <;> ring

end

end ContingencyTables.MetropolisChain

end OAI

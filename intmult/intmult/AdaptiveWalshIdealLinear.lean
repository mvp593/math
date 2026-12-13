/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshScaledForwardError

/-! Linearity of the total ideal Walsh axis chain. -/

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open scoped BigOperators

variable {a W : ℕ}

/-- The upstream ideal row is complex-linear on its total input. -/
theorem idealRow_smul (A : ℕ) (s : Shape) (c : ℂ) (v : IdealRow) :
    FlatWalshNode.idealRow A s (c • v) = c • FlatWalshNode.idealRow A s v := by
  funext n
  simp only [FlatWalshNode.idealRow, activeRow, Pi.smul_apply, smul_eq_mul]
  calc
    (∑ j, BoxFin.flatWalsh Finset.univ _ j * (c * v _)) =
        c * ∑ j, BoxFin.flatWalsh Finset.univ _ j * v _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = c * activeRow (grow A s.level) s.suff v n := rfl

/-- The upstream ideal row distributes over a finite sum of total rows. -/
theorem idealRow_sum {ι : Type*} [Fintype ι] (A : ℕ) (s : Shape)
    (v : ι → IdealRow) :
    FlatWalshNode.idealRow A s (∑ i, v i) = ∑ i, FlatWalshNode.idealRow A s (v i) := by
  funext n
  simp only [FlatWalshNode.idealRow, activeRow]
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Every ideal axis chain is complex-linear on total rows. -/
theorem idealChain_smul (s : Shape) (axs : List (Fin (a+1))) (c : ℂ) (v : IdealRow) :
    idealChain (a := a) (W := W) s axs (c • v) = c • idealChain (a := a) (W := W) s axs v := by
  induction axs with
  | nil => rfl
  | cons b rest ih =>
      rw [idealChain_cons, ih, idealRow_smul, ← idealChain_cons]

/-- Every ideal axis chain commutes with finite sums of total rows. -/
theorem idealChain_sum (s : Shape) (axs : List (Fin (a+1))) {ι : Type*} [Fintype ι]
    (v : ι → IdealRow) :
    idealChain (a := a) (W := W) s axs (∑ i, v i) =
      ∑ i, idealChain (a := a) (W := W) s axs (v i) := by
  induction axs with
  | nil => rfl
  | cons b rest ih =>
      rw [idealChain_cons, ih]
      apply idealRow_sum

#print axioms idealChain_smul
#print axioms idealChain_sum
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

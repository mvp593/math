/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexGenerate
import AdaptiveWalshStrokeOuter

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass BinaryQuery
open WalshGeneratedPhysical VisitSplice Matrix
noncomputable section
set_option maxHeartbeats 430000

def diagonal (n : ℕ) : Form (n+n) := Matrix.of fun i j => if i.val = j.val then 1 else 0
def across (n : ℕ) : Form (n+n) := Matrix.of fun i j => if i.val+n = j.val then 1 else 0
def exchange (n : ℕ) : Form (n+n) := Matrix.of fun i j => if i.val+n = j.val ∨ j.val+n = i.val then 1 else 0

theorem across_eval (m u : ℕ) (x : Bits (Arity m u)) :
    phaseBit (m:=m) (u:=u) x = x ⬝ᵥ (across (m+u) *ᵥ x) := by
  let n := m+u
  have left (i : Fin n) : (across n *ᵥ x) (Fin.castAdd n i) = x (Fin.natAdd n i) := by
    rw [mulVec,dotProduct,Finset.sum_eq_single (Fin.natAdd n i)]
    · simp [across]
      apply congrArg x; apply Fin.ext; simp [Nat.add_comm]
    · intro j _ ne
      have h : i.val+n ≠ j.val := fun e => ne (Fin.ext (by rw [← e,Fin.val_natAdd,Nat.add_comm]))
      simp [across,h]
    · simp
  have right (i : Fin n) : (across n *ᵥ x) (Fin.natAdd n i) = 0 := by
    rw [mulVec,dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    have h : i.val+n+n ≠ j.val := by have : j.val < n+n := j.isLt; omega
    simp [across,h]
  have sum := Equiv.sum_comp (indexEquiv m u) (fun i => x (Fin.castAdd n i)*x (Fin.natAdd n i))
  change -(∑ a, x (Fin.castAdd n (indexEquiv m u a))*x (Fin.natAdd n (indexEquiv m u a))) =
    ∑ i : Fin (n+n), x i * (across n *ᵥ x) i
  rw [sum,Fin.sum_univ_add (a:=n) (b:=n)]
  simp only [left,right,mul_zero,Finset.sum_const_zero,add_zero]
  exact (show ∀ z : ZMod 2, -z = z by decide) _

private theorem swapped (m u : ℕ) (x : Bits (Arity m u)) :
    (swapHalves m u).symm x = swapHalves m u x :=
  (swapHalves m u).symm_apply_eq.mpr (swap_twice x).symm

theorem exchange_eq (m u : ℕ) : (swapHalves m u).symm.toLinearMap.toMatrix' = exchange (m+u) := by
  let n := m+u
  ext i j
  rw [LinearMap.toMatrix'_apply,LinearEquiv.coe_coe,swapped]
  let y : Bits (Arity m u) := Pi.single j 1
  refine Fin.addCases (m:=n) (n:=n) (motive:=fun i => swapHalves m u y i = exchange n i j) ?_ ?_ i
  · intro b
    obtain ⟨a,rfl⟩ := (indexEquiv m u).surjective b
    have eq := congrArg (fun p : Paired m u => p.1 a) (halves_swap y)
    change swapHalves m u y (Fin.castAdd n (indexEquiv m u a)) = y (Fin.natAdd n (indexEquiv m u a)) at eq
    rw [eq]
    simp only [y,Pi.single_apply,Fin.ext_iff,Fin.val_natAdd,exchange,of_apply,Fin.val_castAdd]
    split_ifs <;> simp only [n] at * <;> omega
  · intro b
    obtain ⟨a,rfl⟩ := (indexEquiv m u).surjective b
    have eq := congrArg (fun p : Paired m u => p.2 a) (halves_swap y)
    change swapHalves m u y (Fin.natAdd n (indexEquiv m u a)) = y (Fin.castAdd n (indexEquiv m u a)) at eq
    rw [eq]
    simp only [y,Pi.single_apply,Fin.ext_iff,Fin.val_natAdd,exchange,of_apply,Fin.val_castAdd]
    split_ifs <;> simp only [n] at * <;> omega

def halfWidth (k : ℕ) := walshQueryCount k + extra k

theorem pre_matrix (k : ℕ) : (preChart k).address.toLinearMap.toMatrix' = diagonal (halfWidth k) := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  change (Pi.single j 1 : Bits (A k)) i = _
  simp [diagonal,Pi.single_apply,Fin.ext_iff]; rfl

theorem post_matrix (k : ℕ) : (postChart k).address.toLinearMap.toMatrix' = exchange (halfWidth k) :=
  exchange_eq (walshQueryCount k) (extra k)

theorem outer_phase (k : ℕ) (x : Bits (A k)) : (postChart k).phase x = (preChart k).phase x := by
  change 0 + phaseBit (m:=walshQueryCount k) (u:=extra k) ((swapHalves (walshQueryCount k) (extra k)).symm x) = phaseBit (m:=walshQueryCount k) (u:=extra k) x
  rw [zero_add,swapped]
  simp only [phaseBit,halves_swap,mul_comm]

#print axioms across_eval
#print axioms exchange_eq
#print axioms outer_phase
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

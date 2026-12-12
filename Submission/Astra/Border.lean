/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Basic.Real.Basic

/-! Group perturbations by **atom subset** rather than matrix row support. -/
namespace Astra
open Matrix Finset
noncomputable section
variable {n m J : ℕ}

abbrev Mat (n m : ℕ) := Matrix (Fin n) (Fin m) ℝ

def border (A : Mat n n) (U : Mat n m) (W : Mat m n) :=
  (fromBlocks A U W 0).det

def pickU (U : Mat n J) (a : Fin m → Fin J) := U.submatrix id a
def pickW (W : Mat J n) (a : Fin m → Fin J) := W.submatrix a id

def outer (U : Mat n J) (W : Mat J n) (b : Fin J) : Mat n n :=
  of fun r k => U r b * W b k

theorem split (A : Mat n n) (U : Mat n J) (W : Mat J n) (a : Fin m → Fin J)
    (b : Fin J) (d : ℝ) :
    border (A + d • outer U W b) (pickU U a) (pickW W a) =
    border A (pickU U a) (pickW W a) + (-d) *
      border A (pickU U (Fin.snoc a b)) (pickW W (Fin.snoc a b)) := by
  classical
  let B := fromBlocks A (pickU U a) (pickW W a) 0
  let u : Matrix (Fin n ⊕ Fin m) (Fin 1) ℝ := of fun r _ => Sum.elim (fun i => U i b) (fun _ => 0) r
  let w : Matrix (Fin 1) (Fin n ⊕ Fin m) ℝ := of fun _ k => Sum.elim (fun i => W b i) (fun _ => 0) k
  have hb : fromBlocks (A + d • outer U W b) (pickU U a) (pickW W a) 0 = B - u * ((-d) • w) := by
    ext (i|i) (j|j) <;> simp [B, u, w, mul_apply, outer] <;> ring
  let M := fromBlocks B u (0 : Matrix (Fin 1) _ ℝ) 1
  let T := fromBlocks B u w 0
  let l : (Fin n ⊕ Fin m) ⊕ Fin 1 := Sum.inr 0
  have upd : ∀ z : Matrix (Fin 1) (Fin n ⊕ Fin m) ℝ, ∀ y : Mat 1 1,
      M.updateRow l (fromBlocks B u z y l) = fromBlocks B u z y := by
    intro z y
    ext (i|i) j
    · cases j <;> simp [l,M]
    · have : i = 0 := Subsingleton.elim _ _
      subst i; simp [l]
  have row : fromBlocks B u ((-d) • w) 1 l = M l + (-d) • T l := by
    funext j
    cases j <;> simp [M,l,T]
  let e : ((Fin n ⊕ Fin m) ⊕ Fin 1) ≃ (Fin n ⊕ Fin (m+1)) :=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)
  have eq : T = (fromBlocks A (pickU U (Fin.snoc a b)) (pickW W (Fin.snoc a b)) 0).submatrix e e := by
    ext ((i|i)|i) ((j|j)|j) <;>
      simp [T,B,u,w,e,pickU,pickW,show ∀ i : Fin m, Fin.castAdd 1 i = i.castSucc from fun i => rfl,show ∀ i : Fin 1, Fin.natAdd m i = Fin.last m from
        fun i => Fin.ext (by simp [show i = 0 from Subsingleton.elim _ _])]
  unfold border
  rw [hb, ← det_fromBlocks_one₂₂, ← upd ((-d) • w) 1, row, det_updateRow_add, det_updateRow_smul]
  have hm : M.updateRow l (M l) = M := upd 0 1
  have ht : M.updateRow l (T l) = T := upd w 0
  rw [hm,ht,eq,det_submatrix_equiv_self]
  dsimp only [M]
  rw [det_fromBlocks_zero₂₁, det_one, mul_one]

/-- No combinatorial factor beyond one binomial expansion in the number of atoms. -/
theorem perturb_le (A : Mat n n) (U : Mat n J) (W : Mat J n) (d M c : ℝ)
    (hc : 0 ≤ c)
    (h : ∀ m (a : Fin m → Fin J), Function.Injective a →
      |border A (pickU U a) (pickW W a)| ≤ M * c^m) :
    |(of fun i j => A i j + d * ∑ b, U i b * W b j).det| ≤ M * (1+|d| * c)^J := by
  classical
  let F (s : Finset (Fin J)) := A + d • (∑ b ∈ s, outer U W b)
  have step (s : Finset (Fin J)) : ∀ m (a : Fin m → Fin J), Function.Injective a →
      (∀ i, a i ∉ s) → |border (F s) (pickU U a) (pickW W a)| ≤ M*c^m*(1+|d| * c)^s.card := by
    induction s using Finset.induction_on with
    | empty =>
      intro m a ha _
      simpa [F] using h m a ha
    | @insert b s hb ih =>
      intro m a ha hdis
      have hn : b ∉ Set.range a := by
        rintro ⟨i,rfl⟩; exact hdis i (mem_insert_self _ _)
      have hs (i) : a i ∉ s := fun e => hdis i (mem_insert_of_mem e)
      have ht (i : Fin (m+1)) : (Fin.snoc a b : Fin (m+1) → Fin J) i ∉ s := by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using hb
        · simpa using hs j
      have hi := ih _ (Fin.snoc a b) (Fin.snoc_injective_iff.mpr ⟨ha,hn⟩) ht
      have he : F (insert b s) = F s + d • outer U W b := by
        simp [F, sum_insert hb, smul_add, add_comm, add_left_comm, add_assoc]
      rw [he, split, card_insert_of_notMem hb]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_neg]
      refine (add_le_add (ih _ a ha hs) (mul_le_mul_of_nonneg_left hi (abs_nonneg d))).trans_eq ?_
      rw [pow_succ, pow_succ]; ring
  let a : Fin 0 → Fin J := Fin.elim0
  have hh := step univ 0 a (Function.injective_of_subsingleton _) (fun i => i.elim0)
  have hw : F univ = of fun i j => A i j + d * ∑ b, U i b * W b j := by
    ext i j; simp [F, Matrix.sum_apply, outer]
  have hw0 : pickW W a = 0 := by ext i; exact i.elim0
  rw [hw, border, hw0, det_fromBlocks_zero₂₁] at hh
  simpa using hh

end
end Astra
#print axioms Astra.perturb_le
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

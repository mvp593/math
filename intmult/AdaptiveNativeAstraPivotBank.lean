/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotPinSplit

/-! Atomic reserve operations. `Bank` counts at most two opposite-bank
swaps for a transvection (park the target/source in the opposite bank,
perform a legal left-to-right addition, then unpark) and none for a sign.
Opaque arbitrary linear maps are not among these operations. -/
namespace AdaptiveTape.AstraPivot
noncomputable section
set_option maxHeartbeats 1400000
variable {U R : Type} [DecidableEq U] [CommRing R]

def spike (b : U) : U → R := fun a => if a = b then 1 else 0

def addSlot (a b : U) (c : R) (x : U → R) := x + (c * x a) • spike b

def negateSlot (b : U) (x : U → R) := x + (-2*x b) • spike b

inductive Bank : ((U → R) → (U → R)) → ℕ → Prop
  | idle : Bank id 0
  | edit (a b : U) (c : R) (h : a ≠ b) : Bank (addSlot a b c) 2
  | flip (a : U) : Bank (negateSlot a) 0
  | thenDo {g f k l} (a : Bank g k) (b : Bank f l) : Bank (f ∘ g) (k+l)
  | weaken {f k l} (b : Bank f k) (h : k ≤ l) : Bank f l

namespace Bank
variable [Fintype U]

omit [Fintype U] in
private theorem loop (F : Finset U → (U → R) → (U → R)) (init : F ∅ = id)
    (step : ∀ a s, a ∉ s → ∃ g, Bank g 2 ∧ F (insert a s) = g ∘ F s) (s : Finset U) :
    Bank (F s) (2*s.card) := by
  induction s using Finset.induction_on with
  | empty => rw [init]; simpa using (Bank.idle (R := R) (U := U))
  | @insert a s h ih =>
    obtain ⟨g,hg,he⟩ := step a s h
    rw [he,Finset.card_insert_of_notMem h,mul_add,mul_one]; exact ih.thenDo hg

theorem fan (b : U) (u : U → R) (h : u b = 0) :
    Bank (fun x : U → R => x + x b • u) (2*Fintype.card U) := by
  let F (s : Finset U) (x : U → R) := x + x b • ∑ a ∈ s, u a • spike a
  have he : F Finset.univ = (fun x : U → R => x + x b • u) := by
    funext x a; simp [F,Finset.sum_apply,spike,mul_ite]
  rw [← he]
  apply loop F (by funext x; simp [F])
  intro a s ha
  by_cases e : a = b
  · subst a; exact ⟨id,idle.weaken (by omega),by funext x; simp [F,h,ha]⟩
  refine ⟨addSlot b a (u a),edit _ _ _ (Ne.symm e),?_⟩
  funext x
  have hb : F s x b = x b := by simp [F,Finset.sum_apply,spike,mul_ite,h]
  simp only [Function.comp_apply,addSlot,hb,F,Finset.sum_insert ha,smul_add,smul_smul]
  rw [mul_comm (u a)]; abel

theorem gather (b : U) (φ : (U → R) →ₗ[R] R) (h : φ (spike b) = 0) :
    Bank (fun x : U → R => x + φ x • spike b) (2*Fintype.card U) := by
  let F (s : Finset U) (x : U → R) := x + (∑ a ∈ s, φ (spike a) * x a) • spike b
  have he : F Finset.univ = (fun x : U → R => x + φ x • spike b) := by
    funext x
    have hz : (∑ a, x a • spike a : U → R) = x := by funext i; simp [Finset.sum_apply,spike,mul_ite]
    have hw := congrArg φ hz
    rw [map_sum] at hw
    simp only [map_smul,smul_eq_mul,mul_comm (x _)] at hw
    simp only [F,hw]
  rw [← he]
  apply loop F (by funext x; simp [F])
  intro a s ha
  by_cases e : a = b
  · subst a; exact ⟨id,idle.weaken (by omega),by funext x; simp [F,h,ha]⟩
  refine ⟨addSlot a b (φ (spike a)),edit _ _ _ e,?_⟩
  funext x
  have hb : F s x a = x a := by simp [F,spike,e]
  simp only [Function.comp_apply,addSlot,hb,F,Finset.sum_insert ha,add_smul]; abel
end Bank
end
#print axioms Bank.gather
#print axioms Bank.fan
end AdaptiveTape.AstraPivot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

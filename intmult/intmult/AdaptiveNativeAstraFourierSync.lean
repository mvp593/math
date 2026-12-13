/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierPredict

/-! Different shifts change the coefficients and the renumbered tree
sites. They nevertheless use exactly the same stage indices. -/
namespace AdaptiveTape.NativeFourier
open NativePairLoop.Path NativePairLoop.Path.Formula NativeLarge
noncomputable section
set_option maxHeartbeats 900000

private theorem span_collect {α : Type} (l : List α) (f g : α → Formula)
    (h : ∀ i, (f i).stageLen = (g i).stageLen) :
    (collect (l.map f)).stageLen = (collect (l.map g)).stageLen := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change max (f i).stageLen (collect (l.map f)).stageLen =
      max (g i).stageLen (collect (l.map g)).stageLen
    rw [h,ih]

private theorem span_head (a : List Formula) (ha : ∀ f ∈ a, f.stageLen = 1) :
    (a.headD (.leaf [])).stageLen = 1 := by
  cases a with
  | nil => rfl
  | cons f _ => exact ha f (by simp)

private theorem span_elem (n : ℕ) (a b : List Formula) (i : ℕ)
    (ha : ∀ f ∈ a, f.stageLen = 1) (hb : ∀ f ∈ b, f.stageLen = 1) :
    (elem n a i).stageLen = (elem n b i).stageLen := by
  induction n generalizing a b i with
  | zero =>
    rw [elem,elem]
    split
    · rfl
    · split
      · rw [span_head a ha,span_head b hb]
      · rfl
  | succ n ih =>
    rw [elem,elem]
    split
    · rfl
    · apply span_collect
      intro j
      have h₁ := ih (a.take (a.length/2)) (b.take (b.length/2)) j
        (fun f hf => ha f (List.mem_of_mem_take hf)) (fun f hf => hb f (List.mem_of_mem_take hf))
      have h₂ := ih (a.drop (a.length/2)) (b.drop (b.length/2)) (i-j)
        (fun f hf => ha f (List.mem_of_mem_drop hf)) (fun f hf => hb f (List.mem_of_mem_drop hf))
      simp only [piece]
      split
      · exact h₂
      · split
        · exact h₁
        · exact congrArg₂ (· + ·) h₁ h₂

theorem span_predictor {m : ℕ} (β γ : Fin m → ZMod 2) (u v : ℤ) (g : ℕ) :
    (predictor β u g).stageLen = (predictor γ v g).stageLen := by
  have h (δ : Fin m → ZMod 2) : ∀ f ∈ indicators δ, f.stageLen = 1 := by
    intro f hf
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    unfold indicator; split <;> rfl
  simp only [predictor,stageLen_renumber,window,stageLen_scale]
  apply span_collect
  intro i
  rw [stageLen_scale,stageLen_scale]
  apply span_collect
  intro j
  rw [stageLen_scale,stageLen_scale]
  exact span_elem _ _ _ _ (h β) (h γ)

namespace Batch
variable (B : Batch)

/-- Number of global stages computable solely from m. -/
def stages := (predictor (fun _ : Fin B.m => (0 : ZMod 2)) 0 (largeG B.m)).stageLen

theorem stages_eq (p : ℕ) [Fact p.Prime] (i : Fin B.R) :
    B.stages = (B.pencil p i).tree.stageLen :=
  span_predictor _ (shift B.m i) 0 (start B.m) (largeG B.m)

theorem stages_bound : B.stages * (B.m+1) ≤ largeR B.m ^ 12 := by
  have hs : B.stages ≤ B.m ^ 10 := by
    have h := large_predictor_bounds B.arity (fun _ => 0) 0
    rw [stages,NativePrice.stageLen_eq_grade_of_valid _ h.1]
    exact h.2.1.trans (NativePrice.largeG_le_pow_ten B.arity)
  have hq : B.m+1 ≤ B.m * B.m := by
    have := B.arity
    nlinarith
  exact (Nat.mul_le_mul hs hq).trans ((show B.m ^ 10 * (B.m * B.m) = B.m ^ 12 by ring).le.trans
    (Nat.pow_le_pow_left (NativePrice.le_largeR B.arity) _))

#print axioms span_predictor
#print axioms stages_eq
#print axioms stages_bound
end Batch
end
end AdaptiveTape.NativeFourier
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

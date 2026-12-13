/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexTurnTrace

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Film
noncomputable section
set_option maxHeartbeats 450000
variable {P : Parent} {D ε : ℝ} {o : Ops P} {c : Calls P} {src : CoreSource} {saved x : P.Bank}

/-- A block reads the fixed source and adds its own contribution to the
current total. Error and amplitude are both charged additively. -/
def Adds (o : Ops P) (c : Calls P) (src : CoreSource) (saved x : P.Bank) (D ε : ℝ)
    (l : List (Block P.k)) (q : View P → Sheet P) (M δ : ℝ) :=
  ∀ (y : P.Bank) (Y : ℝ), 0 ≤ Y → Quiet y Y → Y + M ≤ limit P.k →
    let jobs := trace o c src saved l (base saved x y)
    let z := l.foldl (step o c src saved) (base saved x y)
    Pending D ε jobs → Cleared D ε jobs ∧ z = base saved x z.1 ∧ Quiet z.1 (Y+M) ∧
      ∀ v, gap v (read z.1) (extract v (read y) + q v) ≤ δ

theorem Adds.append {l r : List (Block P.k)} {q u : View P → Sheet P} {M N δ η : ℝ}
    (a : Adds o c src saved x D ε l q M δ) (b : Adds o c src saved x D ε r u N η)
    (hm : 0 ≤ M) (hn : 0 ≤ N) :
    Adds o c src saved x D ε (l++r) (fun v => q v + u v) (M+N) (δ+η) := by
  intro y Y hy small cap jobs z h
  rw [← add_assoc] at cap
  unfold jobs at h ⊢
  rw [trace_append] at h ⊢
  let w := l.foldl (step o c src saved) (base saved x y)
  obtain ⟨ok,e,p,g⟩ := a y Y hy small ((le_add_of_nonneg_right hn).trans cap) h.split.1
  have tail := h.split.2
  rw [e] at tail
  obtain ⟨ok',e',p',g'⟩ := b w.1 (Y+M) (add_nonneg hy hm) p cap tail
  unfold z
  rw [List.foldl_append,e,← add_assoc]
  refine ⟨ok.append ok',e',p',?_⟩
  intro v
  rw [← add_assoc]
  exact (add_gap v (read w.1) _ _ _).trans (add_le_add (g v) (g' v))

theorem batch {α : Type} (l : List α) (blocks : α → List (Block P.k)) (q : α → View P → Sheet P)
    {M δ : ℝ} (hm : 0 ≤ M) (run : ∀ i ∈ l, Adds o c src saved x D ε (blocks i) (q i) M δ) :
    Adds o c src saved x D ε (l.flatMap blocks) (fun v => (l.map (fun i => q i v)).sum)
      (l.length*M) (l.length*δ) := by
  induction l with
  | nil =>
    intro y Y hy small _ jobs z _
    refine ⟨?_,rfl,?_,?_⟩
    · change Cleared D ε []; simp [Cleared]
    · simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero]; exact small
    · intro v; change gap v (read y) _ ≤ _; simp [gap]
  | cons i l ih =>
    have t := (run i List.mem_cons_self).append (ih (fun j hj => run j (List.mem_cons_of_mem i hj)))
      hm (mul_nonneg (Nat.cast_nonneg _) hm)
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm (_ * M) M,add_comm (_ * δ) δ]
    exact t

#print axioms batch
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartPass

namespace AdaptiveTape.NativeAstraChart.Pass
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space
noncomputable section
set_option maxHeartbeats 300000

/-- The tag is on the instruction, not on the current bank. Expose it,
then repack the unchanged payload and bank before dispatch. -/
def select (l r : Cmd) := splitRoot 0 (fun _ => .pass) (splitRoot 0 (fun _ => .pass)
  (splitRoot 0 (fun b => (Code.pack 0).join (bif b then r else l)) .pass))

private theorem tagged {p : Deck} {env : Env} {x y z : Tree} {b t : ℕ}
    (l r : Cmd) (bit : Bool)
    (h : BoundedFits env (bif bit then r else l) (pile 0 (.fork x y) p) (pile 0 z p) t (b+t) t) :
    BoundedFits env (select l r) (pile 0 (.fork (.fork (.atom bit) x) y) p) (pile 0 z p)
      (t+15) (b+(t+2)) (t+2) := by
  have hc : DeckCap (b+t) (pile 0 (.fork x y) p) := by
    obtain ⟨_,_,run⟩ := h; exact run.start
  have cap : DeckCap (b+(t+2)) (pile 0 (.fork (.fork (.atom bit) x) y) p) := by
    intro j
    have hj := hc j
    by_cases e : j = 0
    · subst j
      simp only [letters_here,List.length_append,Tree.spell_length,Tree.count] at hj ⊢
      omega
    · simp only [pile_far _ _ (Ne.symm e)] at hj ⊢
      omega
  have a := BoundedFits.pack x y p 0 env (depth := 0) (hc.mono (show b+t ≤ b+(t+2) by omega))
  have c := a.join (h.mono le_rfl (by omega) (Nat.le_add_right t 2)) (by omega)
  exact (BoundedFits.pair (c := fun _ => .pass)
    (BoundedFits.pair (c := fun _ => .pass)
      (BoundedFits.bit (c := fun v => (Code.pack 0).join (bif v then r else l)) (d := .pass)
        c cap.exposeFork.exposeFork (by omega)) cap.exposeFork (by omega)) cap (by omega)).mono
          (by omega) le_rfl le_rfl

variable {I J X Y A B : Type} [Codec X] [Codec Y] [Codec A] [Codec B]
  {E : I → ℕ} {F : J → ℕ} {x : I → X} {y : J → Y} {a : I → A} {b : J → A}
  {u : I → B} {v : J → B}

theorem dispatch (h : Pass E (fun i => (x i,a i)) u) (g : Pass F (fun j => (y j,b j)) v) :
    Pass (Sum.elim E F)
      (fun z => (Sum.elim (fun i => Sum.inl (x i)) (fun j => Sum.inr (y j)) z,Sum.elim a b z))
      (Sum.elim u v) := by
  obtain ⟨l,C,hl⟩ := h
  obtain ⟨r,D,hr⟩ := g
  refine ⟨select l r,C+D+15,?_⟩
  intro z env deck base hd
  cases z with
  | inl i =>
    have h := tagged (x := send (x i)) (y := send (a i)) l r false (hl i env deck base hd)
    simp only [Sum.elim_inl,Nat.add_mul]
    exact h.mono (by omega) (by omega) (by omega)
  | inr j =>
    have h := tagged (x := send (y j)) (y := send (b j)) l r true (hr j env deck base hd)
    simp only [Sum.elim_inr,Nat.add_mul]
    exact h.mono (by omega) (by omega) (by omega)

#print axioms dispatch
end
end AdaptiveTape.NativeAstraChart.Pass
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

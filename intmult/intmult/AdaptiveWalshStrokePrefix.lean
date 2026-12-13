/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeRange
import AdaptiveWalshStrokeMix

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice
open private sourceOf weight from AdaptiveWalshFreeMiddleExecution
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 1024

theorem range_fold {α β : Type} (l : List α) (f : β → α → β) (small : β → ℝ → Prop)
    (valid : β → α → Prop) (x : β) (U T R : ℝ) (ht : 0 ≤ T) (hx : small x U)
    (cap : U + l.length * T ≤ R)
    (step : ∀ a i, i ∈ l → ∀ u, 0 ≤ u → small a u → u + T ≤ R → valid a i ∧ small (f a i) (u + T))
    (hu : 0 ≤ U) :
    (∀ p i s, l = p ++ i :: s → valid (p.foldl f x) i) ∧ small (l.foldl f x) (U + l.length * T) := by
  induction l generalizing x U with
  | nil => simp [hx]
  | cons i l ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_ * T),← add_assoc] at cap ⊢
    obtain ⟨hi,hn⟩ := step x i List.mem_cons_self U hu hx
      ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) ht)).trans cap)
    obtain ⟨pre,out⟩ := ih _ _ hn cap (fun a j hj => step a j (List.mem_cons_of_mem _ hj)) (add_nonneg hu ht)
    refine ⟨?_,out⟩
    intro p j s eq
    cases p with
    | nil => simp only [List.nil_append,List.cons.injEq] at eq; exact eq.1 ▸ hi
    | cons d p =>
      obtain ⟨rfl,e⟩ := List.cons.inj eq
      exact pre p j s e

variable {k h : ℕ}

def SmallRows (x : Rows k h) (U : ℝ) := ∀ w b z, ‖value k (x w b z)‖ ≤ U

def mixRange (k : ℕ) (U : ℝ) := (pairs k).length * (massBound k * U + 1)

theorem mix_range (f : Rect k) (x : Rows k h) {U : ℝ} (hu : 0 ≤ U) (hx : SmallRows x U)
    (cap : mixRange k U ≤ limit k) :
    (∀ r, MixFits f x r (massBound k) (pairs k) 0) ∧ SmallRows (distribute f x) (mixRange k U) := by
  let T := massBound k * U + 1
  have ht : 0 ≤ T := by unfold T massBound; positivity
  have one (r : Coord k h) := range_fold (pairs k) (bump f x r)
    (fun a u => ‖value k a‖ ≤ u) (Ready f x r (massBound k)) 0 0 T (limit k) ht
    (by rw [value_zero,norm_zero]) (by rw [zero_add]; exact cap)
  have done (r : Coord k h) : MixFits f x r (massBound k) (pairs k) 0 ∧
      ‖value k ((pairs k).foldl (bump f x r) 0)‖ ≤ mixRange k U := by
    rw [← zero_add (mixRange k U)]
    refine one r ?_ le_rfl
    intro a d _ u _ ha fit
    by_cases hv : d.2 ∈ bitSources f.val
    · let e := (d.1,(⟨d.2,hv⟩ : {w : WalshFilmLabel k // w ∈ bitSources f.val}))
      let j := sourceOf f e r
      have m := mac_range _ _ _ (middle_le f e r) (hx j.1 j.2.1 j.2.2) ha
        (by unfold T at fit; linarith only [fit])
      refine ⟨fun _ => ⟨middle_le f e r,m.1⟩,?_⟩
      rw [bump,sendOne,dite_eq_left hv]
      exact m.2.trans (by unfold T; linarith)
    · refine ⟨fun h => (hv h).elim,?_⟩
      rw [bump,sendOne,dite_eq_right hv]
      exact ha.trans (le_add_of_nonneg_right ht)
  refine ⟨fun r => (done r).1,?_⟩
  intro w b z
  simpa only [pairs,List.foldl_flatMap,List.foldl_map,bump,distribute] using (done (w,b,z)).2

#print axioms mix_range
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

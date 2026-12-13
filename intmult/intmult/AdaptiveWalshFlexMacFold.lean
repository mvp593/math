/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokePrefix

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.Computability.IntegerMultiplication WalshGeneratedPhysical
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
noncomputable section
set_option maxHeartbeats 420000
variable {k : ℕ} {J : Type} {U B ε : ℝ}

theorem mac_fold (part : Bool) (active : J → Prop) [DecidablePred active]
    (q : J → ℚ) (x : J → Record k) (y : J → ℚ)
    (hu : 0 ≤ U) (hb : 0 ≤ B) (he : 0 ≤ ε)
    (hq : ∀ j, ‖(q j : ℂ)‖ ≤ B) (hx : ∀ j, ‖value k (x j)‖ ≤ U)
    (hy : ∀ j, ‖(component part (x j) : ℂ) - (y j : ℂ)‖ ≤ ε)
    (l : List J) (cap : l.length * (B * U + 1) ≤ limit k) :
    let r := l.foldl (fun a j => if active j then walshGrainMulAdd (exactFraction (q j)) (x j) a else a) 0
    let s := (l.map fun j => if active j then q j * y j else 0).sum
    ‖value k r‖ ≤ l.length * (B * U + 1) ∧
    ‖(component part r : ℂ) - (s : ℂ)‖ ≤ l.length * delta k B ε := by
  have hd : 0 ≤ delta k B ε := by unfold delta; positivity
  induction l using List.reverseRecOn with
  | nil =>
    have hz : component (k:=k) part 0 = 0 := by simp [component,Grid.aspect,Grid.lift]
    simp [hz,value_zero]
  | append_singleton l j ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.map_append,List.map_singleton,
      List.sum_append,List.sum_singleton,List.length_append,List.length_singleton,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul] at cap ⊢
    have old := ih ((le_add_of_nonneg_right (by positivity)).trans cap)
    let r := l.foldl (fun a j => if active j then walshGrainMulAdd (exactFraction (q j)) (x j) a else a) 0
    split
    next ha =>
      have h := mac_range _ _ r (hq j) (hx j) old.1 (by linarith only [cap])
      refine ⟨h.2.trans (by linarith only []),?_⟩
      have t := mac_shift part (q j) (x j) r (y j) h.1
      refine (norm_sub_le_norm_sub_add_norm_sub _ ((component part r + q j * y j : ℚ) : ℂ) _).trans ?_
      rw [add_comm (_ * delta k B ε)]
      refine add_le_add (t.trans (add_le_add le_rfl (mul_le_mul (hq j) (hy j) (norm_nonneg _) hb))) ?_
      rw [Rat.cast_add,Rat.cast_add,add_sub_add_right_eq_sub]
      exact old.2
    next =>
      rw [add_zero]
      exact ⟨old.1.trans (le_add_of_nonneg_right (by positivity)),old.2.trans (le_add_of_nonneg_right hd)⟩

#print axioms mac_fold
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

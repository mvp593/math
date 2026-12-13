/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeElementary

namespace AdaptiveTape.NativePairLoop.Path.Formula
open OAI.LinearAlgebra.FiniteFourier

theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := a.val_lt
  have hval : a.val = 0 ∨ a.val = 1 := by omega
  have hcast : ((a.val : ZMod 2)) = a := ZMod.natCast_zmod_val a
  rcases hval with h | h
  · left
    rw [← hcast, h]
    simp
  · right
    rw [← hcast, h]
    simp

theorem eval_indicator_eq {m : ℕ} (sign β : Fin m → ZMod 2) (x : ℕ → ℤ)
    (hx : ∀ i : Fin m, x (i.val + 1) = ((sign i).val : ℤ)) (i : Fin m) :
    eval x (indicator i.val (β i)) = (((sign i + β i).val : ℕ) : ℤ) := by
  have hx_i : x (i.val + 1) = ((sign i).val : ℤ) := hx i
  -- rewrite the RHS cast (as `ZMod.cast` to ℤ) back to `.val` cast, first
  have hrhs : (((sign i + β i).val : ℕ) : ℤ) = ((ZMod.cast (sign i + β i) : ℤ)) := by
    rw [ZMod.cast_eq_val]
  rw [hrhs]
  rcases zmod2_eq_zero_or_one (sign i) with hs | hs <;>
    rcases zmod2_eq_zero_or_one (β i) with hb | hb <;>
    · rw [hs, hb]
      simp only [indicator, Formula.eval, termVal, ite_true, ite_false,
        show ((1 : ZMod 2) = 0) = False from by decide]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hx_i, hs]
      simp only [show (i.val + 1 : ℕ) ≠ 0 by omega, if_false, if_true]
      norm_num only [Int.cast_one, Int.cast_neg, Int.cast_zero, mul_one,
        show ((1 : ZMod 2).val : ℤ) = 1 from rfl, show ((0 : ZMod 2).val : ℤ) = 0 from rfl,
        ZMod.cast_eq_val, show ((2 : ZMod 2).val : ℤ) = 0 from rfl]

theorem indicators_eval_zero_or_one {m : ℕ} (sign β : Fin m → ZMod 2) (x : ℕ → ℤ)
    (hx : ∀ i : Fin m, x (i.val + 1) = ((sign i).val : ℤ))
    {f : Formula} (hf : f ∈ indicators β) :
    eval x f = 0 ∨ eval x f = 1 := by
  simp only [indicators, List.mem_ofFn] at hf
  obtain ⟨i, rfl⟩ := hf
  rw [eval_indicator_eq sign β x hx i]
  have hlt : (sign i + β i).val < 2 := (sign i + β i).val_lt
  interval_cases h : (sign i + β i).val
  · left; simp
  · right; simp

theorem indicators_eval_sum {m : ℕ} (sign β : Fin m → ZMod 2) (x : ℕ → ℤ)
    (hx : ∀ i : Fin m, x (i.val + 1) = ((sign i).val : ℤ)) :
    (((indicators β).map (eval x)).sum : ℤ) = ((shiftedCount sign β : ℕ) : ℤ) := by
  have hmap : ((indicators β).map (eval x)) =
      List.ofFn (fun i : Fin m => (((sign i + β i).val : ℕ) : ℤ)) := by
    unfold indicators
    rw [List.map_ofFn]
    congr 1
    funext i
    exact eval_indicator_eq sign β x hx i
  rw [hmap]
  simp [shiftedCount, List.sum_ofFn]

theorem indicator_leaves_valid_grade_treeSize (j : ℕ) (b : ZMod 2) :
    (indicator j b).valid ∧ (indicator j b).grade = 1 ∧ (indicator j b).treeSize ≤ 3 := by
  by_cases hb : b = 0 <;> simp [indicator, hb, valid, grade, treeSize]

theorem indicators_main {m : ℕ} (sign β : Fin m → ZMod 2) (x : ℕ → ℤ)
    (hx : ∀ i : Fin m, x (i.val + 1) = ((sign i).val : ℤ)) :
    (∀ f ∈ indicators β, eval x f = 0 ∨ eval x f = 1) ∧
    (((indicators β).map (eval x)).sum : ℤ) = ((shiftedCount sign β : ℕ) : ℤ) ∧
    (∀ f ∈ indicators β, f.valid ∧ f.grade = 1 ∧ f.treeSize ≤ 3) := by
  refine ⟨fun f hf => indicators_eval_zero_or_one sign β x hx hf,
    indicators_eval_sum sign β x hx, ?_⟩
  intro f hf
  simp only [indicators, List.mem_ofFn] at hf
  obtain ⟨i, rfl⟩ := hf
  exact indicator_leaves_valid_grade_treeSize i.val (β i)

#print axioms zmod2_eq_zero_or_one
#print axioms eval_indicator_eq
#print axioms indicators_eval_zero_or_one
#print axioms indicators_eval_sum
#print axioms indicator_leaves_valid_grade_treeSize
#print axioms indicators_main

end AdaptiveTape.NativePairLoop.Path.Formula
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

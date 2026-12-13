/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePhysicalPoly
import OAI.Computability.NearSquareRoot.BoundedProductRight

/-! Generic polynomial join-pair closure for `BoundedTask`: two bounded tasks
on a common index type, with polynomial budgets in a common size function
`R`, can be run in sequence on the two fields of a fork, parking the first
output while the second field is consumed. The counts of the output `y` and
the input `u` are bounded by the space budgets of the respective tasks:
a successful bounded run finishes with the output tree on register `0`, and
`BoundedRun.finish` bounds its length by the absolute cap. -/

namespace AdaptiveTape.NativeGood

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot

/-- The output count of a `BoundedTask` is bounded by its space budget:
the finishing deck has the output tree on register `0`, whose letter length
is the tree's count. -/
private theorem count_le_of_boundedTask {I : Type} {a b : I → Tree} {t s : I → ℕ}
    {K : ℕ} {cmd : Cmd}
    (hc : ∀ i env r base, (∀ j, (letters r j).length ≤ base) →
      BoundedFits env cmd (pile 0 (a i) r) (pile 0 (b i) r)
        (K * (t i + 1)) (base + K * (s i + 1)) (K * (s i + 1))) :
    ∀ i, (b i).count ≤ K * (s i + 1) := by
  intro i
  obtain ⟨n, hn, run⟩ := hc i [] (fun _ => []) 0 (fun j => by simp [letters])
  have hfin := run.finish 0
  rw [letters_here] at hfin
  simp only [Tree.spell_length, letters, List.flatMap_nil,
    List.append_nil, Nat.zero_add] at hfin
  exact hfin

/-- Uniform polynomial closure under pairing two bounded tasks by a fork.
The first task runs on the first field (`BoundedTask.left`, parking `u`),
then the second runs on the second field (`BoundedTask.right`, parking
the first output `y`). Both the time and the space of the composite are
bounded by a single polynomial in `R i + 1`. -/
theorem boundedTask_fork_pair_poly {I : Type} {R : I → ℕ} {x y u v : I → Tree}
    (hx : ∃ C e : ℕ,
      let budget (i : I) := C * (R i + 1) ^ e
      BoundedTask budget budget x y)
    (hu : ∃ C e : ℕ,
      let budget (i : I) := C * (R i + 1) ^ e
      BoundedTask budget budget u v) :
    ∃ C e : ℕ,
      let budget (i : I) := C * (R i + 1) ^ e
      BoundedTask budget budget (fun i => .fork (x i) (u i))
        (fun i => .fork (y i) (v i)) := by
  obtain ⟨C₁, e₁, h₁⟩ := hx
  obtain ⟨C₂, e₂, h₂⟩ := hu
  have htask₁ : BoundedTask (fun i => C₁ * (R i + 1) ^ e₁)
      (fun i => C₁ * (R i + 1) ^ e₁) x y := h₁
  have htask₂ : BoundedTask (fun i => C₂ * (R i + 1) ^ e₂)
      (fun i => C₂ * (R i + 1) ^ e₂) u v := h₂
  obtain ⟨cmd₁, K₁, hcmd₁⟩ := h₁
  obtain ⟨cmd₂, K₂, hcmd₂⟩ := h₂
  have hcount_y : ∀ i, (y i).count ≤ K₁ * (C₁ * (R i + 1) ^ e₁ + 1) :=
    count_le_of_boundedTask hcmd₁
  have hcount_u : ∀ i, (u i).count ≤ K₂ * (C₂ * (R i + 1) ^ e₂ + 1) := by
    intro i
    obtain ⟨n, hn, run⟩ := hcmd₂ i [] (fun _ => []) 0 (fun j => by simp [letters])
    have hstart := run.start 0
    rw [letters_here] at hstart
    simp only [Tree.spell_length, letters, List.flatMap_nil,
      List.append_nil, Nat.zero_add] at hstart
    exact hstart
  let first := htask₁.left u
  let second := htask₂.right y
  let run := first.compose second
  refine ⟨C₁ + C₂ + K₁ * (C₁ + 1) + K₂ * (C₂ + 1) + 1, max e₁ e₂, run.mono ?_ ?_⟩
  · intro i
    have hP₁ : (R i + 1) ^ e₁ ≤ (R i + 1) ^ max e₁ e₂ :=
      Nat.pow_le_pow_right (Nat.le_add_left 1 _) (Nat.le_max_left _ _)
    have hP₂ : (R i + 1) ^ e₂ ≤ (R i + 1) ^ max e₁ e₂ :=
      Nat.pow_le_pow_right (Nat.le_add_left 1 _) (Nat.le_max_right _ _)
    have hb₁ : C₁ * (R i + 1) ^ e₁ ≤ C₁ * (R i + 1) ^ max e₁ e₂ :=
      Nat.mul_le_mul_left C₁ hP₁
    have hb₂ : C₂ * (R i + 1) ^ e₂ ≤ C₂ * (R i + 1) ^ max e₁ e₂ :=
      Nat.mul_le_mul_left C₂ hP₂
    have hPpos : 1 ≤ (R i + 1) ^ max e₁ e₂ := Nat.one_le_pow _ _ (Nat.le_add_left 1 _)
    have hcy : (y i).count ≤ K₁ * (C₁ + 1) * (R i + 1) ^ max e₁ e₂ :=
      (hcount_y i).trans (by
        calc K₁ * (C₁ * (R i + 1) ^ e₁ + 1)
            ≤ K₁ * (C₁ * (R i + 1) ^ max e₁ e₂ + (R i + 1) ^ max e₁ e₂) :=
              Nat.mul_le_mul_left K₁ (Nat.add_le_add hb₁ hPpos)
          _ = K₁ * (C₁ + 1) * (R i + 1) ^ max e₁ e₂ := by ring)
    calc C₁ * (R i + 1) ^ e₁ + ((y i).count + C₂ * (R i + 1) ^ e₂)
        ≤ (C₁ + C₂ + K₁ * (C₁ + 1)) * (R i + 1) ^ max e₁ e₂ := by
          have hdist : (C₁ + C₂ + K₁ * (C₁ + 1)) * (R i + 1) ^ max e₁ e₂
              = C₁ * (R i + 1) ^ max e₁ e₂ + C₂ * (R i + 1) ^ max e₁ e₂
                + K₁ * (C₁ + 1) * (R i + 1) ^ max e₁ e₂ := by ring
          rw [hdist]
          omega
      _ ≤ (C₁ + C₂ + K₁ * (C₁ + 1) + K₂ * (C₂ + 1) + 1) * (R i + 1) ^ max e₁ e₂ :=
          Nat.mul_le_mul_right _ (by omega)
  · intro i
    have hP₁ : (R i + 1) ^ e₁ ≤ (R i + 1) ^ max e₁ e₂ :=
      Nat.pow_le_pow_right (Nat.le_add_left 1 _) (Nat.le_max_left _ _)
    have hP₂ : (R i + 1) ^ e₂ ≤ (R i + 1) ^ max e₁ e₂ :=
      Nat.pow_le_pow_right (Nat.le_add_left 1 _) (Nat.le_max_right _ _)
    have hb₁ : C₁ * (R i + 1) ^ e₁ ≤ C₁ * (R i + 1) ^ max e₁ e₂ :=
      Nat.mul_le_mul_left C₁ hP₁
    have hb₂ : C₂ * (R i + 1) ^ e₂ ≤ C₂ * (R i + 1) ^ max e₁ e₂ :=
      Nat.mul_le_mul_left C₂ hP₂
    have hPpos : 1 ≤ (R i + 1) ^ max e₁ e₂ := Nat.one_le_pow _ _ (Nat.le_add_left 1 _)
    have hcy : (y i).count ≤ K₁ * (C₁ + 1) * (R i + 1) ^ max e₁ e₂ :=
      (hcount_y i).trans (by
        calc K₁ * (C₁ * (R i + 1) ^ e₁ + 1)
            ≤ K₁ * (C₁ * (R i + 1) ^ max e₁ e₂ + (R i + 1) ^ max e₁ e₂) :=
              Nat.mul_le_mul_left K₁ (Nat.add_le_add hb₁ hPpos)
          _ = K₁ * (C₁ + 1) * (R i + 1) ^ max e₁ e₂ := by ring)
    have hcu : (u i).count ≤ K₂ * (C₂ + 1) * (R i + 1) ^ max e₁ e₂ :=
      (hcount_u i).trans (by
        calc K₂ * (C₂ * (R i + 1) ^ e₂ + 1)
            ≤ K₂ * (C₂ * (R i + 1) ^ max e₁ e₂ + (R i + 1) ^ max e₁ e₂) :=
              Nat.mul_le_mul_left K₂ (Nat.add_le_add hb₂ hPpos)
          _ = K₂ * (C₂ + 1) * (R i + 1) ^ max e₁ e₂ := by ring)
    have hleft : C₁ * (R i + 1) ^ e₁ + (u i).count
        ≤ (C₁ + C₂ + K₁ * (C₁ + 1) + K₂ * (C₂ + 1) + 1) * (R i + 1) ^ max e₁ e₂ := by
      calc C₁ * (R i + 1) ^ e₁ + (u i).count
          ≤ (C₁ + K₂ * (C₂ + 1)) * (R i + 1) ^ max e₁ e₂ := by
            have hdist : (C₁ + K₂ * (C₂ + 1)) * (R i + 1) ^ max e₁ e₂
                = C₁ * (R i + 1) ^ max e₁ e₂ + K₂ * (C₂ + 1) * (R i + 1) ^ max e₁ e₂ := by ring
            rw [hdist]
            omega
        _ ≤ (C₁ + C₂ + K₁ * (C₁ + 1) + K₂ * (C₂ + 1) + 1) * (R i + 1) ^ max e₁ e₂ :=
            Nat.mul_le_mul_right _ (by omega)
    have hright : C₂ * (R i + 1) ^ e₂ + (y i).count
        ≤ (C₁ + C₂ + K₁ * (C₁ + 1) + K₂ * (C₂ + 1) + 1) * (R i + 1) ^ max e₁ e₂ := by
      calc C₂ * (R i + 1) ^ e₂ + (y i).count
          ≤ (C₂ + K₁ * (C₁ + 1)) * (R i + 1) ^ max e₁ e₂ := by
            have hdist : (C₂ + K₁ * (C₁ + 1)) * (R i + 1) ^ max e₁ e₂
                = C₂ * (R i + 1) ^ max e₁ e₂ + K₁ * (C₁ + 1) * (R i + 1) ^ max e₁ e₂ := by ring
            rw [hdist]
            omega
        _ ≤ (C₁ + C₂ + K₁ * (C₁ + 1) + K₂ * (C₂ + 1) + 1) * (R i + 1) ^ max e₁ e₂ :=
            Nat.mul_le_mul_right _ (by omega)
    omega

end AdaptiveTape.NativeGood

#print axioms AdaptiveTape.NativeGood.boundedTask_fork_pair_poly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

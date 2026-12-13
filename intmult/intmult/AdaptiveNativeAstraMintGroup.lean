/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintSheet
import AdaptiveNativeAstraMintFleet

/-! Fuse the numbered header expansion with a uniform command on every
shift. Neither input nor output passes the live deck to a polynomial setup. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space
set_option maxHeartbeats 700000

variable {I X Y Z : Type} [Codec X] [Codec Y] [Codec Z]
    {R n N : I → ℕ} {input : I → Tree}

theorem billed_larger {e : ℕ} (h : ∀ i, n i ≤ N i) (i : I) :
    bill R n e i ≤ bill R N e i := Nat.mul_le_mul_right _ (Nat.succ_le_succ (h i))

theorem billed_full {e : ℕ} (R n : I → ℕ) (i : I) :
    fleet R (bill R n e) i ≤ 2 * bill R n (e+1) i := by
  have h₁ : 1 ≤ bill R n e i := Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.succ_pos _) _)
  have h₂ : bill R n (e+1) i = (R i+1) * bill R n e i := by unfold bill; rw [pow_succ]; ac_rfl
  rw [h₂,fleet,Nat.mul_left_comm 2]
  exact Nat.mul_le_mul_left _ (by omega)

theorem prepare_fleet {d e : ℕ} {x : Across R → X} {y : Across R → Y} {z : Across R → Z}
    (h : ∀ i, n i ≤ N i)
    (prep : BoundedTask (bill R n d) (bill R n d) input (fun i => send (stream x i)))
    (call : BoundedTask (fun j => bill R n e j.1) (fun j => bill R n e j.1)
      (fun j => send (x j,y j)) (fun j => send (z j))) :
    ∃ f, BoundedTask (bill R N f) (bill R N f)
      (fun i => Code.Tree.fork (input i) (send (stream y i))) (fun i => send (stream z i)) := by
  have all := parallel (n := R) (t := bill R n e) (x := x) (y := y) (z := z) call
  obtain ⟨C,hC⟩ := counts all
  let f := d+(e+1)
  have h₁ (i : I) : bill R n d i ≤ bill R N f i :=
    (bill_mono (Nat.le_add_right d (e+1)) _).trans (billed_larger h i)
  have h₂ (i : I) : fleet R (bill R n e) i ≤ 2*bill R N f i :=
    (billed_full R n i).trans (Nat.mul_le_mul_left _
      ((bill_mono (Nat.le_add_left (e+1) d) _).trans (billed_larger h i)))
  refine ⟨f,((prep.left (fun i => send (stream y i))).compose all).bound 3 (2*C+3) ?_ ?_⟩
  · intro i; have := h₁ i; have := h₂ i; omega
  intro i
  have le : size (stream y i) ≤ C*(2*bill R N f i+1) := by
    refine le_trans ?_ ((hC i).1.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (h₂ i))))
    change _ ≤ size (stream x i,stream y i); simp only [size_prod]; omega
  change max (bill R n d i + size (stream y i)) (fleet R (bill R n e) i) + 1 ≤ _
  have := h₁ i; have := h₂ i
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_succ C]; rw [Nat.mul_succ C,Nat.mul_left_comm C] at le
  omega

#print axioms prepare_fleet
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

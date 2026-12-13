/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierBank

/-! Discharge the polynomial short-dimension side condition from an
explicit polylogarithmic word-width bound. No assumption on the lengths
of the two spectator axes. -/
namespace AdaptiveTape.NativeFourier
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open NativeSite.AstraMint NativeGood
noncomputable section
set_option maxHeartbeats 800000

namespace Batch

theorem arity_le_thin (B : Batch) : B.m ≤ B.thin := by
  let t := Nat.clog 2 B.m
  have ht : 0 < t := Nat.clog_pos (by decide : 1 < 2) B.arity
  have h₁ : B.m ≤ 2 ^ t := Nat.le_pow_clog (by decide) _
  have hm := B.arity
  apply (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < B.m) 3)).mpr
  calc
    _ = B.m ^ 4 := by ring
    _ ≤ (2^t) ^ 4 := Nat.pow_le_pow_left h₁ _
    _ = 2^(t*4) := (pow_mul _ _ _).symm
    _ ≤ 2^(t*(6*t)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left t (by omega))
    _ = B.R := rfl
end Batch

namespace Wire.Skinny.Transfer
variable {I : Type} (v : I → Transfer)

def Graded := ∃ c : ℕ, ∀ i, (v i).w ≤ c * (Nat.clog 2 (v i).B.m + 2)^3

theorem dominated (h : Graded v) : Dom (fun i => (v i).short) (fun i => (v i).w) := by
  obtain ⟨c,hc⟩ := h
  have hm : Dom (fun i => (v i).short) (fun i => Nat.clog 2 (v i).B.m) :=
    (Dom.base _).mono fun i => (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans (v i).B.arity_le_thin
  exact ((Dom.const _ c).mul ((hm.add (Dom.const _ 2)).pow 3)).mono hc

theorem expand {X Y : Type} [Codec X] [Codec Y] {x : I → X} {y : I → Y}
    (h : Fast (fun i => (v i).short) (fun i => (v i).long * (v i).short) x y) :
    Fast (fun i => (v i).B.R) (fun i => (v i).B.N) x y := by
  obtain ⟨e,he⟩ := h
  refine ⟨e,he.mono ?_ ?_⟩
  all_goals
    intro i
    let B := (v i).B
    have hR : (v i).short ≤ B.R := Nat.div_le_self _ _
    have hN : (v i).long * (v i).short ≤ B.N := by
      change B.span * B.S * (v i).short ≤ B.N
      exact (Nat.mul_le_mul_left _ hR).trans (le_of_eq (by unfold Batch.span Batch.N; ac_rfl))
    exact Nat.mul_le_mul (Nat.succ_le_succ hN) (Nat.pow_le_pow_left (Nat.succ_le_succ hR) e)

/-- Actual pre/post commands over entire spatial check lists, charged at
one uniform arity polynomial times the full bank length. -/
theorem commands (enc : AstraSolve.E × AstraSolve.E → Word) (dec : Word → AstraSolve.E × AstraSolve.E)
    (he : Easy enc) (hd : Easy dec) (hde : Function.LeftInverse dec enc)
    (h : Graded v) (same : ∀ i, (v i).enc = enc) :
    Fast (fun i => (v i).B.R) (fun i => (v i).B.N)
      (fun i => (tally (v i).short,(v i).stream false))
      (fun i => (v i).panelJob.sheet.raw.2.2.2.2) ∧
    Fast (fun i => (v i).B.R) (fun i => (v i).B.N)
      (fun i => ((tally (v i).short,tally (v i).long),(v i).panelJob.sheet.result))
      (fun i => (v i).stream true) :=
  ⟨expand v (front enc dec v (dominated v h) same hde he hd),
   expand v (back enc dec v (dominated v h) same hde hd)⟩

#print axioms Batch.arity_le_thin
#print axioms commands
end Wire.Skinny.Transfer
end
end AdaptiveTape.NativeFourier
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

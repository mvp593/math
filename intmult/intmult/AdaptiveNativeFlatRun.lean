/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePairExecution
import AdaptiveNativeFlatMint
import AdaptiveNativeFlatPrice
import AdaptiveNativeFlatIndex
import AdaptiveNativeFlatChain

namespace AdaptiveTape.NativePairLoop.Action
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open AdaptiveNativePairedValue AdaptiveNativeDigitOrdinal
noncomputable section

theorem actionTask : ∃ d : ℕ, 2 ≤ d ∧ BoundedTask (fun a : Action => a.price d)
    (fun a => a.price d) (fun a => send a.wire) (fun a => send a.out) := by
  obtain ⟨d,hd,A,loop⟩ := execute
  refine ⟨d,hd,(mint_bounded.compose (loop.on input)).bound (A+501) (A+501) ?_ ?_⟩ <;>
    intro a <;> have h := a.wire_add_start_add_one_le hd
  · change size a.wire + size a.start + 1 + A * (a.fs.length+1)^2 * meter d a.i + 1 ≤
      (A+501)*(a.price d+1)
    rw [Nat.mul_assoc A,← price,Nat.add_mul A,Nat.mul_succ A]; omega
  · change max (size a.wire + size a.start + 1) (A * (a.fs.length+1)^2 * meter d a.i) + 1 ≤
      (A+501)*(a.price d+1)
    rw [Nat.mul_assoc A,← price,Nat.add_mul A,Nat.mul_succ A]; omega

/-- A fixed command. The uniform scratch bound covers regrouping the source,
initializing, the ordered list of operations and release of the source. -/
theorem actionFits : ∃ (d K : ℕ) (cmd : Cmd), 2 ≤ d ∧ ∀ (a : Action),
    (∀ (env : Env) (r : Deck) (base : ℕ), (∀ j, (letters r j).length ≤ base) →
      BoundedFits env cmd (pile 0 (send a.wire) r) (pile 0 (send a.out) r)
        (K*a.price d) (base+K*a.price d) (K*a.price d)) ∧
    ∀ {M : ℕ} [Fact M.Prime], value a.p = M → ∀ t, t < a.i.k →
      @dstBank M a.i.P a.i.b a.i.S a.out t =
        runPairs (@srcBank M a.i.P a.i.b a.i.S a.src t) (fun _ _ _ => 0)
          (decodedFactors (M := M) a.factors) := by
  obtain ⟨d,hd,cmd,C,h⟩ := actionTask
  refine ⟨d,C*2,cmd,hd,fun a => ⟨?_,fun hval _ ht => a.dstBank_out_eq_runPairs hval ht⟩⟩
  intro env r base hr
  have hp : 0 < a.price d := by unfold price meter; positivity
  have hu : C*(a.price d+1) ≤ C*2*a.price d := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C (by omega)
  exact (h a env r base hr).mono hu (Nat.add_le_add_left hu _) hu

#print axioms actionTask
#print axioms actionFits
end
end AdaptiveTape.NativePairLoop.Action
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

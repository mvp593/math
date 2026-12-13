/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeContribute
import AdaptiveNativeTermScope
import AdaptiveNativeTermZero

namespace AdaptiveTape.NativePairLoop.Path
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeTileSizes
noncomputable section
set_option maxHeartbeats 1000000

def termsDue (d : ℕ) (p : TermInAll) :=
  (p.1.2.1.length + 1)^2 * (p.1.1.2 + 1)^2 * price d p.1.1.1

theorem sum_task : ∃ d : ℕ, 2 ≤ d ∧ BoundedTask (termsDue d) (termsDue d)
    (fun p => send p.1.2) (fun p => send (runStages contribute p.1.2.1 p.1.2.2)) := by
  obtain ⟨d,hd,H⟩ := contribute_task
  have hp : ∀ l cs s, (∀ c ∈ cs, Legal l c) → TermGood l s → TermGood l (contribute cs s) :=
    fun _ _ _ hc hs => ready_contribute hs hc
  let F := {p : (Limits × ℕ) × List Control × TermState //
    (p.2.1.length ≤ p.1.2 ∧ ∀ c ∈ p.2.1, Legal p.1.1 c) ∧ TermGood p.1.1 p.2.2}
  let proj : F → Batch := fun p => ⟨(p.1.1.1,p.1.2),p.2.1.2,p.2.2⟩
  have h (p : F) : due d (proj p) ≤ (p.1.1.2 + 1)^2 * price d p.1.1.1 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right p.2.1.1 1) 2)
  obtain ⟨A,ha⟩ := termScope_bounded hd contribute hp ((H.on proj).mono h h)
  refine ⟨d,hd,ha.bound (A+1) (A+1) ?_ ?_⟩ <;> intro p <;>
    simp only [termsDue,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,one_mul,mul_one] <;> omega

theorem sum_ready {l : Limits} (css : List (List Control)) (s : Banks) (hs : ready l s)
    (hc : ∀ cs ∈ css, ∀ c ∈ cs, Legal l c) : ready l (runStages contribute css s) := by
  induction css generalizing s with
  | nil => exact hs
  | cons cs css ih =>
    exact ih _ (ready_contribute hs (hc cs List.mem_cons_self))
      (fun _ h => hc _ (List.mem_cons_of_mem _ h))

#print axioms sum_task
#print axioms sum_ready
end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

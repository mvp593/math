/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinScript
import AdaptiveNativeThinFastPrice

namespace AdaptiveTape.NativeFourier.ThinRun
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec NativeSite.AstraMint Filter
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 512

private theorem promote {X Y : Type} [Codec X] [Codec Y] {x : Case → X} {y : Case → Y}
    (h : Fast Case.R Case.N x y) :
    ∀ᶠ parameter : ℕ in atTop, ∀ᶠ cutoff : ℕ in atTop, ∀ H : Ready cutoff parameter,
      Metered parameter (x ∘ atCase H) (y ∘ atCase H) := by
  obtain ⟨d,t⟩ := h
  obtain ⟨K,hK⟩ := Batch.fastPrice_le_allowance_eventually d
  refine hK.mono fun parameter hp => hp.mono fun cutoff hc H => ?_
  apply Metered.localTask (t.on (atCase H))
  refine ⟨K,fun i => ?_⟩
  have h₁ := hc H i
  rw [Nat.mul_assoc] at h₁
  exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans h₁

private theorem run_gate {b : Bool} (s : Script b) :
    ∀ᶠ parameter : ℕ in atTop, ∀ᶠ cutoff : ℕ in atTop, ∀ H : Ready cutoff parameter,
      ∃ r : Gate H b, Paid r := by
  obtain ⟨C,d,h⟩ := s.price
  obtain ⟨L,hL⟩ := Batch.fastPrice_le_allowance_eventually d
  exact hL.mono fun _ hp => hp.mono fun _ hc H => ⟨s.gate H,s.paid_of_bill H h (hc H)⟩

/-- Assemble the actual repair witness from three local commands and the
single-visit commands. No recursion, summation or ordinary budgets remain
as hypotheses on a loop, a whole solve or a family of packets. -/
theorem repair (a : Locals) (g : ∀ b, Nonempty (Script b)) :
    ∀ᶠ parameter : ℕ in atTop, ∀ᶠ cutoff : ℕ in atTop, ∀ H : Ready cutoff parameter,
      Plan.RunsRepair (physicalPlan H) := by
  obtain ⟨s⟩ := g false
  obtain ⟨t⟩ := g true
  filter_upwards [promote a.form,promote a.recover,promote a.deposit,run_gate s,run_gate t] with
    parameter h₁ h₂ h₃ h₄ h₅
  filter_upwards [h₁,h₂,h₃,h₄,h₅] with cutoff p q r u v H
  exact join H (p H) (q H) (r H) (fun b => by cases b; exact u H; exact v H)

#print axioms repair
end
end AdaptiveTape.NativeFourier.ThinRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

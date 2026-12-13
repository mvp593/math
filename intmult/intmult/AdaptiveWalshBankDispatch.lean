/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankRoots
import AdaptiveWalshBankWidth

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint PhysicalWalsh
open WalshGeneratedPhysical Matrix GatherProgram MultiplierWorkDraft BankTask
open DigitPacking FixedCandidate FixedLayer ShortFourier.BatchWord SynchronizedLayers Filter
open SynchronizedLayers.ScheduleProgram FixedLayerTickets AdaptiveTape.MultiplierDraft
noncomputable section
set_option maxHeartbeats 400000

abbrev Clock := (v : ℕ) → Fin (addressBits v + 1) → ℕ → ℕ

def Live (f : BranchRule) (extra : ℕ) (crt : ℕ → ℕ) (clock : Clock) :=
  Runs (fun z : WalshRoot extra crt => addressBits z.width) (fun z => z.selector.val)
    (stream f) (fun z => clock z.width z.selector) (fun z => guardedArena (addressBits z.width) z.selector.val)

theorem dispatch {extra : ℕ} {crt : ℕ → ℕ} {f : BranchRule} {clock : Clock} {ok : Node → Prop}
    (p q : InterchangeProgram) (live : Live f extra crt clock)
    (occ : ∀ z : WalshRoot extra crt, PaddingHeader.extra (walshArity (addressBits z.width))
      (walshBatchWidth (addressBits z.width)) (addressBits z.width) z.selector.val ≤ 2 ^ addressBits z.width)
    (h : ∀ z : WalshRoot extra crt, Covers f ok (addressBits z.width) z.selector.val)
    (ht : ∀ᶠ v : ℕ in atTop, ∀ t j, clock v t j ≤ walshGroupedTick q 1 1 1 1 1 v) :
    ∃ tick room : ℕ → ℕ,
      (∀ dir, Nonempty (WalshGroupedRun
        (rawParameters extra crt (walshFramedClock p tick) (walshFramedRoom p room)) dir tick room)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (tick n : ℝ) ≤ sharpTime C n) ∧
      ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ n in atTop,
        (room n : ℝ) ≤ S * n * (sampleLogWidth n : ℝ) ^ (1/6 : ℝ) := by
  obtain ⟨D,hs⟩ := guardedArena_le_groupedRoom_all_selectors q 1 1 1 1 1
  obtain ⟨tick,room,task,rates⟩ := BankTask.width q WalshRoot.width WalshRoot.selector
    WalshRoot.gathered (stream f) (fun _ => rfl) occ clock (fun v t => guardedArena (addressBits v) t.val)
    (fun z => (guardedArena_walshRoot_eq_arena z).ge) live ht hs
  refine ⟨tick,room,?_,rates⟩
  intro dir
  let u := rawParameters extra crt (walshFramedClock p tick) (walshFramedRoom p room)
  let select (e : WalshInputAt u dir) : WalshRoot extra crt := ⟨dir,e⟩
  exact ⟨⟨fun e => result f (select e),task.on select,fun e _ => (root (select e) (h (select e))).2⟩⟩

#print axioms dispatch
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

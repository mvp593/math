/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexLive

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint PhysicalWalsh Space
open WalshGeneratedPhysical Matrix GatherProgram MultiplierWorkDraft BankTask BankAgenda
open DigitPacking FixedCandidate FixedLayer ShortFourier.BatchWord SynchronizedLayers Filter
open SynchronizedLayers.ScheduleProgram FixedLayerTickets AdaptiveTape.MultiplierDraft
noncomputable section
set_option maxHeartbeats 490000

def Supply := ∃ d : Budget, d.Fast ∧ d.Small ∧ ∀ k₀ : ℕ, ∃ (f : BranchRule) (ok : Node → Prop) (cmd : Cmd),
  Node.Step ok d.M d.D cmd ∧ Terminal k₀ ok ∧
  ∀ᶠ k : ℕ in atTop, ∀ σ ≤ k/2, Covers f ok k σ

theorem emit (p : InterchangeProgram) (padFrom : ℕ) (supply : Supply)
    (pad : ∀ k ≥ padFrom, ∀ a s, 1 < a+1 → s ≤ k/2 →
      PaddingHeader.extra (a+1) (walshBatchWidth k) k s ≤ 2^k) :
    let crt := crtSweepClock (crtBatchClock p)
    ∃ K, padFrom ≤ K ∧ ∀ extra ≥ K, ∃ tick room : ℕ → ℕ,
      (∀ dir, Nonempty (WalshGroupedRun
        (rawParameters extra crt (walshFramedClock p tick) (walshFramedRoom p room)) dir tick room)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (tick n : ℝ) ≤ sharpTime C n) ∧
      ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ n in atTop,
        (room n : ℝ) ≤ S * n * (sampleLogWidth n : ℝ) ^ (1/6 : ℝ) := by
  intro crt
  obtain ⟨d,fast,small,build⟩ := supply
  obtain ⟨q,ht,hs⟩ := Budget.rates fast small p
  obtain ⟨k₀,run⟩ := d.play
  obtain ⟨f,ok,cmd,step,term,all⟩ := build k₀
  obtain ⟨n,hn⟩ := eventually_atTop.mp all
  refine ⟨max padFrom (max k₀ n),le_max_left _ _,?_⟩
  intro extra he
  obtain ⟨hp,hk,hw⟩ := (max_le_iff.trans (and_congr_right fun _ => max_le_iff)).mp he
  have h (z : WalshRoot extra crt) := hn (addressBits z.width) (hw.trans (large z).1)
    z.selector.val (WalshRoot_selector_le_half z)
  have vol (z : WalshRoot extra crt) : arena (addressBits z.width) z.selector.val ≤ d.peak z.width z.selector :=
    (guardedArena_walshRoot_eq_arena z).ge.trans (Nat.le_mul_of_pos_left _ (d.hs _))
  obtain ⟨tick,room,task,bounds⟩ := BankTask.width q WalshRoot.width WalshRoot.selector
    WalshRoot.gathered (stream f) (fun _ => rfl) (WalshRoot.padding pad hp) d.price d.peak
    vol (run step term hk h) ht hs
  refine ⟨tick,room,?_,bounds⟩
  intro dir
  let u := rawParameters extra crt (walshFramedClock p tick) (walshFramedRoom p room)
  let select (e : WalshInputAt u dir) : WalshRoot extra crt := ⟨dir,e⟩
  exact ⟨⟨fun e => result f (select e),task.on select,fun e _ => (root (select e) (h (select e))).2⟩⟩

#print axioms emit
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraAgendaRows

namespace AdaptiveTape.SharedExecution.AstraWeighted.Script
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open VisitSplice VisitSplice.Root WalshGeneratedPhysical Filter PhysicalWalsh
open DigitPacking PhysicalWalsh.GatherProgram
open FixedCandidate FixedLayer ShortFourier.BatchWord SynchronizedLayers Matrix
open SynchronizedLayers.ScheduleProgram FixedLayerTickets
noncomputable section
set_option maxHeartbeats 140000
set_option maxRecDepth 4096

variable {ok : Node → Prop} {n : ℕ}
/-- Package the schedule and estimates for a single row in the form used by
`ReachedHistory`. The input bound needed for `Eligible` comes from `working`,
not from the implication inside the error field. -/
theorem Available.rows (haveScripts : Available ok) {padFrom : ℕ}
    (pad : ∀ k ≥ padFrom, ∀ a s, 1 < a+1 → s ≤ k/2 →
      PaddingHeader.extra (a+1) (walshBatchWidth k) k s ≤ 2^k) (k₀ : ℕ) :
    ∀ᶠ extra : ℕ in atTop, ∀ w : ℕ,
    widthGuard 2 (CoprimeBox.eventually_valid.choose + extra) ≤ w →
    ∀ (v : Directory w) (dir : Bool)
      (pos : Fin (directedPlan (dir,tally (addressBits w))).length)
      (x : FixedCandidate.Array w), working v x →
      ∃ d, RowSpec ok k₀ (addressBits w) (walshBits v dir pos.val pos.isLt) x d := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 haveScripts
  refine eventually_atTop.2 ⟨max (max N padFrom) k₀,?_⟩
  intro extra h w hw v dir pos x hx
  obtain ⟨he,hk⟩ := at_width hw
  obtain ⟨h',h3⟩ := max_le_iff.mp (h.trans he)
  obtain ⟨h1,h2⟩ := max_le_iff.mp h'
  have hs := walshBits_card_le_half v hk dir pos.val pos.isLt
  obtain ⟨g,hg⟩ := hN _ h1 _ hs
  exact row_of_script hg (size_of_pad pad h2 hk hs) h3 x (unpack v x hx)

#print axioms Available.rows
end
end AdaptiveTape.SharedExecution.AstraWeighted.Script
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

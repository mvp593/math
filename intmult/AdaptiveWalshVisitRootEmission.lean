/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootContract
import AdaptiveWalshVisitLinkArena
import AdaptiveWalshVisitRootBound
import AdaptiveWalshVisitMakePower
import AdaptiveWalshVisitMakeSlack

namespace AdaptiveTape.SharedExecution.VisitSplice.Root
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open PhysicalWalsh PhysicalWalsh.Pieces PhysicalWalsh.GroupedCommand
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
open AdaptiveTape.MultiplierWorkDraft DigitPacking Filter PhysicalWalsh.GatherProgram
open FixedCandidate FixedLayer ShortFourier.BatchWord SynchronizedLayers Matrix
open SynchronizedLayers.ScheduleProgram FixedLayerTickets AdaptiveTape.MultiplierDraft
noncomputable section
set_option maxHeartbeats 2000000

abbrev History {extra : ℕ} {crt : ℕ → ℕ} (z : WalshRoot extra crt) :=
  AgendaTrajectoryData (k := addressBits z.width) (σ := z.selector.val)

structure Sweep (K k₀ extra : ℕ) (crt : ℕ → ℕ) where
  ok : Node → Prop
  cmd : Cmd
  step : Node.Step ok (Node.fundedM K) (Node.fundedD K) cmd
  term : Terminal k₀ ok
  d : (z : WalshRoot extra crt) → History z
  input : ∀ z, (d z).x = WalshRoot.gathered z
  reached : ∀ (z : WalshRoot extra crt) (pos : Fin (agenda (addressBits z.width) z.selector.val).length),
    Eligible k₀ ok ⟨addressBits z.width,z.selector.val,(d z).state,pos⟩
  error : ∀ z : WalshRoot extra crt,
      let k := addressBits z.width
      let bits := walshRowBits z.2
      let out : Fin (2^k) → Record k := Odd.finish z.selector.val
        (fun j => (d z).state (agenda k z.selector.val).length j.val)
      ‖recordArray (ι := Fin (2^k)) z.2.val.payload‖ ≤ (2 : ℝ)^(13*k) →
      ‖recordArray (ι := Fin (2^k)) out - WithLp.toLp 2
        (BoxFin.flatWalsh (FlatWalshWindow.bits k bits.card 0 (by
          simpa using bits.card_le_univ)) *ᵥ
          (fun j => value k (gatherInput (gatherPerm bits) z.2.val.payload j)))‖ ≤
          1 / (2 : ℝ)^(50*k)

/-- The budget program is a time enlargement only. Neither the caller's
CRT clock nor the Walsh input family depends on that enlargement. -/
theorem emit_sweep (K : ℕ) (p : InterchangeProgram) :
    ∃ (k₀ : ℕ) (q : InterchangeProgram), ∀ {extra : ℕ} {crt : ℕ → ℕ},
      Sweep K k₀ extra crt → Nonempty (WalshPieceEmission q extra crt) := by
  obtain ⟨C,hC,ht⟩ := guarded_rate K
    NativeLiveFrame.Radices.walshVisit_rate_pow_eventually_le_exp_sharpPenalty
  obtain ⟨q,hq⟩ := guardedClock_eventually_le_groupedTick_of_rate_bound hC ht p
  obtain ⟨D,hD⟩ := guardedArena_le_groupedRoom_all_selectors q 1 1 1 1 1
  obtain ⟨k₀,build⟩ := contract_of_funded K
  refine ⟨k₀,q,?_⟩
  intro extra crt a
  obtain ⟨c,hc,ha,hr⟩ := build (fun z : WalshRoot extra crt => addressBits z.width)
    (fun z => z.selector.val) WalshRoot.gathered a.step a.term a.d a.input a.reached
  refine ⟨⟨c,1,1,1,1,1,1,D,(fun v t => guardedClock K (addressBits v) t.val),
    (fun v t => guardedArena (addressBits v) t.val),fun z j => (hc z j).le,
    fun z => ((ha z).trans (guardedArena_walshRoot_eq_arena z).symm).le,?_,hD,?_⟩⟩
  · simpa only [one_mul] using hq
  · intro z; dsimp only; rw [hr z]; exact a.error z

#print axioms emit_sweep
end
end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

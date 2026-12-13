/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveMultiplierWorkDraft
import AdaptiveWalshFlexSupply
import AdaptiveInterchangeWorkDraft
import AdaptiveWalshVisitRootEmission

namespace AdaptiveTape.MultiplierWorkDraft

set_option maxHeartbeats 8000000
set_option maxRecDepth 3500

open Filter Asymptotics
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open FixedCandidate FixedLayer FixedPoint DigitPacking ShortFourier.BatchWord Space SynchronizedLayers
open AdaptiveTape.MultiplierDraft
open private RowTaskAt.effective WalshGroupedRun.rowTask from AdaptiveMultiplierWorkDraft

section WalshDispatch

open PhysicalWalsh PhysicalWalsh.GatherProgram Matrix SynchronizedLayers.ScheduleProgram FixedLayerTickets
open PhysicalWalsh.PaddingHeader

open SharedExecution.VisitSplice.Root in
private theorem emittedWalshGrouped_of_sweeps (p : InterchangeProgram) (padFrom : ℕ)
    (live : ∃ K, ∀ k₀, ∀ᶠ extra : ℕ in atTop,
      Nonempty (Sweep K k₀ extra (crtSweepClock (crtBatchClock p))))
    (pad : ∀ k ≥ padFrom, ∀ a s, 1 < a+1 → s ≤ k/2 →
      PhysicalWalsh.PaddingHeader.extra (a+1) (walshBatchWidth k) k s ≤ 2^k) :
    let crt := crtSweepClock (crtBatchClock p)
    ∃ K, padFrom ≤ K ∧ ∀ extra ≥ K, ∃ tick room : ℕ → ℕ,
      (∀ dir, Nonempty (WalshGroupedRun
        (rawParameters extra crt (walshFramedClock p tick) (walshFramedRoom p room)) dir tick room)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (tick n : ℝ) ≤ sharpTime C n) ∧
      ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ n in atTop,
        (room n : ℝ) ≤ S * n * (sampleLogWidth n : ℝ) ^ (1/6 : ℝ) := by
  intro crt
  obtain ⟨K,h⟩ := live
  obtain ⟨k₀,q,hq⟩ := emit_sweep K p
  obtain ⟨b,hb⟩ := eventually_atTop.mp (h k₀)
  refine ⟨max padFrom b, le_max_left _ _, fun extra large => ?_⟩
  obtain ⟨s⟩ := hb extra ((le_max_right _ _).trans large)
  obtain ⟨em⟩ := hq s
  have occ := WalshRoot.padding (crt := crt) pad ((le_max_left _ _).trans large)
  obtain ⟨tick,room,task,rates⟩ := emittedWalshGroupedTask_widthBudget q
    WalshRoot.width WalshRoot.selector WalshRoot.gathered occ em.contract
    em.padC em.padDeg em.repairC em.repairDeg em.stackPow em.K_c em.K_a
    em.clockAt em.arena em.hc em.ha em.hclock em.harena
  refine ⟨tick,room,?_,rates⟩
  intro dir
  let u := rawParameters extra crt (walshFramedClock p tick) (walshFramedRoom p room)
  let root (e : WalshInputAt u dir) : WalshRoot extra crt := ⟨dir,e⟩
  exact ⟨⟨fun e => em.contract.result (root e),task.on root,fun e => em.error (root e)⟩⟩

#print axioms emittedWalshGrouped_of_sweeps

open SharedExecution.VisitSplice.Root in
private theorem emittedWalshGrouped_of_routes (p : InterchangeProgram) (padFrom : ℕ)
    (live : Nonempty Routes)
    (pad : ∀ k ≥ padFrom, ∀ a s, 1 < a+1 → s ≤ k/2 →
      PhysicalWalsh.PaddingHeader.extra (a+1) (walshBatchWidth k) k s ≤ 2^k) :
    let crt := crtSweepClock (crtBatchClock p)
    ∃ K, padFrom ≤ K ∧ ∀ extra ≥ K, ∃ tick room : ℕ → ℕ,
      (∀ dir, Nonempty (WalshGroupedRun
        (rawParameters extra crt (walshFramedClock p tick) (walshFramedRoom p room)) dir tick room)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (tick n : ℝ) ≤ sharpTime C n) ∧
      ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ n in atTop,
        (room n : ℝ) ≤ S * n * (sampleLogWidth n : ℝ) ^ (1/6 : ℝ) := by
  obtain ⟨r⟩ := live
  obtain ⟨K,build⟩ := r.rows pad
  refine emittedWalshGrouped_of_sweeps p padFrom ⟨K,?_⟩ pad
  intro k₀
  obtain ⟨ok,cmd,step,term,rows⟩ := build k₀
  apply rows.mono
  intro extra row
  let crt := crtSweepClock (crtBatchClock p)
  let q := rawParameters extra crt (fun _ => 0) (fun _ => 0)
  have pick (z : WalshRoot extra crt) : ∃ d : History z,
      SharedExecution.AstraWeighted.Script.RowSpec ok k₀ (addressBits z.width)
        (walshRowBits z.2) z.2.val.payload d :=
    row z.width z.2.val.instanceIndex.property (q.directory z.2.val.instanceIndex)
      z.1 z.2.val.position z.2.val.payload z.2.val.inRange
  choose d hd using pick
  exact ⟨⟨ok,cmd,step,term,d,fun z => (hd z).1,fun z => (hd z).2.1,fun z _ => (hd z).2.2⟩⟩

#print axioms emittedWalshGrouped_of_routes

/-- Emit the grouped arithmetic on the actual gathered packet. The
generated geometry uses the width-dependent radix and batch width. -/
theorem emittedWalshGrouped (p : InterchangeProgram) (padFrom : ℕ)
    (pad : ∀ k ≥ padFrom, ∀ a s, 1 < a+1 → s ≤ k/2 →
      PhysicalWalsh.PaddingHeader.extra (a+1) (walshBatchWidth k) k s ≤ 2^k) :
    let crt := crtSweepClock (crtBatchClock p)
    ∃ K, padFrom ≤ K ∧ ∀ extra ≥ K, ∃ tick room : ℕ → ℕ,
      (∀ dir, Nonempty (WalshGroupedRun
        (rawParameters extra crt (walshFramedClock p tick) (walshFramedRoom p room)) dir tick room)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (tick n : ℝ) ≤ sharpTime C n) ∧
      ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ n in atTop,
        (room n : ℝ) ≤ S * n * (sampleLogWidth n : ℝ) ^ (1/6 : ℝ) := by
  exact SharedExecution.VisitSplice.Root.Flex.emit p padFrom
    (SharedExecution.VisitSplice.Root.Flex.generatedSupply p) pad

/-- The padding guard and the native position command are discharged here.
The grouped arithmetic emits a rounded record rather than plan syntax. -/
private theorem emittedWalshRows (p : InterchangeProgram) :
    let crt := crtSweepClock (crtBatchClock p)
    ∃ K : ℕ, ∀ extra ≥ K, ∃ tick room : ℕ → ℕ,
      (∀ dir, RowTaskAt (rawParameters extra crt tick room) dir .walsh) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (tick n : ℝ) ≤ sharpTime C n) ∧
      ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ n in atTop,
        (rawArena room n : ℝ) ≤ S * n * (sampleLogWidth n : ℝ) ^ (1/6 : ℝ) := by
  intro crt
  obtain ⟨padFrom, pad⟩ := eventually_atTop.mp (walshBatchWidth_pow_fits 1)
  have padding (k : ℕ) (hk : max padFrom 2 ≤ k) (a s : ℕ) (ha : 1 < a+1) (hs : s ≤ k/2) :
      PhysicalWalsh.PaddingHeader.extra (a+1) (walshBatchWidth k) k s ≤ 2^k := by
    have hk₂ : 2 ≤ k := (le_max_right ..).trans hk
    have budget := pad k ((le_max_left ..).trans hk)
    rw [pow_one] at budget
    apply Pieces.extra_le_of_budget ha (walshBatchWidth_pos k) (by omega)
      (hs.trans (Nat.div_le_self ..))
    exact (Nat.mul_le_mul_right _ (Nat.le_succ (Nat.log 2 k))).trans (budget.trans (by omega))
  obtain ⟨K, _, grouped⟩ := emittedWalshGrouped p (max padFrom 2) padding
  refine ⟨K, fun extra h => ?_⟩
  obtain ⟨tick, room, run, ⟨C, hC, htime⟩, S, hS, hspace⟩ := grouped extra h
  exact ⟨walshFramedClock p tick, walshFramedRoom p room,
    fun dir => Nonempty.elim (run dir) (WalshGroupedRun.rowTask p dir),
    walshFramedClock_sharp p tick hC htime, walshFramedRoom_space p room hS hspace⟩

end WalshDispatch

/-- Install both directions of the emitted Walsh row in the shared dispatcher. -/
private theorem routedWalshPasses (p : InterchangeProgram) :
    let crt := crtSweepClock (crtBatchClock p)
    let room := permutationArena p
    let perm := fourierRowClock (fourierBatchClock p) room
    ∃ K : ℕ, ∀ extra ≥ K, ∃ row room' : ℕ → ℕ,
      (∀ n, perm n ≤ row n) ∧ (∀ n, room n ≤ room' n) ∧
      (∀ dir, RowTaskAt (rawParameters extra crt row room') dir .walsh) ∧
      RawRates (rawParameters extra crt row room') := by
  intro crt room perm
  obtain ⟨K, rows⟩ := emittedWalshRows p
  refine ⟨K, fun extra large => ?_⟩
  obtain ⟨tick, localRoom, walsh, ⟨C, hC, htime⟩, S, hS, hspace⟩ := rows extra large
  let row n := max (perm n) (tick n)
  let room' n := max (room n) (localRoom n)
  refine ⟨row, room', (fun _ => le_max_left ..), (fun _ => le_max_left ..), ?_,
    combinedRawRates p extra tick localRoom hC hS htime hspace⟩
  intro dir
  exact widenRow extra crt tick row localRoom room' (fun _ => le_max_right ..)
    (fun _ => le_max_right ..) dir .walsh (walsh dir)

/-! ## Section 6. Join the actual transports and release the machine -/

private theorem installCRT (p : RawParameters) (pass : ∀ inv, CRTDirectionTask p inv) :
    RawCRT p := by
  let X (_ : Unit) := CRTInput p
  exact ⟨EffectiveBoundedTask.Family.joint ((pass false).on (fun z : Sigma X => z.2)),
    EffectiveBoundedTask.Family.joint ((pass true).on (fun z : Sigma X => z.2))⟩

private theorem widenCRT (extra : ℕ) (crt perm row room room' : ℕ → ℕ)
    (hs : ∀ n, room n ≤ room' n)
    (h : ∀ inv, CRTDirectionTask (rawParameters extra crt perm room) inv) :
    ∀ inv, CRTDirectionTask (rawParameters extra crt row room') inv := by
  intro inv
  exact (h inv).mono (fun _ => le_rfl)
    (fun z => Nat.add_le_add_right (Nat.add_le_add_right (hs z.1.val.width) _) _)

theorem adaptiveMultiplier_sharp : SharpWorstCaseSpec := by
  obtain ⟨interchange⟩ := sharpInterchangeProgram
  obtain ⟨cut, walsh⟩ := routedWalshPasses interchange
  obtain ⟨extra, large, crtRuns, permRows⟩ := routedPermutationPasses interchange cut
  let crt := crtSweepClock (crtBatchClock interchange)
  let room := permutationArena interchange
  let perm := fourierRowClock (fourierBatchClock interchange) room
  obtain ⟨row, room', hperm, hroom, walshRows, rates⟩ :=
    walsh extra large
  let p := rawParameters extra crt row room'
  have routes : RawCRT p := installCRT p (widenCRT extra crt perm row room room' hroom crtRuns)
  have rows : RawRowDispatch p :=
    ⟨fun dir => RowTaskAt.effective (widenRow extra crt perm row room room' hperm hroom dir .permutation (permRows dir)),
      fun dir => RowTaskAt.effective (walshRows dir)⟩
  obtain ⟨scan⟩ := reconstructionScan
  exact adaptiveMultiplier_sharp_of_signed_draft p routes rows rates scan

theorem adaptiveMultiplier_pinned_comparator : UniformWorstCaseSpec :=
  adaptiveMultiplier_sharp.to_uniformWorstCase

#print axioms adaptiveMultiplier_sharp
#print axioms adaptiveMultiplier_pinned_comparator

end AdaptiveTape.MultiplierWorkDraft
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

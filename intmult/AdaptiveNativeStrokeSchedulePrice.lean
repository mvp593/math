/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeSchedule
import AdaptiveNativeAstraTariffProgram
namespace AdaptiveTape.NativeSite.AstraMint.StrokeSchedule
open NativeSite.AstraMint
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeFourier InterchangeFrameExec
open NativeAstraChart.Slab AstraPivot.Physical
open OAI.Computability.NearSquareRoot.AdaptiveTape
open Interchange
open AstraPivot
open Interchange.StageScript StageScript Compiles
open NativeLedger
open AdaptiveTape.NativeSite.AstraMint.ReadyMint
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
section ReadyMint
variable {cutoff parameter : ℕ} {H : Ready cutoff parameter}
local instance primeInst (parameter : ℕ) (i : WidePacket cutoff) : Fact (Batch.modulus parameter i).Prime := ⟨(modulus_spec parameter i).1⟩

private theorem castThetaBy {s n z p m : ℕ} (parameter w : ℕ)
    (hp : p = framePrime parameter w) (hm : m = frameArity parameter w)
    (h : s * n ≤ 2 * adaptiveNativeCallFactor p m * z) :
    (s : ℝ) * (n : ℝ) ≤ frameTheta parameter w * (z : ℝ) := by
  rw [frameTheta_eq, ← hp, ← hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _))
  exact_mod_cast h

/-- Per-stroke real-valued count for the replacement schedule, the analogue
of `pinCount` with `Pin.schedule` replaced by `scheduleBy emitBy`. -/
theorem scheduleBy_count (i : WidePacket cutoff) (n : ℕ)
    {E' : Type} [AddCommGroup E'] [Module (ZMod ((score H).p i)) E']
    (f : ℕ) (a : E' →+ E') (b : Fin ((score H).b i).m → E' →+ E')
    (emitBy : AstraPivot.Op ((score H).p i) (Physical.k parameter i) ((score H).b i).m →
      List (AstraPivot.Gate ((score H).p i) (Physical.k parameter i) (2 ^ f) ((score H).b i).m))
    (hcap : ∀ u, (AstraPivot.Gate.trace (emitBy u)).length ≤
      AstraPivot.Compiles.cap ((score H).p i) (Physical.k parameter i) * AstraPivot.quote u)
    (hc : n ≤ 2 * (scheduleBy emitBy
      (AstraPivot.plan ((score H).p i) (Physical.k parameter i) a b)).length) :
    (((score H).b i).stages : ℝ) * (n : ℝ) ≤
      frameTheta parameter i.val.n * (N H.clock.radices i : ℝ) := by
  have hp : (score H).p i = framePrime parameter i.val.n := modulus_eq parameter i
  have hk : k parameter i =
      adaptiveLabelRadixExponent ((score H).p i) ((score H).b i).m := by
    rw [hp]; rfl
  have he : N H.clock.radices i =
      Fintype.card (AstraPivot.Lbl ((score H).p i) (Physical.k parameter i)) := labels_eq H i
  apply castThetaBy parameter i.val.n hp
    (show ((score H).b i).m = frameArity parameter i.val.n from rfl)
  rw [he]
  exact (Nat.mul_le_mul_left _ hc).trans
    (twice_scheduleBy ((score H).b i) hk f emitBy hcap a b)

/-- Tariff from the replacement-schedule hypothesis, the analogue of
`pinTariff`: the *exact bound needed* in place of `Pin.schedule` is
`hc : ∀ u, (t u).length ≤ 2 * (scheduleBy (emitBy u) (plan …)).length`
together with the letterwise cap `hcap`. -/
theorem scheduleByTariff (t : Score.Stroke (score H) → List InterchangeROMBinary.Packet)
    (thin : ∀ u q, q ∈ t u → ∃ a : Demand (H.clock.radices.job u.i),
      a.child (job_slack H.clock.radices u.i) = q)
    (E' : Score.Stroke (score H) → Type) [∀ u, AddCommGroup (E' u)]
    [∀ u, Module (ZMod ((score H).p u.i)) (E' u)]
    (f : Score.Stroke (score H) → ℕ) (a : ∀ u, E' u →+ E' u)
    (b : ∀ u, Fin ((score H).b u.i).m → E' u →+ E' u)
    (emitBy : ∀ u, AstraPivot.Op ((score H).p u.i) (Physical.k parameter u.i) ((score H).b u.i).m →
      List (AstraPivot.Gate ((score H).p u.i) (Physical.k parameter u.i) (2 ^ f u) ((score H).b u.i).m))
    (hcap : ∀ u v, (AstraPivot.Gate.trace (emitBy u v)).length ≤
      AstraPivot.Compiles.cap ((score H).p u.i) (Physical.k parameter u.i) * AstraPivot.quote v)
    (hc : ∀ u, (t u).length ≤ 2 * (scheduleBy (emitBy u)
      (AstraPivot.plan ((score H).p u.i) (Physical.k parameter u.i) (a u) (b u))).length) :
    (score H).Tariff parameter t :=
  Score.demandTariff H.clock.radices t thin
    (fun u => scheduleBy_count u.i _ (f u) (a u) (b u) (emitBy u) (hcap u) (hc u))

/-- **Exact replacement for `ReadyMint.programTariff`.**  Same conclusion
`(score H).Tariff parameter (fun u => paidCalls u.i (ps u))`, with the
`Pin.schedule` hypothesis of `programTariff` replaced by the capped
replacement-schedule bound `hc` on `paidLetters`. -/
theorem programTariffBy (ps : Score.Stroke (score H) → List (NativeAstraChart.Slab.Wing.Group.Program H))
    (E' : Score.Stroke (score H) → Type) [∀ u, AddCommGroup (E' u)]
    [∀ u, Module (ZMod ((score H).p u.i)) (E' u)]
    (f : Score.Stroke (score H) → ℕ) (a : ∀ u, E' u →+ E' u)
    (b : ∀ u, Fin ((score H).b u.i).m → E' u →+ E' u)
    (emitBy : ∀ u, AstraPivot.Op ((score H).p u.i) (Physical.k parameter u.i) ((score H).b u.i).m →
      List (AstraPivot.Gate ((score H).p u.i) (Physical.k parameter u.i) (2 ^ f u) ((score H).b u.i).m))
    (hcap : ∀ u v, (AstraPivot.Gate.trace (emitBy u v)).length ≤
      AstraPivot.Compiles.cap ((score H).p u.i) (Physical.k parameter u.i) * AstraPivot.quote v)
    (hc : ∀ u, (paidLetters u.i (ps u)).length ≤ 2 * (scheduleBy (emitBy u)
      (AstraPivot.plan ((score H).p u.i) (Physical.k parameter u.i) (a u) (b u))).length) :
    (score H).Tariff parameter (fun u => paidCalls u.i (ps u)) := by
  refine scheduleByTariff _ ?_ E' f a b emitBy hcap
    (fun u => (paidCount u.i (ps u)).trans_le (hc u))
  intro u q hq
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hq
  obtain ⟨x, _, hx⟩ := List.mem_map.mp hp
  exact ⟨x, hx⟩

end ReadyMint

#print axioms scheduleBy_count
#print axioms scheduleByTariff
#print axioms programTariffBy
end
end AdaptiveTape.NativeSite.AstraMint.StrokeSchedule
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

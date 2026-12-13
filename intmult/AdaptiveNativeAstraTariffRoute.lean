/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTariffDemand
import AdaptiveNativeAstraTariffPin
import AdaptiveNativeAstraPivotPhysical
import AdaptiveNativeAstraMintBeat

/-! The per-stroke reserve estimate for the longer mixed-axis schedule of
`AstraPivot.Pin`. This version does not require a single `Plates` object
or a separate size estimate for every partial schedule. -/
namespace AdaptiveTape.NativeSite.AstraMint.ReadyMint
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptiveTape
open NativeLiveFrame NativeFourier InterchangeFrameExec NativeLedger
open NativeAstraChart.Slab AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter)
local instance prime (parameter : ℕ) (i : WidePacket cutoff) : Fact (Batch.modulus parameter i).Prime :=
  ⟨(modulus_spec parameter i).1⟩

private theorem castTheta {s n z p m : ℕ} (parameter w : ℕ)
    (hp : p = framePrime parameter w) (hm : m = frameArity parameter w)
    (h : s*n ≤ 2 * adaptiveNativeCallFactor p m * z) :
    (s:ℝ) * (n:ℝ) ≤ frameTheta parameter w * (z:ℝ) := by
  rw [frameTheta_eq,← hp,← hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _))
  exact_mod_cast h

theorem pinCount (i : WidePacket cutoff) (n : ℕ)
    {E : Type} [AddCommGroup E] [Module (ZMod ((score H).p i)) E]
    (f : ℕ) (a : E →+ E) (b : Fin ((score H).b i).m → E →+ E)
    (hc : n ≤ 2 * (AstraPivot.Pin.schedule (modulus_spec parameter i).2 f
      (AstraPivot.plan ((score H).p i) (k parameter i) a b)).length) :
    (((score H).b i).stages : ℝ) * (n:ℝ) ≤ frameTheta parameter i.val.n * (N H.clock.radices i:ℝ) := by
  have hp : (score H).p i = framePrime parameter i.val.n := modulus_eq parameter i
  have hk : k parameter i = adaptiveLabelRadixExponent ((score H).p i) ((score H).b i).m := by
    rw [hp]; rfl
  have he : N H.clock.radices i = Fintype.card (AstraPivot.Lbl ((score H).p i) (k parameter i)) :=
    labels_eq H i
  apply castTheta parameter i.val.n hp (show ((score H).b i).m = frameArity parameter i.val.n from rfl)
  rw [he]
  exact (Nat.mul_le_mul_left _ hc).trans
    (twice_schedule (p := (score H).p i) ((score H).b i) (modulus_spec parameter i).2 hk f a b)

theorem pinTariff (t : Score.Stroke (score H) → List Packet)
    (thin : ∀ u q, q ∈ t u → ∃ a : Demand (H.clock.radices.job u.i),
      a.child (job_slack H.clock.radices u.i) = q)
    (E : Score.Stroke (score H) → Type) [∀ u, AddCommGroup (E u)]
    [∀ u, Module (ZMod ((score H).p u.i)) (E u)]
    (f : Score.Stroke (score H) → ℕ) (a : ∀ u, E u →+ E u)
    (b : ∀ u, Fin ((score H).b u.i).m → E u →+ E u)
    (hc : ∀ u, (t u).length ≤ 2 * (AstraPivot.Pin.schedule (modulus_spec parameter u.i).2 (f u)
      (AstraPivot.plan ((score H).p u.i) (k parameter u.i) (a u) (b u))).length) :
    (score H).Tariff parameter t :=
  Score.demandTariff H.clock.radices t thin (fun u => pinCount H u.i _ (f u) (a u) (b u) (hc u))

#print axioms pinCount
#print axioms pinTariff
end
end AdaptiveTape.NativeSite.AstraMint.ReadyMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

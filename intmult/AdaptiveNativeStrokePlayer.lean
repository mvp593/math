/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeSeries
import AdaptiveNativeStrokeReplayPrice
import AdaptiveNativePhysicalScore

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint ReadyMint StrokeSchedule Filter
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter)
attribute [local instance] Slice.prime

/-- One actual series on the stroke tickets and the original register
bank. Intermediate states, source selections and recursive answers are
not input fields. Only the number of paid slots is compared to the plan. -/
def Player (e : ℕ) : Prop :=
  ∃ (n : Here H → ℕ) (a : ∀ u : Here H, Fiber H u.i →+ Fiber H u.i)
    (b : ∀ u : Here H, Fin (m (Jb H u.i)) → Fiber H u.i →+ Fiber H u.i),
    Series H (fun u : Here H => u.i) e (fun u => (u.tickets,u.initial)) Score.Stroke.final n ∧
    ∀ u, n u ≤ 2 * (scheduleBy (explicit H u.i) (stage H u.i (a u) (b u))).length

theorem Player.plays {e : ℕ} (h : Player H e) : NativeFourier.Plays H e := by
  obtain ⟨n,a,b,⟨ps,run,count⟩,bound⟩ := h
  letI : ∀ u : Here H, Module (ZMod ((score H).p u.i)) (Fiber H u.i) := fun u =>
    inferInstanceAs (Module (ZMod (Mod (parameter := parameter) u.i)) (Fiber H u.i))
  exact ⟨_,run,programTariffBy (H := H) ps (fun u => Fiber H u.i)
    (fun u => f (Jb H u.i)) a b (fun u => explicit H u.i) (fun u => explicit_cap H u.i)
    (fun u => (count u).trans_le (bound u))⟩

def Players := ∃ e, ∀ᶠ parameter : ℕ in atTop, ∀ᶠ cutoff : ℕ in atTop,
  ∀ H : Ready cutoff parameter, Player H e

theorem Players.stages (p : Players) : NativeFourier.Stages := by
  obtain ⟨e,he⟩ := p
  refine ⟨e,?_⟩
  filter_upwards [he] with parameter hp
  filter_upwards [hp] with cutoff hc H
  exact Player.plays H (hc H)

#print axioms Player.plays
#print axioms Players.stages
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

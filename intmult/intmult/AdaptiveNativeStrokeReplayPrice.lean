/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeReplayCost
import AdaptiveNativeStrokeSchedulePrice

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk AstraPivot.Physical NativeSite.AstraMint
open StrokeSchedule ReadyMint
noncomputable section
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter)
attribute [local instance] Slice.prime

variable (i : WidePacket cutoff) (a : Fiber H i →+ Fiber H i)
    (b : Fin (m (Jb H i)) → Fiber H i →+ Fiber H i)
    (h : Bool → Handler H i (Fiber H i)) (x : Bool → Lab parameter i → Cell H i)

def doublePass := passes H i (h false) (stage H i a b) (x false) ++
  passes H i (h true) (stage H i a b) (x true)

theorem doublePaid : (paidLetters i (doublePass H i a b h x)).length =
    2 * (scheduleBy (explicit H i) (stage H i a b)).length := by
  have add (l r : List (Program H)) : paidLetters i (l ++ r) = paidLetters i l ++ paidLetters i r :=
    List.flatMap_append
  rw [doublePass,add,List.length_append,passes_paid,passes_paid,two_mul]

abbrev Here := Score.Stroke (score H)

/-- A single physical tariff covers both actual replay logs, with variable
handlers and starting registers. No bound on their lengths is assumed. -/
theorem replayTariff (a : ∀ u : Here H, Fiber H u.i →+ Fiber H u.i)
    (b : ∀ u : Here H, Fin (m (Jb H u.i)) → Fiber H u.i →+ Fiber H u.i)
    (h : ∀ u : Here H, Bool → Handler H u.i (Fiber H u.i))
    (x : ∀ u : Here H, Bool → Lab parameter u.i → Cell H u.i) :
    (score H).Tariff parameter (fun u => paidCalls u.i (doublePass H u.i (a u) (b u) (h u) (x u))) :=
  letI : ∀ u : Here H, Module (ZMod ((score H).p u.i)) (Fiber H u.i) := fun u =>
    inferInstanceAs (Module (ZMod (Mod (parameter := parameter) u.i)) (Fiber H u.i))
  programTariffBy (H := H) (fun u => doublePass H u.i (a u) (b u) (h u) (x u))
    (fun u => Fiber H u.i) (fun u => f (Jb H u.i)) a b (fun u => explicit H u.i)
    (fun u => explicit_cap H u.i) (fun u => (doublePaid H u.i (a u) (b u) (h u) (x u)).le)

#print axioms doublePaid
#print axioms replayTariff
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

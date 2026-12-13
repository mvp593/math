/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTariffRoute
import AdaptiveNativeAstraChartPaid

/-! Price the concatenated actual `paid_script` requests when the ordered
mixed row scripts come from the two physical copies of the pin schedule.
The total may exceed the single-object `Plates` length bound. -/
namespace AdaptiveTape.NativeSite.AstraMint.ReadyMint
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeFourier InterchangeFrameExec
open NativeAstraChart.Slab Wing.Group AstraPivot.Physical
noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} {H : Ready cutoff parameter}

abbrev paidLetters (i : WidePacket cutoff) (ps : List (Program H)) :=
  ps.flatMap (fun p => (p.rows i).flatMap (fun d => d.ops))

abbrev paidCalls (i : WidePacket cutoff) (ps : List (Program H)) :=
  ps.flatMap (fun p => p.plates.calls i)

theorem paidCount (i : WidePacket cutoff) (ps : List (Program H)) :
    (paidCalls i ps).length = (paidLetters i ps).length := by
  unfold paidCalls paidLetters
  rw [List.length_flatMap,List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [p.size,List.length_flatMap]

variable (H)

theorem programTariff (ps : Score.Stroke (score H) → List (Program H))
    (E : Score.Stroke (score H) → Type) [∀ u, AddCommGroup (E u)]
    [∀ u, Module (ZMod ((score H).p u.i)) (E u)]
    (f : Score.Stroke (score H) → ℕ) (a : ∀ u, E u →+ E u)
    (b : ∀ u, Fin ((score H).b u.i).m → E u →+ E u)
    (hc : ∀ u, (paidLetters u.i (ps u)).length ≤ 2 *
      (AstraPivot.Pin.schedule (p := (score H).p u.i) (modulus_spec parameter u.i).2 (f u)
        (AstraPivot.plan ((score H).p u.i) (k parameter u.i) (a u) (b u))).length) :
    (score H).Tariff parameter (fun u => paidCalls u.i (ps u)) := by
  refine pinTariff H _ ?_ E f a b (fun u => (paidCount u.i (ps u)).trans_le (hc u))
  intro u q hq
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hq
  obtain ⟨x,_,hx⟩ := List.mem_map.mp hp
  exact ⟨x,hx⟩

#print axioms paidCount
#print axioms programTariff
end
end AdaptiveTape.NativeSite.AstraMint.ReadyMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

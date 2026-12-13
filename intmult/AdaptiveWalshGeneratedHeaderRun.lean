/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRealPacket

/-! # Execute the generated paired-check bank while carrying its packet header -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshContext
open OAI.Computability.NearSquareRoot.FixedPoint
open TapeDeck

/-- Initialized runtime state: the genuine conversion header, generated payload
rectangle, and its live tallies. -/
abbrev WalshHeaderPayload := WalshMomentPacketHeader × WalshGeneratedPayload

def walshHeaderPayloadAt {a W k : ℕ} (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) : WalshHeaderPayload :=
  ((WalshMomentPacket a W).header s,
    walshGeneratedPayloadAt (a := a) (W := W) s pos width x)

def walshHeaderPayloadResult {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (p : WalshHeaderPayload) : WalshMomentPacketHeader × List (List Dusk.Pair) :=
  (p.1, walshGeneratedPayloadOutput k sign p.2)

/-- Run the bounded generated payload bank with the genuine header parked as a
spectator. The bounded-task input and output encodings include that header, so
its storage/work is charged by the standard product lift. -/
theorem walshGeneratedHeaderPayloadBank_bounded (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) :
    ∃ (t : Tally × Tally → ℕ) (C e : ℕ),
      Dom size t ∧
      BoundedTask
        (fun p : WalshHeaderPayload =>
          (send p.1).count + (walshGeneratedScheduleTime t p.2 + (walshPayloadTransposeWork p.2.1 +
            walshPayloadBankRunWork k C e sign (p.2.1, walshRuntimeSchedule p.2.2))))
        (fun p => max (walshGeneratedScheduleSpace t p.2)
          (max (((send p.2.1.val).count + walshPayloadTransposeWork p.2.1) +
              (send (walshRuntimeSchedule p.2.2)).count)
            (size (walshPayloadBankSetup (p.2.1, walshRuntimeSchedule p.2.2)) +
              walshPayloadBankRunWork k C e sign (p.2.1, walshRuntimeSchedule p.2.2))) +
          (send p.1).count)
        (fun p => send (p.1, p.2.1.val, p.2.2))
        (fun p => send (walshHeaderPayloadResult sign p)) := by
  obtain ⟨t,C,e,ht,run⟩ := walshGeneratedPayloadBank_bounded k sign
  have lifted := run.on (fun p : WalshHeaderPayload => p.2)
  have carried := lifted.right (fun p : WalshHeaderPayload => send p.1)
  refine ⟨t,C,e,ht,?_⟩
  exact carried.conform (fun _ => rfl) (fun _ => rfl)
    (fun p => (send_prod (p.1, (p.2.1.val, p.2.2))).symm)
    (fun p => (send_prod (p.1, walshGeneratedPayloadOutput k sign p.2)).symm)

/-- The carried bank's output body is the body of the exact check-row packet,
not an ideal/plain moment packet. The returned header is literally the packet
conversion header. -/
theorem walshGeneratedHeaderPayloadBank_at {a W k : ℕ} (s : Shape)
    (pos : 0 < s.level) (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (hdenR : ∀ (i : Fin (walshRepairChecks k)) (c : Fin (walshMomentLaneLength a W s)),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBank width x c)
        (walshScaledScale k i.val) i.val).2.2)
    (hfitR : ∀ (i : Fin (walshRepairChecks k)) (c : Fin (walshMomentLaneLength a W s)),
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBank width x c)
        (walshScaledScale k i.val) i.val).2.2)
    (hdenI : ∀ (i : Fin (walshRepairChecks k)) (c : Fin (walshMomentLaneLength a W s)),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBankIm width x c)
        (walshScaledScale k i.val) i.val).2.2)
    (hfitI : ∀ (i : Fin (walshRepairChecks k)) (c : Fin (walshMomentLaneLength a W s)),
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBankIm width x c)
        (walshScaledScale k i.val) i.val).2.2) :
    walshHeaderPayloadResult sign (walshHeaderPayloadAt (a := a) (W := W) s pos width x) =
      packet (WalshMomentPacket a W) s (fun i : Fin (walshRepairChecks k) =>
        walshPairedRowField a W s width x sign (walshScaledScale k i.val) i.val) := by
  apply Prod.ext
  · rfl
  · exact (walshRealPacket_body s pos width x sign hdenR hfitR hdenI hfitI).symm

#print axioms walshGeneratedHeaderPayloadBank_bounded
#print axioms walshGeneratedHeaderPayloadBank_at

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

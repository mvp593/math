/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPairedCheckBankDyn
import AdaptiveWalshGeneratedPayloadChecks
import AdaptiveWalshPairedEmission

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshContext
open private packedBank from AdaptiveWalshMomentSweep
open private markSlice from AdaptiveWalshMomentFold

/-- The generated paired marks are exactly the body's marks in a genuine repair-check
packet, with the packet's actual check-indexed reassembled fields. -/
theorem walshRealPacket_body {a W k : ℕ} (s : Shape)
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
    (packet (WalshMomentPacket a W) s
      (fun i : Fin (walshRepairChecks k) =>
        walshPairedRowField a W s width x sign (walshScaledScale k i.val) i.val)).2 =
      (walshGeneratedPayloadOutput k sign
        (walshGeneratedPayloadAt (a := a) (W := W) s pos width x)) := by
  rw [walshMomentPacket_bank s pos width
    (fun i : Fin (walshRepairChecks k) =>
      walshPairedRowField a W s width x sign (walshScaledScale k i.val) i.val)]
  rw [walshGeneratedPayloadOutput_at s pos width x sign,
    ← walshPreparedBankOut_eq_checkBank a W width x sign,
    walshPreparedBankOut_marks a W s width x sign hdenR hfitR hdenI hfitI]
  unfold packedBank markSlice walshPairedRowMarks
  exact congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun c =>
    walshPairedRowField_mark a W s width x sign (walshScaledScale k i.val) i.val c))

#print axioms walshRealPacket_body

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

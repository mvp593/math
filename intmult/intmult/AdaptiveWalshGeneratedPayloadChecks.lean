/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshGeneratedPayloadBank

/-! # Exact check order from the generated schedule on the packet's own payload -/
namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshContext
open TapeDeck
open private walshPackedRowWidth from AdaptiveWalshTapeRepairRows

def walshGeneratedPayloadAt {a W k : ℕ} (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s) :
    WalshGeneratedPayload :=
  (walshPayloadRectAt (a := a) (W := W) s pos width x,
    (tally (walshPackedRowWidth k), tally (walshRepairChecks k)))

theorem walshGeneratedPayloadOutput_at {a W k : ℕ} (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) :
    walshGeneratedPayloadOutput k sign (walshGeneratedPayloadAt (a := a) (W := W) s pos width x) =
      walshPairCheckBank a W width x sign := by
  unfold walshGeneratedPayloadOutput walshGeneratedPayloadAt
  dsimp only
  rw [walshPayloadBankSetup_at]
  exact walshPreparedBankOut_eq_checkBank a W width x sign

#print axioms walshGeneratedPayloadOutput_at
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

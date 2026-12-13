/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFitActual

/-! The exact four paired-row guards under the genuine reached root norm. -/
namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.IntegerMultiplication.Code

/-- At a reached shape, the genuine `2^(17k)` root node norm and the explicit
selector cutoff imply both legs' fit and denominator guards for every actual
repair degree and address ordinal. -/
theorem walshPairCheckGuards_of_reachedNorm {a W k : ℕ} {s : Shape}
    (hw : 0 < W) (hpos : 0 < s.level) (hd : W^s.level ∣ s.pref)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (hclog : 256 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2:ℝ)^(17*k)) :
    ∀ i : Fin (walshRepairChecks k), ∀ c : Fin (walshMomentLaneLength a W s),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBank width x c)
        (walshScaledScale k i.val) i.val).2.2 ∧
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBank width x c)
        (walshScaledScale k i.val) i.val).2.2 ∧
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBankIm width x c)
        (walshScaledScale k i.val) i.val).2.2 ∧
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBankIm width x c)
        (walshScaledScale k i.val) i.val).2.2 := by
  intro i c
  have hfit := walshPairCheckFit_of_reachedNorm hw hpos hd width x sign i hclog hsrc
  have hR := walshLiveEncodeInput_valid sign (walshAddressBank width x c)
    (walshScaledScale k i.val) i.val
  have hI := walshLiveEncodeInput_valid sign (walshAddressBankIm width x c)
    (walshScaledScale k i.val) i.val
  exact ⟨hR, (hfit.1 c), hI, (hfit.2 c)⟩

#print axioms walshPairCheckGuards_of_reachedNorm
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

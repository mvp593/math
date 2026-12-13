/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshGeneratedChargedCoeff
import AdaptiveWalshWireProducersCoeffs

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

/-- The runtime path from unary coefficient geometry, actual endpoint words,
and the emitted descriptors to the charged visit words. The coefficient table
is computed, not supplied on the input tape. -/
def walshChargedVisitProducer (d : HermiteFraction) (b : ℕ)
    (p : WalshPackedRouteHeader × ((Tally × Tally) × List WalshChargedWireRuntimeDescriptor)) :
    List HermiteFraction :=
  walshGeneratedChargedRoute d b (p.1, (walshChargedCoeffTableWire p.2.1, p.2.2))

theorem walshChargedVisitProducer_poly (d : HermiteFraction) (b : ℕ) :
    Poly (walshChargedVisitProducer d b) :=
  (Easy.fst.poly.pair (Easy.snd.poly.compose walshChargedCoeffTableWire_poly.onleft)).compose
    (walshGeneratedChargedRoute_poly d b)

theorem walshChargedVisitProducer_piece (d : HermiteFraction) (k : ℕ)
    (e : WalshPieceEndpoints k) :
    let L := 2 * walshHalfLabels k
    let b := walshAlphabetExponent k
    let m := walshHalfLabels k
    walshChargedVisitProducer d b
      ((tally L, ((List.ofFn fun i : Fin L => walshChargedLetterWord (e.1 i)).flatten,
                  (List.ofFn fun i : Fin L => walshChargedLetterWord (e.2 i)).flatten)),
        ((tally m, tally (walshRectangleWordWidth m)),
          walshChargedHeaderProducer (walshGeneratedChargedHeader L b m))) =
      walshPieceChargedStage k e.1 e.2 := by
  dsimp only [walshChargedVisitProducer]
  rw [walshChargedCoeffTableWire_eq]
  exact walshGeneratedChargedRoute_piece d k e

end AdaptiveTape

#print axioms AdaptiveTape.walshChargedVisitProducer_poly
#print axioms AdaptiveTape.walshChargedVisitProducer_piece
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

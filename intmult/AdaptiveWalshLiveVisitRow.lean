/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFreeVisitProducer
import AdaptiveWalshDynamicRouteTask

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

abbrev WalshLiveVisitInput := WalshPackedRouteHeader ×
  ((Tally × Tally) × List WalshChargedWireRuntimeDescriptor)

/-- The two visits streams use the same live labels and unary coefficient
geometry. The free stream needs no copy of the charged descriptors. -/
def walshLiveVisitBank (b : ℕ) (p : WalshLiveVisitInput) : List HermiteFraction :=
  walshChargedVisitProducer hermiteFractionZero b p ++ walshFreeVisitProducer b (p.1, p.2.1)

theorem walshLiveVisitBank_poly (b : ℕ) : Poly (walshLiveVisitBank b) := by
  have prep : Easy (fun p : WalshLiveVisitInput => (p.1, p.2.1)) := by fun_prop
  exact (walshChargedVisitProducer_poly hermiteFractionZero b).app
    (prep.poly.compose (walshFreeVisitProducer_poly b))

/-- Geometry and live endpoint fields for the visit scan. The charged rows in
this packet are the output of the unary-header generator, not input-specific
coefficient words. -/
def walshLiveVisitPacket (k : ℕ) (e : WalshPieceEndpoints k) : WalshLiveVisitInput :=
  let L := 2 * walshHalfLabels k
  let b := walshAlphabetExponent k
  let m := walshHalfLabels k
  ((tally L, ((List.ofFn fun i : Fin L => walshChargedLetterWord (e.1 i)).flatten,
              (List.ofFn fun i : Fin L => walshChargedLetterWord (e.2 i)).flatten)),
    ((tally m, tally (walshRectangleWordWidth m)),
      walshChargedHeaderProducer (walshGeneratedChargedHeader L b m)))

theorem walshLiveVisitBank_piece (k : ℕ) (e : WalshPieceEndpoints k) :
    walshLiveVisitBank (walshAlphabetExponent k) (walshLiveVisitPacket k e) = walshPieceBank k e := by
  unfold walshLiveVisitBank walshLiveVisitPacket
  rw [walshChargedVisitProducer_piece, walshFreeVisitProducer_piece, walshPieceBank_eq_stage]

/-- Generate the addressed coefficient row while retaining the actual visit
bank. The tape supplies the padding word and number of records. -/
def walshLiveVisitRow (b : ℕ) (p : (HermiteFraction × Tally) × WalshLiveVisitInput) :
    List HermiteFraction × List HermiteFraction :=
  let bank := walshLiveVisitBank b p.2
  (bank, walshDynamicCoeffRow (p.1.1, (p.1.2, bank)))

theorem walshLiveVisitRow_poly (b : ℕ) : Poly (walshLiveVisitRow b) := by
  have pack : Easy (fun p : (HermiteFraction × Tally) × List HermiteFraction =>
    (p.1.1, (p.1.2, p.2))) := by fun_prop
  have finish := Easy.snd.poly.pair (pack.poly.compose walshDynamicCoeffRow_poly)
  exact (Easy.fst.poly.pair (Easy.snd.poly.compose (walshLiveVisitBank_poly b))).compose finish

theorem walshLiveVisitRow_piece (k n : ℕ) (e : WalshPieceEndpoints k) :
    walshLiveVisitRow (walshAlphabetExponent k)
      ((walshPieceSpectator k, tally n), walshLiveVisitPacket k e) =
        (walshPieceBank k e, List.ofFn (walshPieceRecordCoeff k e n)) := by
  simp only [walshLiveVisitRow, walshLiveVisitBank_piece, walshDynamicCoeffRow_spec]

end AdaptiveTape

#print axioms AdaptiveTape.walshLiveVisitRow_poly
#print axioms AdaptiveTape.walshLiveVisitRow_piece
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

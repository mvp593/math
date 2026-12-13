/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshGeneratedCharged
import AdaptiveWalshPackedChargedRoute

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

open private activeBitsTally activeBitsTally_length activeBitsTally_poly
  from AdaptiveWalshChargedHeaderProducer
open private supportMask_count from AdaptiveWalshGeneratedCharged

/-- Index the common coefficient table by counting the descriptor's actual
set mask bits. No coefficient or unary rank is stored with individual rows. -/
def walshTagChargedRow (d : HermiteFraction) (p : List HermiteFraction ×
    WalshChargedWireRuntimeDescriptor) : Word × HermiteFraction :=
  ((walshChargedWireEmit p.2).2,
    ((cutLists (activeBitsTally (p.2.1, p.2.2.1), p.1)).2).headD d)

theorem walshTagChargedRow_poly (d : HermiteFraction) : Poly (walshTagChargedRow d) := by
  let P := List HermiteFraction × WalshChargedWireRuntimeDescriptor
  have mask : Easy (fun p : P => (p.2.1, p.2.2.1)) := by fun_prop
  have base : Poly (fun p : P => (activeBitsTally (p.2.1, p.2.2.1), p.1)) :=
    (mask.poly.compose activeBitsTally_poly).pair Easy.fst.poly
  have suffix := base.compose (easy_cut Easy.identity).sndCompose.poly
  have bits : Easy (fun p : P => (walshChargedWireEmit p.2).2) :=
    (Easy.snd.compose walshChargedWireEmit_easy).sndCompose
  exact bits.poly.pair (suffix.compose (Iter.leader d).poly)

/-- Materialize all charged row/weight pairs from a common table and the
runtime descriptors. -/
def walshTagChargedRows (d : HermiteFraction) (p : List HermiteFraction ×
    List WalshChargedWireRuntimeDescriptor) : List (Word × HermiteFraction) :=
  polyPush (walshTagChargedRow d) p

theorem walshTagChargedRows_poly (d : HermiteFraction) : Poly (walshTagChargedRows d) :=
  Poly.push [] (([], ([], [])), ([], [])) (walshTagChargedRow_poly d)

theorem walshTagChargedRows_piece (d : HermiteFraction) (k : ℕ) :
    let L := 2 * walshHalfLabels k
    let b := walshAlphabetExponent k
    let m := walshHalfLabels k
    walshTagChargedRows d (List.ofFn (walshChargedCoefficientWord m),
      walshChargedHeaderProducer (walshGeneratedChargedHeader L b m)) =
      (walshChargedWireRows L b m).map (fun r =>
        (walshChargedWireBits r, walshRectangleAtCoefficientWord k (.inl (walshChargedWireDecode r)))) := by
  dsimp only
  rw [walshChargedHeaderProducer_packets]
  unfold walshTagChargedRows polyPush
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  change walshTagChargedRow d (List.ofFn (walshChargedCoefficientWord (walshHalfLabels k)),
    walshChargedWireRuntimePacket r) = _
  simp only [walshTagChargedRow, walshChargedWireEmit_runtimePacket]
  congr 1
  let mask : Word := phrase (2 * walshHalfLabels k) (walshChargedWireMaskCode r).val
  change ((List.ofFn (walshChargedCoefficientWord (walshHalfLabels k))).drop
    ((mask.filter id).map (fun _ => ())).length).headD d = _
  rw [activeBitsTally_length]
  dsimp only [mask]
  rw [phrase_walshChargedWireMaskCode, supportMask_count]
  simp only [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_ofFn,
    dite_eq_left (Nat.lt_succ_of_le r.withinHeader), Option.getD_some,
    walshRectangleAtCoefficientWord, walshChargedWireDecode]

/-- The packed route consumes live endpoint words and selects from the actual
runtime descriptors, looking up each coefficient from the common table. -/
def walshGeneratedChargedRoute (d : HermiteFraction) (b : ℕ)
    (p : WalshPackedRouteHeader × (List HermiteFraction × List WalshChargedWireRuntimeDescriptor)) :
    List HermiteFraction :=
  walshPackedChargedRoute b (p.1, walshTagChargedRows d p.2)

theorem walshGeneratedChargedRoute_poly (d : HermiteFraction) (b : ℕ) :
    Poly (walshGeneratedChargedRoute d b) :=
  (Easy.fst.poly.pair (Easy.snd.poly.compose (walshTagChargedRows_poly d))).compose
    (walshPackedChargedRoute_poly b d)

theorem walshGeneratedChargedRoute_piece (d : HermiteFraction) (k : ℕ)
    (e : WalshPieceEndpoints k) :
    let L := 2 * walshHalfLabels k
    let b := walshAlphabetExponent k
    let m := walshHalfLabels k
    walshGeneratedChargedRoute d b
      ((tally L, ((List.ofFn fun i : Fin L => walshChargedLetterWord (e.1 i)).flatten,
                  (List.ofFn fun i : Fin L => walshChargedLetterWord (e.2 i)).flatten)),
        (List.ofFn (walshChargedCoefficientWord m),
          walshChargedHeaderProducer (walshGeneratedChargedHeader L b m))) =
      walshPieceChargedStage k e.1 e.2 := by
  dsimp only [walshGeneratedChargedRoute]
  rw [walshTagChargedRows_piece]
  exact walshPackedChargedRoute_piece k e

end AdaptiveTape

#print axioms AdaptiveTape.walshGeneratedChargedRoute_poly
#print axioms AdaptiveTape.walshGeneratedChargedRoute_piece
#print axioms AdaptiveTape.walshTagChargedRows_poly
#print axioms AdaptiveTape.walshTagChargedRows_piece
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

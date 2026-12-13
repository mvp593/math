/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictPhase
import AdaptiveWalshAstraPredictScript

/-! Read exact descriptors and weights at the remaining rectangle markers.
Charged selection uses the pinned support/assignment order, then the
support weight, queried shift row and sign column. Free selection uses
non-equality cuts, not the numeric size of the cut indices. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Lookup
open OAI.Computability.IntegerMultiplication Code Bits Strip
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice
open private activeBitsTally activeBitsTally_poly activeBitsTally_length from AdaptiveWalshChargedHeaderProducer
open private supportMask_count from AdaptiveWalshGeneratedCharged
open private beta queryWeight p queries_eq from AdaptiveWalshSharedPencil
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

abbrev ChargedRow (k : ℕ) := ChargedRectangle (2 * walshHalfLabels k) (walshAlphabetExponent k) (walshHalfLabels k)
abbrev Packet := WalshChargedWireRuntimeDescriptor
abbrev Params := Tally × Tally
abbrev Tables := List Packet × List HermiteFraction × List Word

def params (k : ℕ) := (tally (walshHalfLabels k),tally (walshRectangleWordWidth (walshHalfLabels k)))
def packet {k : ℕ} (r : ChargedRow k) := walshChargedWireRuntimePacket (walshChargedWireEncode r)
def signs (k : ℕ) := List.ofFn (fun b => List.ofFn (fun j => beta k b j == 1))
def tables (k : ℕ) : Tables := ((chargedList k).map packet,List.ofFn (walshChargedCoefficientWord (walshHalfLabels k)),signs k)

theorem params_has : Mint.width.Has params := Mint.params.ez
  ((Easy.fst.compose (Easy.snd.compose Easy.snd)).pair Easy.snd)

theorem signs_has : Mint.width.Has signs := by
  have h := Phase.bank_has.ez (Easy.snd.mapping)
  simp only [taggedGeneratedShiftBank,List.map_ofFn,Function.comp_def,Phase.row_eq,← List.ofFn_eq_map] at h
  exact h

theorem tables_has : Mint.width.Has tables := by
  have a := Mint.descriptor
  have e (k : ℕ) : walshChargedHeaderProducer (walshChargedHeaderAt k) = (chargedList k).map packet := by
    change walshChargedHeaderProducer (walshGeneratedChargedHeader _ _ _) = _
    rw [walshChargedHeaderProducer_packets,walshChargedWireRows,List.map_map]; rfl
  simp only [e] at a
  have b := params_has.thenDo walshChargedCoeffTableWire_poly
  simp only [params,walshChargedCoeffTableWire_eq] at b
  exact a.pair (b.pair signs_has)

def weight (r : Packet) := activeBitsTally (r.1,r.2.1)

theorem weight_packet {k : ℕ} (r : ChargedRow k) : weight (packet r) = tally r.1.val := by
  rw [← recover_tally (weight _)]
  unfold weight packet activeBitsTally walshChargedWireRuntimePacket
  dsimp only
  rw [activeBitsTally_length,phrase_walshChargedWireMaskCode,supportMask_count]
  exact congrArg (fun a : ChargedRow k => tally a.1.val) (walshChargedWireDecode_encode r)

def half (v : Bool) : HermiteFraction := ((!v,[true]),[false,true])

theorem half_correct {k : ℕ} (b : Fin (walshShiftCount k)) (j : Fin (walshQueryCount k)) :
    hermiteFractionValid (half (beta k b j == 1)) ∧
    hermiteFractionValue (half (beta k b j == 1)) = queryWeight k b j := by
  unfold queryWeight
  generalize beta k b j = u
  have eq (z : ZMod 2) : Grid.tag (!(z == 1)) = -(-1:ℤ)^z.val := by decide +revert
  simp [half,hermiteFractionValid,hermiteFractionValue,Grid.whole,eq]
  ring

def select (x : Tables × Tape.Pin) := Iter.pick (default : Packet) (x.1.1,x.2.2.2.1)

def charge (x : Tables × Tape.Pin) :=
  let r := select x
  let w := Iter.pick default (x.1.2.1,weight r)
  let row := Iter.pick [] (x.1.2.2,x.2.2.2.2.2.1)
  let sign := Iter.pick false (row,x.2.2.2.2.1)
  (r,hermiteFractionMul (half sign,w))

theorem charge_poly : Poly charge := by
  have a : Easy select := by unfold select; fun_prop
  have w : Poly weight := (show Easy (fun x : Packet => (x.1,x.2.1)) by fun_prop).poly.compose activeBitsTally_poly
  have v := ((show Easy (fun x : Tables × Tape.Pin => x.1.2.1) by fun_prop).poly.pair
    (a.poly.compose w)).compose (Iter.facile default).poly
  have b : Easy (fun x : Tables × Tape.Pin =>
      Iter.pick false (Iter.pick [] (x.1.2.2,x.2.2.2.2.2.1),x.2.2.2.2.1)) := by fun_prop
  exact a.poly.pair ((((b.compose (Easy.finite half)).poly).pair v).compose hermiteFractionMul_poly)

def free (x : Params × Tape.Pin) := walshFreeCoeffWordWire (x.1,Tests.distance x.2.2.2.2.2.2)

theorem free_poly : Poly free := by
  have a : Poly Tests.mark := Poly.choose (Easy.fst.poly.compose Tests.someBit_poly)
    (Easy.const [()]).poly (Easy.const []).poly
  have d : Poly Tests.distance := (Poly.maps _ a).compose Easy.flatten.poly
  exact (Easy.fst.poly.pair ((show Easy (fun x : Params × Tape.Pin => x.2.2.2.2.2.2) by fun_prop).poly.compose d)).compose walshFreeCoeffWordWire_poly

#print axioms tables_has
#print axioms weight_packet
#print axioms half_correct
#print axioms charge_poly
#print axioms free_poly
end
end AdaptiveTape.SharedExecution.AstraPredict.Lookup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

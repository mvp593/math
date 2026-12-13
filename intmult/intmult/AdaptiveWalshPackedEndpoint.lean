/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshChargedFlatRow
import AdaptiveWalshEndpointScan

/-! Read a physically packed charged rectangle and test a flat live endpoint. -/
namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

/-- The mask length and support count accompany the packed row; the endpoint
word is in forward coordinate order. -/
def walshPackedEndpointTest (b : ℕ) (p : ((Tally × Tally) × Word) × Word) : Bool :=
  let row := walshChargedFlatDecode b p.1
  walshEqualLengthWordTest
    ((((row.2.map List.reverse).reverse).flatten),
      (walshEndpointScan b (row.1.reverse, p.2)).flatten)

theorem walshPackedEndpointTest_poly (b : ℕ) : Poly (walshPackedEndpointTest b) := by
  have hdecode : Poly (fun p : ((Tally × Tally) × Word) × Word =>
      (walshChargedFlatDecode b p.1, p.2)) := (walshChargedFlatDecode_poly b).onleft
  have hrow : Easy (fun p : (Word × List Word) × Word =>
      ((p.1.2.map List.reverse).reverse).flatten) :=
    ((((Easy.fst.compose Easy.snd).compose Easy.reverse.mapping).compose Easy.reverse).compose
      Easy.flatten)
  have hlabel : Easy (fun p : (Word × List Word) × Word =>
      (walshEndpointScan b (p.1.1.reverse, p.2)).flatten) := by
    have h : Easy (fun p : (Word × List Word) × Word => (p.1.1.reverse, p.2)) := by fun_prop
    exact (h.compose (walshEndpointScan_easy b)).compose Easy.flatten
  exact (hdecode.compose (hrow.pair hlabel).poly).compose walshEqualLengthWordTest_poly

private theorem flatten_length_uniform (b : ℕ) (ws : List Word)
    (hw : ∀ w ∈ ws, List.length w = b) : ws.flatten.length = ws.length * b := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp [hw w (by simp), ih (fun v hv => hw v (by simp [hv])), Nat.add_mul, Nat.add_comm]

theorem walshPackedEndpointTest_correct {L b t : ℕ} (r : WalshChargedWireRow L b t)
    (v : BitLabel L b) :
    walshPackedEndpointTest b (((tally L, tally r.supportMask.card), walshChargedWireBits r),
      (List.ofFn fun i : Fin L => walshChargedLetterWord (v i)).flatten) = true ↔
    walshChargedEndpointTest (walshChargedWireDecode r) v = true := by
  let S := r.supportMask
  let blocks := List.ofFn fun i : Fin L => walshChargedLetterWord (v i)
  let expected := List.ofFn (fun k : Fin S.card =>
    walshChargedLetterWord (walshChargedWireAssignments b S r.assignmentCode (S.orderIsoOfFin rfl k)))
  let actual := List.ofFn (fun k : Fin S.card => walshChargedLetterWord (v (S.orderIsoOfFin rfl k)))
  have hscan : walshEndpointScan b (walshChargedSupportWord L S, blocks.flatten) = actual := by
    unfold walshEndpointScan
    rw [walshEndpointPairs_eq b _ blocks rfl
      (by intro w hw; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw; exact walshChargedLetterWord_length _)
      (by simp [walshChargedSupportWord, blocks])]
    rw [show (walshChargedSupportWord L S).zip blocks = walshChargedSupportPairs L b S v by
      simp [walshChargedSupportWord, walshChargedSupportPairs, blocks, List.ofFn_eq_map, List.zip_map']]
    exact walshChargedEndpointBlocksRead_supportPairs S v
  have hwE : ∀ w ∈ expected, List.length w = b := by
    intro w hw; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw; exact walshChargedLetterWord_length _
  have hwA : ∀ w ∈ actual, List.length w = b := by
    intro w hw; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw; exact walshChargedLetterWord_length _
  have hlen : expected.flatten.length = actual.flatten.length := by
    rw [flatten_length_uniform _ _ hwE, flatten_length_uniform _ _ hwA]
    simp [expected, actual]
  have hflat : expected.flatten = actual.flatten ↔ expected = actual := by
    constructor
    · intro h
      let rulerWord : Word := List.replicate S.card false
      have he := walshChargedEndpointChunks_spec b (rulerWord, expected.flatten)
        expected rfl hwE (by simp [rulerWord, expected])
      have ha := walshChargedEndpointChunks_spec b (rulerWord, expected.flatten)
        actual h hwA (by simp [rulerWord, actual])
      exact he.symm.trans ha
    · exact congrArg List.flatten
  unfold walshPackedEndpointTest
  change walshEqualLengthWordTest ((walshChargedFlatDecodeBlocks b _).flatten,
    (walshEndpointScan b ((walshChargedFlatDecode b _).1.reverse, blocks.flatten)).flatten) = true ↔ _
  rw [walshChargedFlatDecodeBlocks_row, walshChargedFlatDecode_row, List.reverse_reverse, hscan]
  rw [walshEqualLengthWordTest_correct _ hlen, hflat]
  simpa only [walshChargedFlatDecodeBlocks_row, walshChargedEndpointBlocksRead_supportPairs] using
    walshChargedFlatDecodeBlocks_selector r v

/-- Without decoding the assignment blocks, reverse their concatenation to
obtain the forward comparison word. This version needs only the mask ruler,
which is common to the entire charged table. -/
def walshPackedEndpointScan (b : ℕ) (p : (Tally × Word) × Word) : Word × Word :=
  let row := cutLists p.1
  (row.2.reverse, (walshEndpointScan b (row.1.reverse, p.2)).flatten)

theorem walshPackedEndpointScan_easy (b : ℕ) : Easy (walshPackedEndpointScan b) := by
  have split : Easy (fun p : (Tally × Word) × Word => (cutLists p.1, p.2)) := by fun_prop
  have prepare : Easy (fun p : (Word × Word) × Word => (p.1.1.reverse, p.2)) := by fun_prop
  have scan := (prepare.compose (walshEndpointScan_easy b)).compose Easy.flatten
  exact split.compose (((Easy.fst.compose Easy.snd).compose Easy.reverse).pair scan)

def walshPackedEndpointMatch (b : ℕ) (p : (Tally × Word) × Word) : Bool :=
  walshEqualLengthWordTest (walshPackedEndpointScan b p)

theorem walshPackedEndpointMatch_poly (b : ℕ) : Poly (walshPackedEndpointMatch b) :=
  (walshPackedEndpointScan_easy b).poly.compose walshEqualLengthWordTest_poly

theorem walshPackedEndpointMatch_correct {L b t : ℕ} (r : WalshChargedWireRow L b t)
    (v : BitLabel L b) :
    walshPackedEndpointMatch b ((tally L, walshChargedWireBits r),
      (List.ofFn fun i : Fin L => walshChargedLetterWord (v i)).flatten) = true ↔
    walshChargedEndpointTest (walshChargedWireDecode r) v = true := by
  rw [← walshPackedEndpointTest_correct r v]
  unfold walshPackedEndpointMatch walshPackedEndpointScan walshPackedEndpointTest
  rw [walshChargedFlatDecode_row, walshChargedWireBits_eq, cutLists, tally_length]
  have hmask : (walshChargedSupportWord L r.supportMask).reverse.length = L := by
    simp [walshChargedSupportWord]
  let mask := (walshChargedSupportWord L r.supportMask).reverse
  have ht (w : Word) : (mask ++ w).take L = mask :=
    (congrArg (fun n => (mask ++ w).take n) hmask).symm.trans List.take_append_length
  have hd (w : Word) : (mask ++ w).drop L = w :=
    (congrArg (fun n => (mask ++ w).drop n) hmask).symm.trans List.drop_append_length
  dsimp only [mask] at ht hd
  simp only [ht, hd, phrase_walshLetterIndex, List.reverse_flatten, List.map_reverse,
    List.reverse_reverse, List.map_ofFn, Function.comp_apply]

end AdaptiveTape

#print axioms AdaptiveTape.walshPackedEndpointMatch_correct
#print axioms AdaptiveTape.walshPackedEndpointMatch_poly
#print axioms AdaptiveTape.walshPackedEndpointTest_poly
#print axioms AdaptiveTape.walshPackedEndpointTest_correct
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

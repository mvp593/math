/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshLiveVisitRow
import AdaptiveWalshDescriptorBudget
import AdaptiveWalshWidthBudget

/-! Generate the visit packet's geometry and ordered descriptor bank from the
live unary address width. The two endpoint words are parked, not regenerated. -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open OAI.LinearAlgebra.FiniteFourier

/-- The actual endpoint words, with no label-count or rectangle descriptors. -/
def walshPieceEndpointWords (k : ℕ) (e : WalshPieceEndpoints k) : Word × Word :=
  ((List.ofFn fun i : Fin (2 * walshHalfLabels k) => walshChargedLetterWord (e.1 i)).flatten,
   (List.ofFn fun i : Fin (2 * walshHalfLabels k) => walshChargedLetterWord (e.2 i)).flatten)

private def visitPrepareSplit (p : (WalshChargedHeader × Tally) × (Word × Word)) :
    WalshChargedHeader × (WalshPackedRouteHeader × (Tally × Tally)) :=
  (p.1.1, ((p.1.1.1, p.2), (p.1.1.2.2, p.1.2)))

private def visitPrepareJoin (p : List WalshChargedWireRuntimeDescriptor ×
    (WalshPackedRouteHeader × (Tally × Tally))) : WalshLiveVisitInput :=
  (p.2.1, (p.2.2, p.1))

private def visitPrepareKeepWidth (p : (WalshChargedHeader × Tally) × (Word × Word)) :
    WalshChargedHeader × (Tally × (WalshPackedRouteHeader × (Tally × Tally))) :=
  ((visitPrepareSplit p).1, (p.1.1.2.1, (visitPrepareSplit p).2))

private def visitPrepareJoinWidth (p : List WalshChargedWireRuntimeDescriptor ×
    (Tally × (WalshPackedRouteHeader × (Tally × Tally)))) : Tally × WalshLiveVisitInput :=
  (p.2.1, visitPrepareJoin (p.1, p.2.2))

/-- One fixed tape command prepares the live visit packet at all widths. Its
only inputs are `tally k` and the packed live endpoints. The resource estimate
here retains the descriptor generator's bounds rather than assuming a sharp
bound on that generator. -/
theorem walshLiveVisitPrepareWidth_bounded :
    ∃ time space, BoundedTask time space
      (fun p : (k : ℕ) × WalshPieceEndpoints k =>
        send (tally p.1, walshPieceEndpointWords p.1 p.2))
      (fun p => send (tally (walshAlphabetExponent p.1), walshLiveVisitPacket p.1 p.2)) := by
  let I := (k : ℕ) × WalshPieceEndpoints k
  let words (p : I) := walshPieceEndpointWords p.1 p.2
  let params (p : I) := (walshWireParamsAt p.1, words p)
  obtain ⟨t, _, setup⟩ := walshWireParamsSetup_task
  have setupRun := ((BoundedTask.of_time setup).on (fun p : I => p.1)).left
    (fun p => send (words p))
  have split : Easy visitPrepareKeepWidth := by
    unfold visitPrepareKeepWidth visitPrepareSplit
    fun_prop
  have splitRun := BoundedTask.of_time (split.on params)
  let arg (p : I) := visitPrepareKeepWidth (params p)
  obtain ⟨dt, ds, descriptors⟩ := walshChargedHeaderProducer_bounded
  have enumerate := (descriptors.on (fun p : I => (arg p).1)).left (fun p => send (arg p).2)
  let joined (p : I) := (walshChargedHeaderProducer (arg p).1, (arg p).2)
  have join : Easy visitPrepareJoinWidth := by
    unfold visitPrepareJoinWidth visitPrepareJoin
    fun_prop
  have joinRun := BoundedTask.of_time (join.on joined)
  have run := ((setupRun.compose splitRun).compose enumerate).compose joinRun
  exact ⟨_, _, run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩

theorem walshLiveVisitPrepare_bounded :
    ∃ time space, BoundedTask time space
      (fun p : (k : ℕ) × WalshPieceEndpoints k =>
        send (tally p.1, walshPieceEndpointWords p.1 p.2))
      (fun p => send (walshLiveVisitPacket p.1 p.2)) := by
  obtain ⟨_, _, prep⟩ := walshLiveVisitPrepareWidth_bounded
  exact ⟨_, _, prep.compose (BoundedTask.of_time (Easy.snd.on
    (fun p : (k : ℕ) × WalshPieceEndpoints k =>
      (tally (walshAlphabetExponent p.1), walshLiveVisitPacket p.1 p.2))))⟩

/-- Preparation can take place directly over the parked live records. -/
theorem walshLiveVisitPrepare_live {I : Type} (k : I → ℕ)
    (e : ∀ i, WalshPieceEndpoints (k i)) (records : I → Tree) :
    ∃ time space, BoundedTask time space
      (fun i => .fork (send (tally (k i), walshPieceEndpointWords (k i) (e i))) (records i))
      (fun i => .fork (send (walshLiveVisitPacket (k i) (e i))) (records i)) := by
  obtain ⟨t, s, prepare⟩ := walshLiveVisitPrepare_bounded
  exact ⟨_, _, (prepare.on (fun i => ⟨k i, e i⟩)).left records⟩

/-- The charged enumeration envelope depends on batch geometry alone. -/
theorem walshDescriptorScale_at_le (k : ℕ) :
    walshDescriptorScale (walshChargedHeaderAt k) ≤ 10 * walshBatchWidth k + 5 := by
  let B := walshBatchWidth k
  have l : 2 * walshHalfLabels k ≤ B := walshTwoHalfLabels_le_batch k
  have b : walshAlphabetExponent k ≤ B := walshAlphabetExponent_le_batch k
  have t : walshHalfLabels k ≤ B := walshHalfLabels_le_batch k
  have s : 2^(2*walshHalfLabels k) ≤ B := walshTwoPowTwoHalfLabels_le_batch k
  have a : 2^(walshAlphabetExponent k * walshHalfLabels k) ≤ B := by
    rw [pow_mul]
    exact walshChargedAssignCount_le_batch k
  change size (walshChargedHeaderAt k) + 2^(tally (2*walshHalfLabels k)).length +
    2^((tally (walshAlphabetExponent k)).length * (tally (walshHalfLabels k)).length) ≤ _
  simp only [walshChargedHeaderAt, size_prod, size_tally, tally_length]
  omega

private theorem walshDescriptorScale_dom :
    Dom walshWireScale (fun k => walshDescriptorScale (walshChargedHeaderAt k)) := by
  refine ⟨1, 10, fun k => (walshDescriptorScale_at_le k).trans ?_⟩
  simp only [pow_one, walshWireScale]
  omega

/-- This size estimate measures the actual emitted descriptor packet,
including its stored geometry and both packed endpoint words. -/
theorem walshLiveVisitPacket_size_dom :
    Dom (fun p : (k : ℕ) × WalshPieceEndpoints k => walshWireScale p.1)
      (fun p => size (tally (walshAlphabetExponent p.1), walshLiveVisitPacket p.1 p.2)) := by
  let I := (k : ℕ) × WalshPieceEndpoints k
  let scale (p : I) := walshWireScale p.1
  have dl : Dom scale (fun p => 2*walshHalfLabels p.1) :=
    (Dom.base scale).mono (fun p => (walshTwoHalfLabels_le_batch p.1).trans (Nat.le_add_right ..))
  have dm : Dom scale (fun p => walshHalfLabels p.1) :=
    (Dom.base scale).mono (fun p => (walshHalfLabels_le_batch p.1).trans (Nat.le_add_right ..))
  have db : Dom scale (fun p => walshAlphabetExponent p.1) :=
    (Dom.base scale).mono (fun p => (walshAlphabetExponent_le_batch p.1).trans (Nat.le_add_right ..))
  have dw : Dom scale (fun p => walshRectangleWordWidth (walshHalfLabels p.1)) :=
    (Dom.base scale).mono (fun p => (walshWordWidth_le_batch p.1).trans (Nat.le_add_right ..))
  have dd := ((walshChargedHeaderProducer_size_dom.map walshChargedHeaderAt).sub
    walshDescriptorScale_dom).map (fun p : I => p.1)
  have flat {L b : ℕ} (v : BitLabel L b) :
      ((List.ofFn fun i => walshChargedLetterWord (v i)).flatten).length = L*b := by
    rw [List.length_flatten, List.map_ofFn]
    simp [Function.comp_def, walshChargedLetterWord_length]
  apply (((Dom.const scale 2).mul (((db.add dl).add dm).add dw)).add
    ((Dom.const scale 4).mul (dl.mul db))).add dd |>.add (Dom.const scale 13) |>.mono
  intro p
  unfold walshLiveVisitPacket
  dsimp only
  simp only [size_prod, size_tally, tally_length, size_word, flat]
  change _ + (_ + ((_ + _) + size (walshChargedHeaderProducer (walshChargedHeaderAt p.1)) + 1) + 1) + 1 ≤ _
  omega

private theorem visitMaxDom {X : Type} {b f g : X → ℕ} (hf : Dom b f) (hg : Dom b g) :
    Dom b (fun p => max (f p) (g p)) :=
  (hf.add hg).mono (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

/-- Charge the actual preparation command to the wire geometry, including
parameter setup, the enumerator, and the two parked endpoint words. -/
theorem walshLiveVisitPrepareWidth_budget :
    ∃ C d : ℕ,
      let I := (k : ℕ) × WalshPieceEndpoints k
      let B (p : I) := C * (walshWireScale p.1 + 1)^d
      BoundedTask B B
        (fun p : I => send (tally p.1, walshPieceEndpointWords p.1 p.2))
        (fun p => send (tally (walshAlphabetExponent p.1), walshLiveVisitPacket p.1 p.2)) := by
  let I := (k : ℕ) × WalshPieceEndpoints k
  let scale (p : I) := walshWireScale p.1
  let words (p : I) := walshPieceEndpointWords p.1 p.2
  let params (p : I) := (walshWireParamsAt p.1, words p)
  let arg (p : I) := visitPrepareKeepWidth (params p)
  let joined (p : I) := (walshChargedHeaderProducer (arg p).1, (arg p).2)
  have dtally : Dom walshWireScale (fun k => size (tally k)) := by
    refine ⟨1, 2, fun k => ?_⟩
    simp only [size_tally, tally_length, pow_one, walshWireScale]; omega
  have wordsDom : Dom scale (fun p => size (words p)) := by
    apply walshLiveVisitPacket_size_dom.mono
    intro p
    have left {A B : Type} [Codec A] [Codec B] (a : A) (b : B) : size a ≤ size (a,b) := by
      change size a ≤ size a + size b + 1; omega
    have right {A B : Type} [Codec A] [Codec B] (a : A) (b : B) : size b ≤ size (a,b) := by
      change size b ≤ size a + size b + 1; omega
    exact (right (tally (2*walshHalfLabels p.1)) (words p)).trans
      ((left (walshLiveVisitPacket p.1 p.2).1 (walshLiveVisitPacket p.1 p.2).2).trans
        (right (tally (walshAlphabetExponent p.1)) (walshLiveVisitPacket p.1 p.2)))
  have paramsDom := (((walshWireParamsSetup_task.length dtally).map (fun p : I => p.1)).add
    wordsDom).add (Dom.const scale 1)
  have paramsDom' : Dom scale (fun p => size (params p)) := by
    exact paramsDom.mono (fun p => by
      change size (walshWireParamsAt p.1) + size (words p) + 1 ≤
        size (walshWireParamsAt p.1) + size (words p) + 1
      rfl)
  obtain ⟨t, ht, setup⟩ := walshWireParamsSetup_task
  have setupRun := ((BoundedTask.of_time setup).on (fun p : I => p.1)).left
    (fun p => send (words p))
  have split : Easy visitPrepareKeepWidth := by
    unfold visitPrepareKeepWidth visitPrepareSplit
    fun_prop
  have splitRun := BoundedTask.of_time (split.on params)
  obtain ⟨A,a,descriptors⟩ := walshChargedHeaderProducer_polyScale
  have enumerate := (descriptors.on (fun p : I => (arg p).1)).left (fun p => send (arg p).2)
  have join : Easy visitPrepareJoinWidth := by
    unfold visitPrepareJoinWidth visitPrepareJoin
    fun_prop
  have joinRun := BoundedTask.of_time (join.on joined)
  have run := ((setupRun.compose splitRun).compose enumerate).compose joinRun
  have argDom := ((split.poly.length.map params).sub paramsDom')
  have parkDom : Dom scale (fun p => size (arg p).2) :=
    argDom.mono (fun p => by
      change size (arg p).2 ≤ size (arg p).1 + size (arg p).2 + 1
      omega)
  have descDom := (((Dom.const walshWireScale A).mul
    ((walshDescriptorScale_dom.add (Dom.const _ 1)).pow a))).map (fun p : I => p.1)
  have outDom := (((walshChargedHeaderProducer_size_dom.map walshChargedHeaderAt).sub
    walshDescriptorScale_dom).map (fun p : I => p.1))
  have joinedDom : Dom scale (fun p => size (joined p)) := by
    exact ((outDom.add parkDom).add (Dom.const _ 1))
  have timeDom := (((ht.map (fun p : I => p.1)).add paramsDom').add descDom).add joinedDom
  have spaceDom := visitMaxDom (visitMaxDom (visitMaxDom
    (((dtally.map (fun p : I => p.1)).add (ht.map (fun p : I => p.1))).add wordsDom)
    (paramsDom'.add paramsDom')) (descDom.add parkDom)) (joinedDom.add joinedDom)
  obtain ⟨d,C,cap⟩ := timeDom.add spaceDom
  refine ⟨C,d,?_⟩
  refine (run.mono (fun p => (Nat.le_add_right ..).trans (cap p))
    (fun p => (Nat.le_add_left ..).trans (cap p))).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

section RuntimeWidth

open private walshOddTally walshOddTally_poly from AdaptiveWalshFreeVisitProducer

/-- Cut a flat word using the *runtime* letter-width tally. Unlike `Easy`
chunking with a fixed letter width, this is a single polynomial tape task
whose command does not depend on the width. -/
def walshRuntimeChunks (p : Tally × (Word × Word)) : List Word :=
  (Piecework.segment (fill p.1 (ruler p.2.1)) p.2.2).1

theorem walshRuntimeChunks_poly : Poly walshRuntimeChunks := by
  have args : Easy (fun p : Tally × (Word × Word) => (p.1, ruler p.2.1)) := by fun_prop
  have fillPoly : Poly (fun p : Tally × Tally => fill p.1 p.2) :=
    Poly.push ([] : Tally) () (Easy.fst (X := Tally) (Y := Unit)).poly
  have data : Easy (fun p : Tally × (Word × Word) => p.2.2) := by fun_prop
  have cut : Easy (fun p : List Tally × Word => (Piecework.segment p.1 p.2).1) :=
    (Piecework.easySegment Easy.fst Easy.snd).fstCompose
  exact ((args.poly.compose fillPoly).pair data.poly).compose cut.poly

private def runtimeEndpointPairs (p : Tally × (Word × Word)) : List (Bool × Word) :=
  (cutLists (ruler p.2.1, zipSafe false [] (p.2.1, walshRuntimeChunks p))).1

private theorem runtimeEndpointPairs_poly : Poly runtimeEndpointPairs := by
  have mask : Easy (fun p : Tally × (Word × Word) => p.2.1) := by fun_prop
  have zipped := (mask.poly.pair walshRuntimeChunks_poly).compose (Easy.zipSafe false ([] : Word)).poly
  exact ((Easy.ruler mask).poly.pair zipped).compose ((easy_cut Easy.identity).fstCompose).poly

/-- Compare the packed charged row with one live label, reading the letter
width from the tape, and using the same mask ruler as the fixed-width scan. -/
def walshRuntimeEndpointMatch (p : Tally × ((Tally × Word) × Word)) : Bool :=
  let row := cutLists p.2.1
  walshEqualLengthWordTest (row.2.reverse,
    (walshChargedEndpointBlocksRead (runtimeEndpointPairs (p.1, (row.1.reverse, p.2.2)))).flatten)

theorem walshRuntimeEndpointMatch_poly : Poly walshRuntimeEndpointMatch := by
  have prep : Easy (fun p : Tally × ((Tally × Word) × Word) =>
      (p.1, (cutLists p.2.1, p.2.2))) := by fun_prop
  have lhs : Easy (fun p : Tally × ((Word × Word) × Word) => p.2.1.2.reverse) := by fun_prop
  have rhs : Easy (fun p : Tally × ((Word × Word) × Word) =>
      (p.1, (p.2.1.1.reverse, p.2.2))) := by fun_prop
  have scan := runtimeEndpointPairs_poly.compose
    (walshChargedEndpointBlocksRead_easy.compose Easy.flatten).poly
  exact (prep.poly.compose (lhs.poly.pair (rhs.poly.compose scan))).compose walshEqualLengthWordTest_poly

theorem walshRuntimeEndpointMatch_eq (b : ℕ) (p : (Tally × Word) × Word) :
    walshRuntimeEndpointMatch (tally b, p) = walshPackedEndpointMatch b p := rfl

private def runtimeRouteKeep (p : (Tally × WalshPackedRouteHeader) × (Word × HermiteFraction)) :
    List HermiteFraction :=
  bif walshRuntimeEndpointMatch (p.1.1, ((p.1.2.1, p.2.1), p.1.2.2.1)) then
    bif walshRuntimeEndpointMatch (p.1.1, ((p.1.2.1, p.2.1), p.1.2.2.2)) then [p.2.2] else []
  else []

private theorem runtimeRouteKeep_poly : Poly runtimeRouteKeep := by
  let P := (Tally × WalshPackedRouteHeader) × (Word × HermiteFraction)
  have l : Easy (fun p : P => (p.1.1, ((p.1.2.1, p.2.1), p.1.2.2.1))) := by fun_prop
  have r : Easy (fun p : P => (p.1.1, ((p.1.2.1, p.2.1), p.1.2.2.2))) := by fun_prop
  have keep : Easy (fun p : P => [p.2.2]) := by fun_prop
  exact Poly.choose (l.poly.compose walshRuntimeEndpointMatch_poly)
    (Poly.choose (r.poly.compose walshRuntimeEndpointMatch_poly) keep.poly (Easy.const []).poly)
    (Easy.const []).poly

private def runtimeCharged (p : Tally × WalshLiveVisitInput) : List HermiteFraction :=
  (polyPush runtimeRouteKeep ((p.1, p.2.1), walshTagChargedRows hermiteFractionZero
    (walshChargedCoeffTableWire p.2.2.1, p.2.2.2))).flatten

private theorem runtimeCharged_poly : Poly runtimeCharged := by
  let P := Tally × WalshLiveVisitInput
  have geom : Easy (fun p : P => (p.1,p.2.1)) := by fun_prop
  have unary : Easy (fun p : P => p.2.2.1) := by fun_prop
  have desc : Easy (fun p : P => p.2.2.2) := by fun_prop
  have scan := (Poly.push ([], ([], ([], []))) ([], hermiteFractionZero) runtimeRouteKeep_poly).compose
    Easy.flatten.poly
  exact (geom.poly.pair (((unary.poly.compose walshChargedCoeffTableWire_poly).pair desc.poly).compose
    (walshTagChargedRows_poly _))).compose scan

private def runtimeFreePairs (p : Tally × (Word × (Word × Word))) : List (Word × Word) :=
  (cutLists (ruler p.2.1, zipSafe [] []
    (walshRuntimeChunks (p.1, (p.2.1, p.2.2.1)),
     walshRuntimeChunks (p.1, (p.2.1, p.2.2.2))))).1

private theorem runtimeFreePairs_poly : Poly runtimeFreePairs := by
  let P := Tally × (Word × (Word × Word))
  have x : Easy (fun p : P => (p.1, (p.2.1, p.2.2.1))) := by fun_prop
  have y : Easy (fun p : P => (p.1, (p.2.1, p.2.2.2))) := by fun_prop
  have ruler' : Easy (fun p : P => ruler p.2.1) := by fun_prop
  have zip := ((x.poly.compose walshRuntimeChunks_poly).pair
    (y.poly.compose walshRuntimeChunks_poly)).compose (Easy.zipSafe ([] : Word) []).poly
  exact (ruler'.poly.pair zip).compose ((easy_cut Easy.identity).fstCompose).poly

private def runtimeFreeDistance (p : Tally × (Word × (Word × Word))) : Tally :=
  ((runtimeFreePairs p).filter (fun x => !walshEqualLengthWordTest x)).map fun _ => ()

private theorem runtimeFreeDistance_poly : Poly runtimeFreeDistance := by
  have test := walshEqualLengthWordTest_poly.compose Iter.negate.poly
  have ticks : Easy (fun xs : List (Word × Word) => xs.map (fun _ => ())) := by fun_prop
  exact (runtimeFreePairs_poly.compose (Poly.filter _ test)).compose ticks.poly

private def runtimeFree (p : Tally × WalshLiveVisitInput) : List HermiteFraction :=
  let dist := runtimeFreeDistance (p.1, (p.2.1.1.map (fun _ => false), p.2.1.2))
  bif walshOddTally dist then [walshFreeCoeffWordWire (p.2.2.1, dist)] else []

private theorem runtimeFree_poly : Poly runtimeFree := by
  let P := Tally × WalshLiveVisitInput
  have prep : Easy (fun p : P => (p.1, (p.2.1.1.map (fun _ => false), p.2.1.2))) := by fun_prop
  have geo : Easy (fun p : P => p.2.2.1) := by fun_prop
  have emit : Poly (fun p : (Tally × Tally) × Tally =>
      bif walshOddTally p.2 then [walshFreeCoeffWordWire p] else []) :=
    Poly.choose (Easy.snd.poly.compose walshOddTally_poly)
      (walshFreeCoeffWordWire_poly.compose (by fun_prop : Easy (fun x : HermiteFraction => [x])).poly)
      (Easy.const []).poly
  exact (geo.poly.pair (prep.poly.compose runtimeFreeDistance_poly)).compose emit

/-- Uniform visit scan: a single polynomial command emits both ordered visit
streams for every runtime letter width. -/
def walshRuntimeVisitBank (p : Tally × WalshLiveVisitInput) : List HermiteFraction :=
  runtimeCharged p ++ runtimeFree p

theorem walshRuntimeVisitBank_poly : Poly walshRuntimeVisitBank :=
  runtimeCharged_poly.app runtimeFree_poly

theorem walshRuntimeVisitBank_eq (b : ℕ) (p : WalshLiveVisitInput) :
    walshRuntimeVisitBank (tally b, p) = walshLiveVisitBank b p := rfl

/-- Once the descriptor packet is generated, the remainder of the visit
producer costs only a fixed polynomial in the wire scale, with no live-record
extent in its parameter. -/
theorem walshVisitBankPad_scan_budget :
    ∃ C d : ℕ,
      let P := (k : ℕ) × WalshPieceEndpoints k
      let B (p : P) := C*(walshWireScale p.1+1)^d
      BoundedTask B B
        (fun p : P => send (tally (walshAlphabetExponent p.1), walshLiveVisitPacket p.1 p.2))
        (fun p => send (walshPieceBank p.1 p.2, walshPieceSpectator p.1)) := by
  let P := (k : ℕ) × WalshPieceEndpoints k
  let W := Tally × WalshLiveVisitInput
  let arg (p : P) : W := (tally (walshAlphabetExponent p.1), walshLiveVisitPacket p.1 p.2)
  have padArgs : Easy (fun p : W => p.2.2.1.2) := by fun_prop
  have fillPad := padArgs.compose walshSpectatorWire_easy
  have both := walshRuntimeVisitBank_poly.pair fillPad.poly
  obtain ⟨_, dom, run⟩ := both
  have dh := (dom.map arg).sub walshLiveVisitPacket_size_dom
  obtain ⟨d,C,h⟩ := dh.add walshLiveVisitPacket_size_dom
  refine ⟨C,d,?_⟩
  have bound := ((BoundedTask.of_time run).on arg).mono
    (fun p => (Nat.le_add_right ..).trans (h p))
    (fun p => (Nat.add_comm ..).le.trans (h p))
  refine bound.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
  intro p
  change send (walshRuntimeVisitBank (arg p), walshSpectatorWire (tally
    (walshRectangleWordWidth (walshHalfLabels p.1)))) = _
  dsimp only [arg]
  rw [walshRuntimeVisitBank_eq, walshLiveVisitBank_piece, walshSpectatorWire_eq]

/-- From unary address width and the live endpoint words, emit the exact
routed visit bank. The command is uniform in the address width; no candidate
rows, coefficient tables, or letter-width-specific programs are supplied. -/
theorem walshRuntimeVisitBankPad_budget :
    ∃ C d : ℕ,
      let I := (k : ℕ) × WalshPieceEndpoints k
      let B (p : I) := C*(walshWireScale p.1+1)^d
      BoundedTask B B
        (fun p : I => send (tally p.1, walshPieceEndpointWords p.1 p.2))
        (fun p => send (walshPieceBank p.1 p.2, walshPieceSpectator p.1)) := by
  let I := (k : ℕ) × WalshPieceEndpoints k
  let scale (p : I) := walshWireScale p.1
  obtain ⟨A,a,prepare⟩ := walshLiveVisitPrepareWidth_budget
  obtain ⟨B,b,scan⟩ := walshVisitBankPad_scan_budget
  have hA : Dom scale (fun p => A*(scale p+1)^a) := ⟨a,A,fun _ => le_rfl⟩
  have hB : Dom scale (fun p => B*(scale p+1)^b) := ⟨b,B,fun _ => le_rfl⟩
  obtain ⟨d,C,h⟩ := hA.add hB
  refine ⟨C,d,(prepare.compose scan).mono h ?_⟩
  intro p
  exact (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)).trans (h p)

theorem walshRuntimeVisitBankPad_bounded :
    ∃ time space, BoundedTask time space
      (fun p : (k : ℕ) × WalshPieceEndpoints k =>
        send (tally p.1, walshPieceEndpointWords p.1 p.2))
      (fun p => send (walshPieceBank p.1 p.2, walshPieceSpectator p.1)) := by
  obtain ⟨_, _, run⟩ := walshRuntimeVisitBankPad_budget
  exact ⟨_, _, run⟩

theorem walshRuntimeVisitBank_bounded :
    ∃ time space, BoundedTask time space
      (fun p : (k : ℕ) × WalshPieceEndpoints k =>
        send (tally p.1, walshPieceEndpointWords p.1 p.2))
      (fun p => send (walshPieceBank p.1 p.2)) := by
  obtain ⟨_, _, producer⟩ := walshRuntimeVisitBankPad_bounded
  exact ⟨_, _, producer.compose (BoundedTask.of_time (Easy.fst.on
    (fun p : (k : ℕ) × WalshPieceEndpoints k => (walshPieceBank p.1 p.2, walshPieceSpectator p.1))))⟩

/-- Emit the exact ordered visit bank and the padded addressed coefficient
row, preserving the live records for the following piece stage. It reads
only the unary address width, endpoint words, and unary record extent. -/
theorem walshRuntimeVisitRow_live {I : Type} (k n : I → ℕ)
    (e : ∀ i, WalshPieceEndpoints (k i)) (records : I → Tree) :
    ∃ C d : ℕ,
      let B (i : I) := C*(walshWireScale (k i)+1)^d
      let Q (i : I) := walshPieceBank (k i) (e i)
      let pad (i : I) := walshPieceSpectator (k i)
      let rowFee (i : I) := 2 * size (pad i, (tally (n i), Q i)) +
        (n i + 1) * (size (pad i) + 1)
      BoundedTask (fun i => B i + rowFee i)
        (fun i => B i + rowFee i + (records i).count)
        (fun i => .fork (send ((tally (k i), walshPieceEndpointWords (k i) (e i)),
          tally (n i))) (records i))
        (fun i => .fork (send (Q i,
          List.ofFn (walshPieceRecordCoeff (k i) (e i) (n i)))) (records i)) := by
  obtain ⟨C, d, bank⟩ := walshRuntimeVisitBankPad_budget
  refine ⟨C, d, ?_⟩
  intro B Q pad rowFee
  let P := (List HermiteFraction × HermiteFraction) × Tally
  let arg (i : I) : P := ((Q i, pad i), tally (n i))
  let rowArg (i : I) : WalshDynamicRouteInput := ((arg i).1.2, ((arg i).2, (arg i).1.1))
  have toRow : Easy (fun p : P => (p.1.2, (p.2, p.1.1))) := by fun_prop
  have reorder := BoundedTask.of_time (toRow.on arg)
  have row := walshDynamicCoeffRow_linear.on rowArg
  have build := (bank.on (fun i : I => ⟨k i, e i⟩)).left (fun i => send (tally (n i)))
  have run := ((build.compose reorder).compose row).left records
  have pay (i : I) :
      size (arg i) = size (rowArg i) ∧ size (tally (n i)) ≤ size (rowArg i) ∧
        walshCoeffRowBudget (rowArg i) ≤ size (rowArg i) + (n i + 1) * (size (pad i) + 1) := by
    refine ⟨?_, ?_, ?_⟩
    · change size ((Q i, pad i), tally (n i)) = size (pad i, (tally (n i), Q i))
      simp only [size_prod]; omega
    · change size (tally (n i)) ≤ size (pad i, (tally (n i), Q i))
      simp only [size_prod]; omega
    · apply Nat.add_le_add_left
      apply Nat.mul_le_mul_right
      change (tally (n i)).length - (Q i).length + 1 ≤ n i + 1
      rw [tally_length]
      omega
  refine (run.mono ?_ ?_).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
  · intro i
    have h := pay i
    change B i + size (arg i) + walshCoeffRowBudget (rowArg i) ≤ _
    change _ ≤ B i + (2 * size (rowArg i) + (n i + 1) * (size (pad i) + 1))
    omega
  · intro i
    have h := pay i
    change max (max (B i + size (tally (n i))) (size (arg i) + size (arg i)))
      (walshCoeffRowBudget (rowArg i)) + (records i).count ≤ _
    change _ ≤ B i + (2 * size (rowArg i) + (n i + 1) * (size (pad i) + 1)) + (records i).count
    simp only [max_le_iff, Nat.add_le_add_iff_right]
    omega
  · intro i
    change Tree.fork (send (Q i, walshDynamicCoeffRow (rowArg i))) (records i) = _
    dsimp only [rowArg, arg, Q, pad]
    rw [walshDynamicCoeffRow_spec]

/-- Eliminates the data-dependent bank size from the local charge. The
multiplicative fee on the record extent uses only the actual coefficient word
width, not the address width or a polynomial in the extent. -/
theorem walshRuntimeVisitRow_geometry {I : Type} (k n : I → ℕ)
    (e : ∀ i, WalshPieceEndpoints (k i)) (records : I → Tree) :
    ∃ C d : ℕ,
      let cost (i : I) := C*(walshWireScale (k i)+1)^d +
        (n i+1)*(4*walshRectangleWordWidth (walshHalfLabels (k i))+10)
      BoundedTask cost (fun i => cost i + (records i).count)
        (fun i => .fork (send ((tally (k i), walshPieceEndpointWords (k i) (e i)), tally (n i)))
          (records i))
        (fun i => .fork (send (walshPieceBank (k i) (e i),
          List.ofFn (walshPieceRecordCoeff (k i) (e i) (n i)))) (records i)) := by
  let P := (k : ℕ) × WalshPieceEndpoints k
  let arg (p : P) := (tally (walshAlphabetExponent p.1), walshLiveVisitPacket p.1 p.2)
  let scale (i : I) := walshWireScale (k i)
  let Q (i : I) := walshPieceBank (k i) (e i)
  let W (i : I) := walshRectangleWordWidth (walshHalfLabels (k i))
  let pad (i : I) := walshPieceSpectator (k i)
  have hsize := (walshRuntimeVisitBank_poly.length.map arg).sub walshLiveVisitPacket_size_dom
  have bankDom : Dom scale (fun i => size (Q i)) := by
    apply (hsize.map (fun i : I => (⟨k i,e i⟩ : P))).mono
    intro i
    dsimp only [arg, Q]
    rw [walshRuntimeVisitBank_eq, walshLiveVisitBank_piece]
  have widthDom : Dom scale W := (Dom.base scale).mono (fun i =>
    (walshWordWidth_le_batch (k i)).trans (Nat.le_add_right ..))
  have padSize (i : I) : size (pad i) = 4*W i+5 := by
    change size ((false, phrase (W i) 0), phrase (W i) 1) = _
    rw [size_prod]
    change size ((false, phrase (W i) 0) : OAI.Computability.IntegerMultiplication.Grid.S) +
      size (phrase (W i) 1) + 1 = _
    rw [OAI.Computability.IntegerMultiplication.Grid.sign_area, size_word]
    change 2 * (phrase (W i) 0).length + 3 + (2 * (phrase (W i) 1).length + 1) + 1 = _
    simp only [phrase_length]; omega
  have padDom : Dom scale (fun i => size (pad i)) := by
    apply (((Dom.const scale 4).mul widthDom).add (Dom.const scale 5)).mono
    intro i; exact (padSize i).le
  obtain ⟨A,a,run⟩ := walshRuntimeVisitRow_live k n e records
  have hA : Dom scale (fun i => A*(scale i+1)^a) := ⟨a,A,fun _ => le_rfl⟩
  obtain ⟨d,C,cap⟩ := hA.add (((Dom.const scale 2).mul (padDom.add bankDom)).add (Dom.const scale 2))
  refine ⟨C,d,run.mono ?_ ?_⟩
  all_goals
    intro i
    have h : A*(scale i+1)^a + (2*(size (pad i)+size (Q i))+2) ≤ C*(scale i+1)^d := cap i
    have sz : size (pad i, (tally (n i), Q i)) = size (pad i) + size (Q i) + 2*n i+3 := by
      change size (pad i) + (size (tally (n i)) + size (Q i) + 1) + 1 = _
      rw [size_tally, tally_length]; omega
    have linear : 2*(2*n i+3) + (n i+1)*(size (pad i)+1) =
        (n i+1)*(4*W i+10) + 2 := by rw [padSize]; ring
    have fee : A*(scale i+1)^a + (2 * size (pad i, (tally (n i), Q i)) +
        (n i+1)*(size (pad i)+1)) ≤ C*(scale i+1)^d + (n i+1)*(4*W i+10) := by
      rw [sz]
      have e₁ : 2 * (size (pad i) + size (Q i) + 2*n i + 3) =
        2*(size (pad i)+size (Q i)) + 2*(2*n i+3) := by ring
      rw [e₁, Nat.add_assoc _ (2*(2*n i+3)), linear]
      omega
    first | exact fee | exact Nat.add_le_add_right fee (records i).count

open Filter in
/-- The per-record charge of the actual routing command is subpower in the
address width, while the setup term is polynomial in address width alone. -/
theorem walshRuntimeVisitRow_cost_eventually (C d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
      ((C*(walshWireScale k+1)^d + (n+1)*(4*walshRectangleWordWidth (walshHalfLabels k)+10) : ℕ) : ℝ) ≤
        C*((2*k+1 : ℕ) : ℝ)^d + ((n+1 : ℕ) : ℝ)*(k : ℝ)^ε := by
  have hlarge := (tendsto_rpow_atTop (show 0 < ε/2 by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [walshBatchWidth_pow_fits 1, walshBatchWidth_pow_subpower 1 (show 0 < ε/2 by positivity),
    hlarge.eventually_ge_atTop 14, eventually_ge_atTop (1 : ℕ)] with k hfit hsub h14 hk
  intro n
  have hb : walshBatchWidth k ≤ k := by
    have hf : walshBatchWidth k ≤ (Nat.log 2 k + 1) * walshBatchWidth k :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    rw [pow_one] at hfit
    exact hf.trans (hfit.trans (Nat.div_le_self _ _))
  have hs : C*(walshWireScale k+1)^d ≤ C*(2*k+1)^d := by
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    unfold walshWireScale
    omega
  have hcoeff : 4*walshRectangleWordWidth (walshHalfLabels k)+10 ≤ 14*walshBatchWidth k := by
    have := walshWordWidth_le_batch k
    have := walshBatchWidth_pos k
    omega
  have hpow : (k:ℝ)^(ε/2) * (k:ℝ)^(ε/2) = (k:ℝ)^ε := by
    rw [← Real.rpow_add (by positivity : (0:ℝ) < k), add_halves]
  have hcoeff' : ((4*walshRectangleWordWidth (walshHalfLabels k)+10 : ℕ) : ℝ) ≤ (k:ℝ)^ε := by
    have hcast : ((4*walshRectangleWordWidth (walshHalfLabels k)+10 : ℕ) : ℝ) ≤ 14*(walshBatchWidth k : ℝ) := by
      exact_mod_cast hcoeff
    rw [pow_one] at hsub
    exact hcast.trans ((mul_le_mul h14 hsub (Nat.cast_nonneg _) (by positivity)).trans_eq hpow)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul]
  exact add_le_add (by exact_mod_cast hs) (mul_le_mul_of_nonneg_left hcoeff' (Nat.cast_nonneg _))

end RuntimeWidth

end AdaptiveTape

#print axioms AdaptiveTape.walshLiveVisitPrepareWidth_budget
#print axioms AdaptiveTape.walshLiveVisitPacket_size_dom
#print axioms AdaptiveTape.walshVisitBankPad_scan_budget
#print axioms AdaptiveTape.walshRuntimeVisitRow_cost_eventually
#print axioms AdaptiveTape.walshRuntimeVisitRow_geometry
#print axioms AdaptiveTape.walshRuntimeVisitRow_live
#print axioms AdaptiveTape.walshRuntimeVisitBankPad_budget
#print axioms AdaptiveTape.walshRuntimeVisitBankPad_bounded
#print axioms AdaptiveTape.walshRuntimeVisitBank_bounded
#print axioms AdaptiveTape.walshRuntimeVisitBank_poly
#print axioms AdaptiveTape.walshRuntimeVisitBank_eq
#print axioms AdaptiveTape.walshRuntimeEndpointMatch_poly
#print axioms AdaptiveTape.walshRuntimeEndpointMatch_eq
#print axioms AdaptiveTape.walshLiveVisitPrepare_bounded
#print axioms AdaptiveTape.walshLiveVisitPrepare_live
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

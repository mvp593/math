/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrideHeader
import AdaptiveNativeStrideAssembly

set_option maxHeartbeats 1000000

/-! # Full label controls from the stock stride input, in linear volume price

From the actual packet ABI (`abiInput j` for a `StrideStage`) compute the
*full* five-tally `labelFullControls j.1` — `(q, u, zeroW, P, W)` with
`W = liveWidthStock p b` — in one bounded command priced linearly in
packet volume, parking the untouched packet input in front of the rows.

Route: `abiInput_bounded` rebrackets the ABI into `strideInput` (the stock
value `stock j`), then a priced value stage on `StrideAssemblyInput`:
`(q, u)` by the linear-mul leaves, `zeroW` by the head-row peek
(`bankZeroTally ∘ decodeRowsOnly`), `P = roomTally (shape P)` by
`roomTally_linear_bounded` at the packet P-shape (admissibility gives
`2 ≤ len`), and `W = linearTallyMul (tallyPow b, tailTallyOf ·)` by
`powLeaf` at `b` times the priced tail chain.  The pricing discipline
mirrors the (private) `Fits` assembly of `AdaptiveNativeStrideAssembly`,
with the budget extended by the P-room, zero-peek, width and `2^b` terms.
No forwarding gather is run. -/
namespace AdaptiveTape.NativeStrideFullHeader

open AdaptiveTape.NativeStrideHeader
open AdaptiveTape.NativeStrideAssemblyPrice
open AdaptiveTape.NativeStrideGather
open AdaptiveTape.NativeStrideInputABI
open AdaptiveTape.NativeStrideStock
open AdaptiveTape.NativeStrideSize
open AdaptiveTape.NativeRoomDomain
open AdaptiveTape.NativeGatherVolumeClosure
open AdaptiveTape.NativeCompactLabelGeometry
open AdaptiveTape.NativeLabelControls
open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.NativePacketFlatRead
open AdaptiveTape.NativeZeroControl
open AdaptiveTape.NativeLinearMulJoin (linearTallyMul linearTallyMul_tally)
open AdaptiveTape.NativeLinearMul (linearMulTally linearMulTally_tally)
open AdaptiveTape.InterchangeFrameExec.WideRectBridge
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.AdaptivePacketNative
open OAI.Computability.NearSquareRoot.Space

variable {cutoff parameter : ℕ}

/-- The zero-width peek on an assembly input value: decode the encoded
rows (whole records, stock order) and tally the head row's length. -/
def zOf (w : StrideAssemblyInput) : Tally :=
  bankZeroTally (decodeRowsOnly w.2)

/-- The live width tally on an assembly input: `2^b * S0` by the power
leaf at `b` times the priced tail tally. -/
def widthOf (w : StrideAssemblyInput) : Tally :=
  linearTallyMul (tallyPow w.1.2.1, tailTallyOf w.1)

/-- The prefix-count tally on an assembly input: `roomTally (shape P)`. -/
def roomPOf (w : StrideAssemblyInput) : Tally :=
  roomTally w.1.2.2.2.1

/-- Rooms hypothesis extended with the P-shape (the stock `Rooms` of the
stride assembly covers only G and B). -/
def RoomsFull (w : StrideAssemblyInput) : Prop :=
  (∀ t ∈ w.1.2.2.2.1, 2 ≤ t.length) ∧
  (∀ t ∈ w.1.2.2.2.2.1, 2 ≤ t.length) ∧
  (∀ t ∈ w.1.2.2.2.2.2, 2 ≤ t.length)

/-- Materialisation budget: the stride assembly budget plus the new
P-room, zero-peek, width and `2^b` terms. -/
def budgetB (w : StrideAssemblyInput) : ℕ :=
  assemblyMatSize w + size (roomPOf w) + size (zOf w) +
    size (widthOf w) + size (tallyPow w.1.2.1)

/-- The full five-tally controls computed from an assembly input value. -/
def fullOf (w : StrideAssemblyInput) : ForwardControls :=
  (linearMulTally w.1.1.1,
    linearMulTally (linearMulTally w.1.1.2, tailTallyOf w.1),
    zOf w, roomPOf w, widthOf w)

/-- The preserved packet component: description tree and encoded rows,
passed through untouched. -/
def packOf (w : StrideAssemblyInput) : Tree × List (List Tally) :=
  (send w.1.2.2, w.2)

/-!## Size lemmas for the peek -/

theorem two_mul_length_add_one_le_size_tallyList :
    ∀ (row : List Tally), 2 * row.length + 1 ≤ size row := by
  intro row
  induction row with
  | nil => simp
  | cons t ts ih =>
    rw [size_cons, size_tally]
    simp only [List.length_cons]
    omega

theorem zOf_size_le (w : StrideAssemblyInput) : size (zOf w) ≤ size w := by
  have hhead : 2 * (bankZeroTally (decodeRowsOnly w.2)).length + 1 ≤
      size w.2 := by
    cases hrows : w.2 with
    | nil => simp [decodeRowsOnly, bankZeroTally_length]
    | cons row rs =>
      have hlen : (decodeRowsOnly (row :: rs)).headD [] =
          row.map (OAI.Computability.NearSquareRoot.InterchangeBeadConvert.readTally) := rfl
      have h1 := two_mul_length_add_one_le_size_tallyList row
      have hsz : size (row :: rs) = size row + size rs + 1 :=
        size_cons row rs
      rw [bankZeroTally_length, hlen]
      simp only [List.length_map]
      omega
  have hw : size w.2 ≤ size w := by
    have hexp : size w = size w.1 + (size w.2 + 1) := size_prod w
    omega
  have hexp : size w = size w.1 + (size w.2 + 1) := size_prod w
  have hle2 : size (bankZeroTally (decodeRowsOnly w.2)) =
      2 * (bankZeroTally (decodeRowsOnly w.2)).length + 1 := size_tally _
  show size (bankZeroTally (decodeRowsOnly w.2)) ≤ size w
  rw [hle2]
  omega

/-!## Priced assembly (mirrors the private `Fits` of StrideAssembly) -/

private def FitsB {Y : Type} [Codec Y] (f : StrideAssemblyInput → Y) :=
  ∃ C : ℕ, ∃ t r, BoundedTask t r send (fun w => send (f w)) ∧
    ∀ w, RoomsFull w → t w + r w + size (f w) ≤ C * (budgetB w + 1)

namespace FitsB
variable {Y Z : Type} [Codec Y] [Codec Z] {f : StrideAssemblyInput → Y} {g : StrideAssemblyInput → Z}

private theorem proj (hf : Easy f) (hs : ∀ w, size (f w) ≤ size w) : FitsB f := by
  refine ⟨4,_,_,BoundedTask.of_time hf,fun w _ => ?_⟩
  change size w + (size w + size w) + size (f w) ≤ _
  have := hs w
  have hB : size w + 1 ≤ budgetB w + 1 := by
    have h := assemblyMatSize_ge_input w
    unfold budgetB; omega
  omega

private theorem pair (hf : FitsB f) (hg : FitsB g) : FitsB (fun w => (f w, g w)) := by
  obtain ⟨C,t,r,a,ha⟩ := hf
  obtain ⟨D,u,s,b,hb⟩ := hg
  refine ⟨20*(C+D+1),_,_,boundedTask_pair_bounded a b,fun w hw => ?_⟩
  have h := ha w hw
  have j := hb w hw
  have k : size w + 1 ≤ budgetB w + 1 := by
    have h1 := assemblyMatSize_ge_input w
    unfold budgetB; omega
  rw [size_prod (f w,g w),Nat.mul_assoc 20,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  dsimp only
  omega

private theorem leaf (hf : FitsB f) {F : Y → Z} {t r : Y → ℕ}
    (h : BoundedTask t r send (fun y => send (F y)))
    (hr : ∀ w, RoomsFull w → t (f w) + r (f w) ≤ 1000 * (size (f w) + size (F (f w)) + 1))
    (ho : ∀ w, size (F (f w)) ≤ budgetB w) : FitsB (fun w => F (f w)) := by
  obtain ⟨C,u,s,a,ha⟩ := hf
  refine ⟨1001*(C+1),_,_,a.compose (h.on f),fun w hw => ?_⟩
  have h1 := ha w hw
  have h2 := hr w hw
  have h3 : size (F (f w)) + 1 ≤ budgetB w + 1 := Nat.succ_le_succ (ho w)
  change u w + t (f w) + max (s w) (r (f w)) + size (F (f w)) ≤ _
  rw [Nat.mul_assoc 1001,Nat.add_mul,Nat.one_mul]
  omega

private theorem power {a : StrideAssemblyInput → Tally} (h : FitsB a)
    (ho : ∀ w, size (tallyPow (a w)) ≤ budgetB w) : FitsB (fun w => tallyPow (a w)) := by
  refine h.leaf powLeaf_bounded (fun w _ => ?_) ho
  have := powLeaf_time_le (a w)
  have := powLeaf_space_le (a w)
  omega

private theorem room {a : StrideAssemblyInput → List Tally} (h : FitsB a)
    (hs : ∀ w, RoomsFull w → ∀ t ∈ a w, 2 ≤ t.length)
    (ho : ∀ w, size (roomTally (a w)) ≤ budgetB w) : FitsB (fun w => roomTally (a w)) := by
  obtain ⟨t,r,task,ht,hr⟩ := roomTally_linear_bounded
  refine h.leaf task (fun w hw => ?_) ho
  exact (Nat.add_le_add (ht _ (hs w hw)) (hr _ (hs w hw))).trans (by omega)

private theorem mul {a b : StrideAssemblyInput → Tally} (h : FitsB a) (j : FitsB b)
    (ho : ∀ w, size (linearTallyMul (a w,b w)) ≤ budgetB w) :
    FitsB (fun w => linearTallyMul (a w,b w)) := by
  obtain ⟨t,r,task,ht,hr⟩ := mulLeaf_bounded_ex
  refine (h.pair j).leaf task (fun w _ => ?_) ho
  exact (Nat.add_le_add (ht _) (hr _)).trans (by omega)

private theorem product {a : StrideAssemblyInput → Tally × Tally} (h : FitsB a)
    (ho : ∀ w, size (linearMulTally (a w)) ≤ budgetB w) :
    FitsB (fun w => linearMulTally (a w)) := by
  refine h.leaf linearMulLeaf_bounded (fun w _ => ?_) ho
  have := linearMulLeaf_time_le (a w)
  change _ + (size (a w) + _) ≤ _
  omega
end FitsB

private theorem fullFits : FitsB fullOf ∧ FitsB packOf := by
  have n : FitsB (fun w => w.1.2.2.1) := FitsB.proj (by fun_prop) (by intro w; simp only [size_prod]; omega)
  have sub : FitsB (fun w => tallySub (w.1.2.2.1,w.1.2.1)) := by
    refine FitsB.proj (Easy.compose (by fun_prop) tallySub_easy) ?_
    intro w
    have e := tallySub_tally w.1.2.2.1.length w.1.2.1.length
    rw [recover_tally,recover_tally] at e
    rw [e]; simp only [size_prod,size_tally,tally_length]; omega
  have g : FitsB (fun w => w.1.2.2.2.2.1) := FitsB.proj (by fun_prop) (by intro w; simp only [size_prod]; omega)
  have b : FitsB (fun w => w.1.2.2.2.2.2) := FitsB.proj (by fun_prop) (by intro w; simp only [size_prod]; omega)
  have sP : FitsB (fun w => w.1.2.2.2.1) := FitsB.proj (by fun_prop) (by intro w; simp only [size_prod]; omega)
  have gb := g.room (fun _ h => h.2.1) (by intro w; unfold budgetB assemblyMatSize; omega)
  have bb := b.room (fun _ h => h.2.2) (by intro w; unfold budgetB assemblyMatSize; omega)
  have pP := sP.room (fun _ h => h.1) (by intro w; unfold budgetB roomPOf at *; omega)
  have pn := n.power (by intro w; unfold budgetB assemblyMatSize; omega)
  have ps := sub.power (by intro w; unfold budgetB assemblyMatSize; omega)
  have a1 := pn.mul bb (by intro w; unfold budgetB assemblyMatSize; omega)
  have a2 := gb.mul a1 (by intro w; unfold budgetB assemblyMatSize; omega)
  have tail : FitsB (fun w => tailTallyOf w.1) := ps.mul a2 (by intro w; unfold budgetB assemblyMatSize tailTallyOf; omega)
  have hbt : FitsB (fun w => w.1.2.1) := FitsB.proj (by fun_prop) (by intro w; simp only [size_prod]; omega)
  have powb := hbt.power (by intro w; unfold budgetB widthOf; omega)
  have widthf : FitsB widthOf :=
    powb.mul tail (by intro w; unfold budgetB widthOf; omega)
  have q1 : FitsB (fun w => w.1.1.1) := FitsB.proj (by fun_prop) (by intro w; simp only [size_prod]; omega)
  have j1 : FitsB (fun w => w.1.1.2) := FitsB.proj (by fun_prop) (by intro w; simp only [size_prod]; omega)
  have qf := q1.product (by intro w; unfold budgetB assemblyMatSize; omega)
  have jf := j1.product (by intro w; unfold budgetB assemblyMatSize; omega)
  have uf : FitsB (fun w => linearMulTally (linearMulTally w.1.1.2, tailTallyOf w.1)) :=
    (jf.pair tail).product (by intro w; unfold budgetB assemblyMatSize; omega)
  have zf : FitsB zOf := FitsB.proj
    ((Easy.snd.compose decodeRowsOnly_easy).compose bankZeroTally_easy) zOf_size_le
  have full : FitsB fullOf :=
    qf.pair (uf.pair (zf.pair (pP.pair widthf)))
  have pack : FitsB packOf := FitsB.proj (by
    have h1 : Easy (fun w : StrideAssemblyInput => w.1.2.2) := by fun_prop
    have h2 : Easy (fun w : StrideAssemblyInput => (send w.1.2.2, w.2)) :=
      h1.pair (by fun_prop)
    exact h2) (by
    intro w
    have hexp : size w = size w.1 + (size w.2 + 1) := size_prod w
    have hexp1 : size w.1 = size w.1.1 + (size w.1.2 + 1) := size_prod w.1
    have hexp2 : size w.1.2 = size w.1.2.1 +
        (size w.1.2.2 + 1) := size_prod w.1.2
    have h3 : size w.1.2.2 = size w.1.2.2.1 +
        (size w.1.2.2.2 + 1) := size_prod w.1.2.2
    have h4 : size w.1.2.2.2 = size w.1.2.2.2.1 +
        (size w.1.2.2.2.2 + 1) := size_prod w.1.2.2.2
    show size (send w.1.2.2, w.2) ≤ size w
    have hpair : size (send w.1.2.2, w.2) =
        size (send w.1.2.2) + (size w.2 + 1) := size_prod _
    have hsend : size (send w.1.2.2) = size w.1.2.2 := rfl
    rw [hpair]
    omega)
  exact ⟨full, pack⟩

/-!## The stock value: computed controls are exactly `labelFullControls` -/

theorem fullOf_stock (j : StrideStage cutoff parameter) :
    fullOf (stock j) = labelFullControls j.1 := by
  have hne : 0 < j.1.packet.1.rows.count :=
    Nat.pos_of_ne_zero (by
      rw [← flatRows_length]
      exact flatRows_length_ne_zero j.1.packet.1 j.1.fragment
        j.1.fragmentFits ⟨j.2, j.1.fragmentFits⟩)
  have hq : linearMulTally (stock j).1.1.1 = (labelHeaderControls j.1).1 :=
    compactLabelPair_fst j.1
  have htail : tailTallyOf (stock j).1 =
      tally (tailCount j.1.packet.1 j.1.fragment) :=
    tailTallyOf_live j.1.packet.1 j.1.fragment _
  have hJ : linearMulTally (stock j).1.1.2 = labelStrideTally j.1 :=
    compactLabelPair_snd j.1
  have hu : linearMulTally (linearMulTally (stock j).1.1.2, tailTallyOf (stock j).1) =
      (labelHeaderControls j.1).2.1 := by
    rw [hJ, htail]
    simp [labelStrideTally, labelHeaderControls, linearMulTally_tally]
  have hz : zOf (stock j) = tally j.1.packet.1.w := by
    show bankZeroTally (decodeRowsOnly (bitRows j.1.packet.1)) = _
    rw [decodeRowsOnly_bitRows]
    exact bankZeroTally_flatRows j.1.packet.1 hne
  have hP : roomPOf (stock j) = tally (prefixCount j.1.packet.1) := by
    show roomTally (shape j.1.packet.1.P) = _
    rw [room_shape]
    congr 1
    unfold prefixCount
    exact (OAI.Computability.IntegerMultiplication.Strip.Dims.space j.1.packet.1.P).symm
  have hW : widthOf (stock j) = tally (liveWidthStock j.1.packet.1 j.1.fragment) := by
    unfold widthOf stock
    rw [tallyPow_eq, tailTallyOf_live j.1.packet.1 j.1.fragment _,
      linearTallyMul_tally]
    congr 1
    unfold liveWidthStock middleExtent
    ring
  unfold fullOf
  rw [hq, hu, hz, hP, hW]
  rw [labelFullControls_eq]
  simp [labelHeaderControls]

theorem packOf_stock (j : StrideStage cutoff parameter) :
    packOf (stock j) = encodedPair j.1.packet.1 := by
  have hdesc : j.1.packet.1.description = send (headerVal j.1.packet.1) := by
    simp only [headerVal,
      OAI.Computability.NearSquareRoot.InterchangeROMBinary.Packet.description,
      OAI.Computability.NearSquareRoot.InterchangeROMBinary.header, send_prod]
  show (send (headerVal j.1.packet.1), bitRows j.1.packet.1) = _
  rw [← hdesc]
  rfl

theorem stockRoomsFull (j : StrideStage cutoff parameter) :
    RoomsFull (stock j) :=
  ⟨two_le_length_shapeP _, two_le_length_shapeG _, two_le_length_shapeB _⟩

/-!## Budget on the stock input is linear in volume -/

theorem budgetB_stock_le (j : StrideStage cutoff parameter) :
    budgetB (stock j) ≤ 400 * (V j + 1) := by
  have hb : j.1.fragment ≤ j.1.packet.1.n := j.1.fragmentFits
  have hPpos : 0 < prefixCount j.1.packet.1 := prefixCount_pos j.1.packet.1
  have hVge : prefixCount j.1.packet.1 * liveWidthStock j.1.packet.1 j.1.fragment *
        (j.1.packet.1.w + 1) ≤ V j := by
    have hvol : AdaptivePacketDirect.volume j.1.packet.1 =
        j.1.packet.1.rows.count * (j.1.packet.1.w + 1) +
          j.1.packet.1.description.count := rfl
    show prefixCount j.1.packet.1 * liveWidthStock j.1.packet.1 j.1.fragment *
        (j.1.packet.1.w + 1) ≤ AdaptivePacketDirect.volume j.1.packet.1
    rw [hvol, stock_count_factor j.1.packet.1 j.1.fragment hb]
    exact Nat.le_add_right _ _
  have hPWV : prefixCount j.1.packet.1 *
        liveWidthStock j.1.packet.1 j.1.fragment ≤ V j :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hVge
  have hWV : liveWidthStock j.1.packet.1 j.1.fragment ≤ V j :=
    (Nat.le_mul_of_pos_left _ hPpos).trans hPWV
  have hPV : prefixCount j.1.packet.1 ≤ V j :=
    (Nat.le_mul_of_pos_right _ (liveWidthStock_pos j.1.packet.1 j.1.fragment
      ⟨j.2, hb⟩)).trans hPWV
  have hrowspos : 0 < j.1.packet.1.rows.count := by
    rw [stock_count_factor j.1.packet.1 j.1.fragment hb]
    exact Nat.mul_pos hPpos
      (liveWidthStock_pos j.1.packet.1 j.1.fragment ⟨j.2, hb⟩)
  have hwV : j.1.packet.1.w ≤ V j := by
    have hvol : AdaptivePacketDirect.volume j.1.packet.1 =
        j.1.packet.1.rows.count * (j.1.packet.1.w + 1) +
        j.1.packet.1.description.count := rfl
    show j.1.packet.1.w ≤ AdaptivePacketDirect.volume j.1.packet.1
    have h1 : j.1.packet.1.w + 1 ≤
        j.1.packet.1.rows.count * (j.1.packet.1.w + 1) :=
      Nat.le_mul_of_pos_left _ hrowspos
    rw [hvol] at *
    omega
  have h2bV : 2 ^ j.1.fragment ≤ V j := pow_fragment_le_volume j.1
  have h1 : assemblyMatSize (stock j) ≤ 300 * (V j + 1) :=
    assemblyMatSize_strideStage_le j
  have h2 : size (roomPOf (stock j)) ≤ 3 * (V j + 1) := by
    have e : roomPOf (stock j) = tally (prefixCount j.1.packet.1) := by
      show roomTally (shape j.1.packet.1.P) = _
      rw [room_shape]; congr 1; unfold prefixCount; exact (OAI.Computability.IntegerMultiplication.Strip.Dims.space _).symm
    rw [e, size_tally, tally_length]; omega
  have h3 : size (zOf (stock j)) ≤ 3 * (V j + 1) := by
    have hne : 0 < j.1.packet.1.rows.count := hrowspos
    have e : zOf (stock j) = tally j.1.packet.1.w := by
      show bankZeroTally (decodeRowsOnly (bitRows j.1.packet.1)) = _
      rw [decodeRowsOnly_bitRows]
      exact bankZeroTally_flatRows j.1.packet.1 hne
    rw [e, size_tally, tally_length]; omega
  have h4 : size (widthOf (stock j)) ≤ 3 * (V j + 1) := by
    have e : widthOf (stock j) =
        tally (liveWidthStock j.1.packet.1 j.1.fragment) := by
      unfold widthOf stock
      rw [tallyPow_eq, tailTallyOf_live j.1.packet.1 j.1.fragment _,
        linearTallyMul_tally]
      congr 1
      unfold liveWidthStock middleExtent
      ring
    rw [e, size_tally, tally_length]; omega
  have h5 : size (tallyPow (tally j.1.fragment)) ≤ 3 * (V j + 1) := by
    rw [tallyPow_eq, size_tally, tally_length]; omega
  have h5' : size (tallyPow (stock j).1.2.1) ≤ 3 * (V j + 1) := h5
  unfold budgetB
  omega

/-!## The full-control command -/

/-- **Full controls from the stock ABI in linear volume price.** From
`abiInput j` (compact factors, fragment tally, real packet input),
compute the full `labelFullControls j.1` — including the P tally
(`roomTally_linear_bounded` at `shape P`) and the live width tally
(`powLeaf` at `b` times `tailTallyOf`) — and park the untouched packet
input.  No forwarding gather. -/
theorem fullControls_fromABI :
    BoundedTask (V (cutoff := cutoff) (parameter := parameter)) V abiInput
      (fun j => Tree.fork (send (labelFullControls j.1))
        (AdaptivePacketNative.input j.1.packet.1)) := by
  obtain ⟨fullF, packF⟩ := fullFits
  obtain ⟨C,t,r,task,hfull⟩ := fullF
  obtain ⟨D,u,s,taskp,hpack⟩ := packF
  have hpair := boundedTask_pair_bounded task taskp
  have hstage := hpair.on (stock (cutoff := cutoff) (parameter := parameter))
  have hfin : ∀ j : StrideStage cutoff parameter,
      send (fullOf (stock j), packOf (stock j)) =
      Tree.fork (send (labelFullControls j.1))
        (AdaptivePacketNative.input j.1.packet.1) := by
    intro j
    rw [fullOf_stock, packOf_stock, nativeInput_eq]
    rw [send_prod]
  have htask : BoundedTask
      (fun j : StrideStage cutoff parameter => 8 * (size (stock j) + size (fullOf (stock j)) +
          size (packOf (stock j)) + 1) + 2 * t (stock j) + 2 * u (stock j) +
        2 * r (stock j) + 2 * s (stock j))
      (fun j : StrideStage cutoff parameter => 8 * (size (stock j) + size (fullOf (stock j)) +
          size (packOf (stock j)) + 1) + 2 * t (stock j) + 2 * u (stock j) +
        2 * r (stock j) + 2 * s (stock j))
      (fun j : StrideStage cutoff parameter => send (stock j))
      (fun j : StrideStage cutoff parameter => Tree.fork (send (labelFullControls j.1))
        (AdaptivePacketNative.input j.1.packet.1)) := by
    refine hstage.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hfin
  have hrun := (abiInput_bounded (cutoff := cutoff) (parameter := parameter)).compose htask
  refine hrun.bound (10000 * (C + D + 1)) (10000 * (C + D + 1)) ?_ ?_
  · intro j
    have hf := hfull (stock j) (stockRoomsFull j)
    have hp := hpack (stock j) (stockRoomsFull j)
    have hB := budgetB_stock_le j
    have hcount : (abiInput j).count ≤ 24 * (V j + 1) := abiInput_count_le_volume j
    have hsize : size (stock j) ≤ budgetB (stock j) + 1 := by
      have h1 := assemblyMatSize_ge_input (stock j)
      unfold budgetB; omega
    have hm : C * (budgetB (stock j) + 1) + D * (budgetB (stock j) + 1) ≤
        401 * ((C + D) * (V j + 1)) := by
      have g1 : C * (budgetB (stock j) + 1) ≤ (401 * C) * (V j + 1) := by
        have hle : budgetB (stock j) + 1 ≤ 401 * (V j + 1) := by omega
        calc C * (budgetB (stock j) + 1) ≤ C * (401 * (V j + 1)) :=
              Nat.mul_le_mul_left C hle
          _ = (401 * C) * (V j + 1) := by ring
      have g2 : D * (budgetB (stock j) + 1) ≤ (401 * D) * (V j + 1) := by
        have hle : budgetB (stock j) + 1 ≤ 401 * (V j + 1) := by omega
        calc D * (budgetB (stock j) + 1) ≤ D * (401 * (V j + 1)) :=
              Nat.mul_le_mul_left D hle
          _ = (401 * D) * (V j + 1) := by ring
      have e : (401 * C) * (V j + 1) + (401 * D) * (V j + 1) =
          401 * ((C + D) * (V j + 1)) := by ring
      omega
    have ebig : (10000 * (C + D + 1)) * (V j + 1) =
        10000 * ((C + D) * (V j + 1)) + 10000 * (V j + 1) := by ring
    change (abiInput j).count +
        (8 * (size (stock j) + size (fullOf (stock j)) +
          size (packOf (stock j)) + 1) + 2 * t (stock j) + 2 * u (stock j) +
        2 * r (stock j) + 2 * s (stock j)) + 1 ≤ _
    rw [ebig]
    omega
  · intro j
    have hf := hfull (stock j) (stockRoomsFull j)
    have hp := hpack (stock j) (stockRoomsFull j)
    have hB := budgetB_stock_le j
    have hcount : (abiInput j).count ≤ 24 * (V j + 1) := abiInput_count_le_volume j
    have hsize : size (stock j) ≤ budgetB (stock j) + 1 := by
      have h1 := assemblyMatSize_ge_input (stock j)
      unfold budgetB; omega
    have hm : C * (budgetB (stock j) + 1) + D * (budgetB (stock j) + 1) ≤
        401 * ((C + D) * (V j + 1)) := by
      have g1 : C * (budgetB (stock j) + 1) ≤ (401 * C) * (V j + 1) := by
        have hle : budgetB (stock j) + 1 ≤ 401 * (V j + 1) := by omega
        calc C * (budgetB (stock j) + 1) ≤ C * (401 * (V j + 1)) :=
              Nat.mul_le_mul_left C hle
          _ = (401 * C) * (V j + 1) := by ring
      have g2 : D * (budgetB (stock j) + 1) ≤ (401 * D) * (V j + 1) := by
        have hle : budgetB (stock j) + 1 ≤ 401 * (V j + 1) := by omega
        calc D * (budgetB (stock j) + 1) ≤ D * (401 * (V j + 1)) :=
              Nat.mul_le_mul_left D hle
          _ = (401 * D) * (V j + 1) := by ring
      have e : (401 * C) * (V j + 1) + (401 * D) * (V j + 1) =
          401 * ((C + D) * (V j + 1)) := by ring
      omega
    have ebig : (10000 * (C + D + 1)) * (V j + 1) =
        10000 * ((C + D) * (V j + 1)) + 10000 * (V j + 1) := by ring
    rw [ebig]
    omega

#print axioms fullControls_fromABI
end AdaptiveTape.NativeStrideFullHeader
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

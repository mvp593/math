/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterchangeSlotCore
import AdaptiveNativeClockPacket
import OAI.Computability.IntegerMultiplication.Staff.Nat

namespace AdaptiveTape.PackedSignedClock.Stream.Slot

open OAI.Computability.IntegerMultiplication Code Bits Strip Strip.Dims Loom Adic
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice
open AdaptiveTape.InterchangeFrameExec AdaptiveTape.MultiplierWorkDraft

noncomputable section

/-- The extra wire carried by the clock stage, before rulers or widths are computed.
The two lists are in increasing selector rank. -/
abbrev Coefficients := Signed × Signed × Signed × List Signed × List Signed
abbrev Header := (Tally × Tally × Tally × Tally) × Coefficients
-- prefix count, live representative count, label count, spectator word width
abbrev Rulers := Tally × Tally × Tally × Tally × ClockControls

private def mul (p : Tally × Tally) : Tally := (fill p.1 p.2).flatten
private theorem mul_poly : Poly mul :=
  (Poly.push ([] : Tally) () Easy.fst.poly).compose Easy.flatten.poly
private theorem mul_exact (a b : ℕ) : mul (tally a, tally b) = tally (b * a) := by
  apply List.ext_getElem <;> simp [mul, fill_eq, tally]

private def ceil (p : Tally × Tally) : Tally :=
  let qr := Staff.quot p
  bif decide (qr.2.length = ([] : Tally).length) then qr.1 else () :: qr.1

private theorem ceil_poly : Poly ceil := by
  have t : Easy (fun p : Staff.divData => decide (p.2.length = ([] : Tally).length)) :=
    ((Easy.snd : Easy (Prod.snd : Staff.divData → Tally)).pair (Easy.const [])).compose Iter.linked
  have no : Easy (fun p : Staff.divData => () :: p.1) := by fun_prop
  exact Staff.stable_q.compose (Carry.condition _ _ _ t Easy.fst no).poly

private theorem ceil_exact (a b : ℕ) : ceil (tally a, tally b) =
    tally (a / b + if a % b = 0 then 0 else 1) := by
  unfold ceil
  rw [show (tally a, tally b) = (Staff.box a, Staff.box b) from rfl, Staff.quot_r]
  by_cases h : a % b = 0 <;> simp [Staff.box, h, tally, List.replicate_succ]

private def coeffs (c : Coefficients) : List Signed :=
  c.1 :: c.2.1 :: c.2.2.1 :: (c.2.2.2.1 ++ c.2.2.2.2)

private def remainder (p : Tally × Tally) := (cutLists p).2

/-- Unary front encoder. It never reads the payload or stores a second copy.
The extra columns in the padded last batch are computed by cutting the live
ruler from the padded ruler, not taken from an external shape assumption. -/
def encode (h : Header) : Rulers :=
  let (pre, live, labels, suffix) := h.1
  let (a,c,q,l,v) := h.2
  let side := ruler l
  let stride := mul (side, side)
  let batches := ceil (live, mul (stride, labels))
  let intervals := mul (labels, batches)
  let padded := mul (stride, intervals)
  let nlive := mul (suffix, live)
  let npad := mul (suffix, padded)
  let gap := remainder (nlive,npad)
  let outer := mul (intervals, pre)
  let (cw, w) := nativeWidth (side, nativeEnvelope (coeffs h.2))
  (intervals, pre, nlive, mul (suffix, stride),
    ((pre,nlive,gap,w,side,suffix,outer), ((w,cw,a,c,q),suffix,outer,l,v),side,pre,npad,nlive))

private theorem encode_poly : Poly encode := by
  have cc : Easy coeffs := by unfold coeffs; fun_prop
  have cp := cc.poly
  have envp := nativeEnvelope_easy.poly
  have wp := nativeWidth_poly
  have gap : Easy remainder := (easy_cut Easy.identity).compose Easy.snd
  have gapPoly := gap.poly
  let hm := mul_poly
  let hc := ceil_poly
  have rulerPoly : Poly (ruler : List Signed → Tally) := Easy.identity.ruler.poly
  unfold encode
  dsimp only
  fun_prop (disch := assumption)

/-- Flattened native rank count, including both active axes and all spectators. -/
private theorem ranks (p : Packet) : p.rows.count =
    room p.P * 2^p.n * room p.G * 2^p.n * room p.B := by
  simp only [Packet.rows, stock, Loom.Path, Board, Series.count_cart, space,
    show ∀ k, room (field 2 k) = 2^k from fun k => (space _).symm.trans (lineSize _ _)]
  ring

private theorem ranks_pos (p : Packet) : 0 < p.rows.count := by
  have hp : 0 < room p.P := wide _ (fun d hd => (p.admissible d (by simp [hd])).1)
  have hg : 0 < room p.G := wide _ (fun d hd => (p.admissible d (by simp [hd])).1)
  have hb : 0 < room p.B := wide _ (fun d hd => (p.admissible d (by simp [hd])).1)
  rw [ranks]
  positivity

/-- The physical rank nesting is unchanged by the production slot view. -/
theorem slotRows (parameter : ℕ) (p : Packet) (fragment reserve : ℕ) (h : fragment ≤ p.n) :
    packetRows (slotSlice parameter p fragment reserve h).child = packetRows p :=
  congrArg nativeRows (Slice.childTab _)

private theorem cut_shape {A : Type} (xs : List A) (n w : ℕ) (h : xs.length = n * w) :
    let rows := cutUniform (tally n, tally w, xs)
    rows.length = n ∧ (∀ r ∈ rows, (r : List A).length = w) ∧ rows.flatten = xs := by
  induction n generalizing xs with
  | zero => simp [cutUniform, fill_eq, Piecework.segment, List.length_eq_zero_iff.mp (by simpa using h)]
  | succ n ih =>
    have rem : (xs.drop w).length = n * w := by simp [h, Nat.succ_mul]
    have take : (xs.take w).length = w := by simp [h, Nat.succ_mul]
    have sub := ih _ rem
    simp only [cutUniform, fill_eq, tally_length, List.replicate_succ, Piecework.segment, cutLists] at sub ⊢
    rcases sub with ⟨len, uniform, flat⟩
    simpa [take, len, flat, List.take_append_drop] using uniform

/-- The selected wide slot and the live coefficient wire. Fit conditions are
numeric checks on the actual header fields. Neither a routing nor a clock
source is accepted as input. -/
structure Input where
  packet : Packet
  parameter : ℕ
  fragment : ℕ
  reserve : ℕ
  labels : ℕ
  coefficients : Coefficients
  fragmentFits : fragment ≤ packet.n
  slotFits : reserve + interchangeArity parameter packet.n + reserve ≤ packet.n - fragment
  wordPositive : 0 < packet.w
  labelsPositive : 0 < labels
  sidePositive : 0 < coefficients.2.2.2.1.length
  sameRanks : coefficients.2.2.2.2.length = coefficients.2.2.2.1.length
  batchFits : labels * (coefficients.2.2.2.1.length * coefficients.2.2.2.1.length) ≤ 2 ^ fragment

namespace Input
abbrev child (i : Input) := (slotSlice i.parameter i.packet i.fragment i.reserve i.fragmentFits).child
abbrev live (i : Input) := 2 ^ i.fragment
abbrev side (i : Input) := i.coefficients.2.2.2.1.length
abbrev prefixes (i : Input) := room i.packet.P * 2^(i.packet.n-i.fragment) *
  room i.packet.G * 2^i.packet.n * room i.packet.B

/-- The selected arity is the production adaptive arity, and the two
reserve bands surround exactly that many nonempty main slots. -/
theorem slotDimensions (i : Input) :
    let main := interchangeArity i.parameter i.packet.n
    let f := reserveSlotWidth i.packet.n i.fragment i.reserve main
    0 < f ∧ i.child.n = (i.reserve + main + i.reserve) * f ∧
      i.fragment + i.child.n ≤ i.packet.n := by
  dsimp only
  refine ⟨?_, rfl, reserveSlotWidth_fits i.fragmentFits⟩
  unfold reserveSlotWidth
  have h : 0 < interchangeArity i.parameter i.packet.n := by unfold interchangeArity; positivity
  exact Nat.div_pos i.slotFits (by omega)

def header (i : Input) : Header :=
  ((tally i.prefixes, tally i.live, tally i.labels, tally i.child.w), i.coefficients)

def geometry (i : Input) : Geometry := Geometry.live i.prefixes i.live i.labels i.side i.child.w
  i.batchFits (by have := i.labelsPositive; have := i.sidePositive; positivity)

/-- The selectors use exactly the ranks supplied by the live tables. -/
def left (i : Input) (j : ZMod i.side) : Signed := i.coefficients.2.2.2.1.getD j.val (false, [])
def right (i : Input) (j : ZMod i.side) : Signed := i.coefficients.2.2.2.2.getD j.val (false, [])

private theorem leftRanks (i : Input) : List.ofFn (fun j : Fin i.side => i.left j.val) =
    i.coefficients.2.2.2.1 := by
  let _ : NeZero i.side := ⟨i.sidePositive.ne'⟩
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp [left, ZMod.val_natCast, Nat.mod_eq_of_lt hk, List.getElem?_eq_getElem hk]

private theorem rightRanks (i : Input) : List.ofFn (fun j : Fin i.side => i.right j.val) =
    i.coefficients.2.2.2.2 := by
  let _ : NeZero i.side := ⟨i.sidePositive.ne'⟩
  apply List.ext_getElem
  · simp [i.sameRanks]
  · intro j hj hk
    have hl : j < i.side := by change j < i.coefficients.2.2.2.1.length; rwa [← i.sameRanks]
    simp [right, ZMod.val_natCast, Nat.mod_eq_of_lt hl, List.getElem?_eq_getElem hk]

private def widths (i : Input) := nativeWidth (tally i.side, nativeEnvelope (coeffs i.coefficients))

/-- A zero placeholder, used only to describe non-payload controls. -/
def template (i : Input) : FlatSource where
  g := i.geometry
  positive := i.sidePositive.ne'
  width := i.widths.2
  coeffWidth := i.widths.1
  a := i.coefficients.1
  c := i.coefficients.2.1
  q := i.coefficients.2.2.1
  L := i.left
  V := i.right
  strips := List.replicate i.prefixes (List.replicate (i.live * i.child.w) (false, []))
  stripCount := List.length_replicate
  stripWidth := by intro r hr; change r.length = i.live * i.child.w; simpa using congrArg List.length (List.eq_of_mem_replicate hr)
  volume := (Geometry.live_paddedWidth_lt _ _ _ _ _ _ _).le

private theorem flatten_len {A : Type} (rows : List (List A)) (w : ℕ)
    (h : ∀ row ∈ rows, row.length = w) : rows.flatten.length = rows.length * w := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    simp [h x (by simp), ih (fun y hy => h y (by simp [hy])), Nat.add_mul, Nat.add_comm]

private theorem rank_factor (i : Input) : i.packet.rows.count = i.prefixes * i.live := by
  rw [ranks]
  have split : (2 : ℕ)^i.packet.n = 2^(i.packet.n-i.fragment) * 2^i.fragment := by
    rw [← pow_add, Nat.sub_add_cancel i.fragmentFits]
  conv_lhs => rw (occs := [1]) [split]
  dsimp only [Input.prefixes, Input.live]
  ring

/-- Same stream, cut into consecutive intervals of `2^fragment` records. -/
def intervals (i : Input) : NativeRows :=
  cutUniform (tally i.prefixes, tally (liveStripWidth i.geometry), (packetRows i.child).flatten)

private theorem intervalShape (i : Input) : i.intervals.length = i.prefixes ∧
    (∀ row ∈ i.intervals, (row : List Tally).length = liveStripWidth i.geometry) ∧
    i.intervals.flatten = (packetRows i.child).flatten := by
  apply cut_shape
  rw [slotRows, flatten_len _ _ (packetRows_width i.packet), packetRows_count, i.rank_factor]
  change i.prefixes * i.live * i.packet.w = i.prefixes * (i.live * i.packet.w)
  exact Nat.mul_assoc ..

def source (i : Input) : FlatSource :=
  withNativeRows i.template i.intervals i.intervalShape.1 i.intervalShape.2.1

private def intervalCount (i : Input) := i.geometry.batches * i.labels
private def stride (i : Input) := (i.side * i.side) * i.child.w

private theorem encoderExact (i : Input) : encode i.header =
    (tally i.intervalCount, tally i.prefixes, tally (liveStripWidth i.geometry), tally i.stride,
      clockControls i.template) := by
  have rulerEq : ruler i.coefficients.2.2.2.1 = tally i.side := by
    simpa only [ruler_length] using (recover_tally (ruler i.coefficients.2.2.2.1)).symm
  have le : List.ofFn (fun j : Fin i.geometry.side => i.left j.val) = _ := i.leftRanks
  have re : List.ofFn (fun j : Fin i.geometry.side => i.right j.val) = _ := i.rightRanks
  simp only [encode, header, rulerEq, mul_exact, ceil_exact, widths, clockControls, flatSourceTape,
    entryHeader, trimHeader, compactCycleControls, sourceCycle, compactEncode, template,
    remainder, cutLists, tally_length]
  change (_, _, _, _, (_, _, List.drop _ (tally _), _, _, _, _), _) = _
  simp [intervalCount, stride, liveStripWidth, paddedStripWidth, Geometry.paddedWidth, geometry,
    Geometry.live, tally, List.drop_replicate, Nat.mul_assoc]
  exact Prod.ext le.symm re.symm

private theorem gatherShape (i : Input) :
    0 < i.stride ∧ 0 < i.intervals.length ∧ i.stride ≤ liveStripWidth i.geometry ∧
    liveStripWidth i.geometry ≤ i.intervalCount * i.stride ∧
    i.intervalCount * i.stride ≤ 2 * liveStripWidth i.geometry ∧
    ∀ row ∈ i.intervals, (row : List Tally).length = liveStripWidth i.geometry := by
  have hw : 0 < i.child.w := i.wordPositive
  have hp := ranks_pos i.packet
  rw [i.rank_factor] at hp
  have hpre := Nat.pos_of_mul_pos_right hp
  have hu : i.side * i.side ≤ i.live := (Nat.le_mul_of_pos_left _ i.labelsPositive).trans i.batchFits
  have hc : i.geometry.width ≤ i.geometry.paddedWidth := i.geometry.cover
  have hv := i.template.volume
  change i.geometry.paddedWidth ≤ 2 * i.geometry.width at hv
  refine ⟨by unfold stride; have := i.sidePositive; positivity, ?_, ?_, ?_, ?_, i.intervalShape.2.1⟩
  · rwa [i.intervalShape.1]
  · exact Nat.mul_le_mul_right _ hu
  · have h := Nat.mul_le_mul_right i.geometry.suffix hc
    rwa [show i.geometry.paddedWidth * i.geometry.suffix = i.intervalCount * i.stride by
      change (i.geometry.batches * (i.labels * (i.side*i.side))) * i.child.w = _
      unfold intervalCount stride; simp only [Nat.mul_assoc]] at h
  · have h := Nat.mul_le_mul_right i.geometry.suffix hv
    rwa [show i.geometry.paddedWidth * i.geometry.suffix = i.intervalCount * i.stride by
      change (i.geometry.batches * (i.labels * (i.side*i.side))) * i.child.w = _
      unfold intervalCount stride; simp only [Nat.mul_assoc], Nat.mul_assoc] at h

/-- The selected native slot has a physical bounded run from the serialized
clock-stage header and the actual child input. It returns the signed clock
readback, without requiring the caller to identify any payload shapes. -/
theorem run : ∃ time room : Input → ℕ, BoundedTask time room
    (fun i => (send i.header).fork (AdaptivePacketNative.input i.child))
    (fun i => send (flatSourceReadback i.source)) := by
  obtain ⟨_, _, op⟩ := gatherClock_bounded (fun i : Input => liveStripWidth i.geometry)
    intervalCount stride intervals intervals template gatherShape (fun _ => rfl)
    (fun i => i.intervalShape.1) (fun i => i.intervalShape.2.1)
  obtain ⟨_, _, enc⟩ := encode_poly
  let strip (x : Header × (Tree × NativeRows)) := (x.1,x.2.2)
  have st : Easy strip := by unfold strip; fun_prop
  have first := (BoundedTask.of_time st).on (fun i : Input => (i.header,i.child.description,packetRows i.child))
  have second := (BoundedTask.of_time (enc.on (fun i : Input => i.header))).left
    (fun i => send (packetRows i.child))
  let arrange (x : Rulers × NativeRows) :=
    ((x.1.1, (((x.1.2.1, x.1.2.2.1), x.2.flatten),
      (x.1.2.2.2.1, ([] : Tally)), ([] : List (List Tally)))), x.1.2.2.2.2)
  have ea : Easy arrange := by unfold arrange; fun_prop
  have front := (BoundedTask.of_time ea).on (fun i : Input => (encode i.header,packetRows i.child))
  have all := (((first.compose second).compose front).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => by
      dsimp only [arrange, Function.comp_apply]
      change _ = send ((tally i.intervalCount, (((tally i.intervals.length,
        tally (liveStripWidth i.geometry)), i.intervals.flatten), (tally i.stride, ([] : Tally)),
        ([] : List (List Tally)))), clockControls i.template)
      rw [i.encoderExact, i.intervalShape.1, i.intervalShape.2.2])).compose op
  exact ⟨_, _, all⟩

/-- Every arithmetic update fits the native widths emitted by the front scan. -/
theorem stageFits (i : Input) :
    let obj := compactCycleObject (sourceCycle i.source)
    (∀ x, GenFits (obj.controls x)) ∧
    (∀ n < i.source.g.side, StepFits i.source.g obj.controls (liveCycle i.source.g obj.controls obj.initial n)) := by
  apply withNativeRows_fits i.template i.intervals i.intervalShape.1 i.intervalShape.2.1
    (nativeEnvelope (coeffs i.coefficients)) rfl
  refine ⟨nativeEnvelope_covers _ _ (by simp [coeffs, template]),
    nativeEnvelope_covers _ _ (by simp [coeffs, template]), nativeEnvelope_covers _ _ (by simp [coeffs, template]), ?_, ?_⟩
  · intro j
    change ZMod i.side at j
    apply nativeEnvelope_covers
    let _ : NeZero i.side := ⟨i.sidePositive.ne'⟩
    have hj : j.val < i.coefficients.2.2.2.1.length := ZMod.val_lt j
    have hm : i.coefficients.2.2.2.1[j.val] ∈ i.coefficients.2.2.2.1 := List.getElem_mem hj
    change i.left j ∈ coeffs i.coefficients
    unfold left
    rw [List.getD_eq_getElem _ _ hj]
    simp [coeffs, hm]
  · intro j
    change ZMod i.side at j
    apply nativeEnvelope_covers
    let _ : NeZero i.side := ⟨i.sidePositive.ne'⟩
    have hj : j.val < i.coefficients.2.2.2.2.length := i.sameRanks ▸ (ZMod.val_lt j)
    have hm : i.coefficients.2.2.2.2[j.val] ∈ i.coefficients.2.2.2.2 := List.getElem_mem hj
    change i.right j ∈ coeffs i.coefficients
    unfold right
    rw [List.getD_eq_getElem _ _ hj]
    simp [coeffs, hm]

#print axioms slotRows
#print axioms Input.slotDimensions
#print axioms Input.run
#print axioms Input.stageFits

end Input

end
end AdaptiveTape.PackedSignedClock.Stream.Slot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

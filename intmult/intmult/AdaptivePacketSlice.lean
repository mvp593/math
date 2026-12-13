/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptivePacketSliceCore
import OAI.Computability.NearSquareRoot.InterchangeBQuestResolve
import OAI.Computability.NearSquareRoot.InterchangeFrame
import OAI.Computability.IntegerMultiplication.Packed.Rep

/-! Serialized binary packets can expose a smaller slot of each active field
without moving any records. The byte-compatible view is also the return
layout for that child. -/

namespace OAI.Computability.NearSquareRoot.AdaptivePacketSlice

open IntegerMultiplication Code Strip Strip.Dims Loom Adic Spindle Space
open InterchangeROMBinary


noncomputable section

abbrev PacketAddress (p : Packet) := SpanKey p.P p.G p.B (Block 2 p.n)

/-- Read the same spectator indices and exchange the selected digit positions. -/
structure AddressSwap {p q : Packet} (selected : ℕ → Bool)
    (x : PacketAddress p) (y : PacketAddress q) : Prop where
  prefixKey : HEq y.1 x.1
  gapKey : HEq y.2.2.1 x.2.2.1
  suffixKey : HEq y.2.2.2.2 x.2.2.2.2
  leftDigit : ∀ j, (Adic.most y.2.1)[j]? =
    if selected j then (Adic.most x.2.2.2.1)[j]? else (Adic.most x.2.1)[j]?
  rightDigit : ∀ j, (Adic.most y.2.2.2.1)[j]? =
    if selected j then (Adic.most x.2.1)[j]? else (Adic.most x.2.2.2.1)[j]?

namespace AddressSwap

theorem same {p : Packet} (x : PacketAddress p) : AddressSwap (p := p) (q := p) (fun _ => false) x x :=
  ⟨HEq.rfl, HEq.rfl, HEq.rfl, fun _ => rfl, fun _ => rfl⟩

theorem trans {p q r : Packet} {select next : ℕ → Bool}
    {x : PacketAddress p} {y : PacketAddress q} {z : PacketAddress r}
    (xy : AddressSwap (p := p) (q := q) select x y) (yz : AddressSwap (p := q) (q := r) next y z) :
    AddressSwap (p := p) (q := r) (fun j => Bool.xor (select j) (next j)) x z := by
  refine ⟨yz.prefixKey.trans xy.prefixKey, yz.gapKey.trans xy.gapKey, yz.suffixKey.trans xy.suffixKey, ?_, ?_⟩
  · intro j
    rw [yz.leftDigit, xy.leftDigit, xy.rightDigit]
    cases select j <;> cases next j <;> rfl
  · intro j
    rw [yz.rightDigit, xy.leftDigit, xy.rightDigit]
    cases select j <;> cases next j <;> rfl

theorem full {p : Packet} {selected : ℕ → Bool} {x y : PacketAddress p}
    (h : AddressSwap (p := p) (q := p) selected x y) (all : ∀ j < p.n, selected j = true) :
    y = swapper _ _ _ x := by
  have digitAbsent (a : Block 2 p.n) {j : ℕ} (off : p.n ≤ j) : (Adic.most a)[j]? = none :=
    List.getElem?_eq_none (by simpa only [Adic.length] using off)
  have left : y.2.1 = x.2.2.2.1 := by
    apply Adic.distinct 2 p.n
    apply List.ext_getElem?
    intro j
    by_cases hj : j < p.n
    · simpa [all j hj] using h.leftDigit j
    · rw [digitAbsent _ (Nat.le_of_not_gt hj),digitAbsent _ (Nat.le_of_not_gt hj)]
  have right : y.2.2.2.1 = x.2.1 := by
    apply Adic.distinct 2 p.n
    apply List.ext_getElem?
    intro j
    by_cases hj : j < p.n
    · simpa [all j hj] using h.rightDigit j
    · rw [digitAbsent _ (Nat.le_of_not_gt hj),digitAbsent _ (Nat.le_of_not_gt hj)]
  exact Prod.ext (eq_of_heq h.prefixKey) (Prod.ext left
    (Prod.ext (eq_of_heq h.gapKey) (Prod.ext right (eq_of_heq h.suffixKey))))

end AddressSwap

/-- The target payload reads the source payload at the indicated swapped
address. The mask acts contravariantly, as on a tape read. -/
def SwappedOn (selected : ℕ → Bool) (source target : Packet) : Prop :=
  ∀ y : PacketAddress target, ∃ x : PacketAddress source,
    target.bits y = source.bits x ∧ AddressSwap (p := target) (q := source) selected y x

theorem SwappedOn.trans {first second : ℕ → Bool} {p q r : Packet}
    (pq : SwappedOn first p q) (qr : SwappedOn second q r) :
    SwappedOn (fun j => Bool.xor (second j) (first j)) p r := by
  intro z
  obtain ⟨y,hy,zy⟩ := qr z
  obtain ⟨x,hx,yx⟩ := pq y
  exact ⟨x, hy.trans hx, zy.trans yx⟩

theorem SwappedOn.fullRows {selected : ℕ → Bool} {p q : Packet}
    (h : SwappedOn selected p q)
    (geometry : q.n = p.n ∧ q.P = p.P ∧ q.G = p.G ∧ q.B = p.B)
    (all : ∀ j < p.n, selected j = true) :
    q.rows.tab q.bits = p.rows.tab (p.bits ∘ swapper p.P p.G p.B) := by
  rcases p with ⟨P,G,B,n,w,ok,bits,exactWidth⟩
  rcases q with ⟨P',G',B',n',w',ok',out,exactWidth'⟩
  change n' = n ∧ P' = P ∧ G' = G ∧ B' = B at geometry
  obtain ⟨hN,hP,hG,hB⟩ := geometry
  subst n' P' G' B'
  change (stock 2 P G B n).tab out = (stock 2 P G B n).tab (bits ∘ swapper P G B)
  apply congrArg ((stock 2 P G B n).tab)
  funext y
  obtain ⟨x,eq,swap⟩ := h y
  change out y = bits x at eq
  let source : Packet := ⟨P,G,B,n,w,ok,bits,exactWidth⟩
  have address : AddressSwap (p := source) (q := source) selected y x :=
    ⟨swap.prefixKey, swap.gapKey, swap.suffixKey, swap.leftDigit, swap.rightDigit⟩
  rw [address.full all] at eq
  exact eq

namespace Slice

private abbrev packetVolume := AdaptivePacketDirect.volume

/-- Restore the original dimensions after a stage changes the records in
the sliced layout. The stage preserves each record's bit width. -/
def restore (s : Slice) (bits : PacketAddress s.child → List Bool)
    (width : ∀ k, (bits k).length = s.child.w) : Packet :=
  { s.parent with bits := bits ∘ s.view.cast, exactWidth := fun k => width (s.view.cast k) }

theorem restoreRows (s : Slice) (bits : PacketAddress s.child → List Bool)
    (width : ∀ k, (bits k).length = s.child.w) :
    (s.restore bits width).rows.tab (s.restore bits width).bits = s.child.rows.tab bits :=
  (s.view.route bits).symm

/-- Read the two selected intervals in the child's address order, then pull
the exchanged address back to the original bank geometry. -/
def exchange (s : Slice) : Equiv.Perm (SpanKey s.parent.P s.parent.G s.parent.B (Block 2 s.parent.n)) :=
  let sw : Equiv.Perm (SpanKey s.before s.gap s.suffix (Block 2 s.width)) :=
    ⟨swapper _ _ _, swapper _ _ _, fun _ => rfl, fun _ => rfl⟩
  (s.view.cast.trans sw).trans s.view.cast.symm

theorem childReply (s : Slice) :
    s.child.output = stripe s.parent.rows (send ∘ s.parent.bits ∘ s.exchange) := by
  change stripe (stock 2 s.before s.gap s.suffix s.width)
    (fun k => send (s.parent.bits (s.view.cast.symm (swapper _ _ _ k)))) = _
  rw [s.view.packet]
  rfl

/-- The parent layout with the data returned by this slot exchange. -/
def result (s : Slice) : Packet :=
  { s.parent with
    bits := s.parent.bits ∘ s.exchange
    exactWidth := fun k => s.parent.exactWidth (s.exchange k) }

theorem resultPayload (s : Slice) : payload s.result = s.child.output := s.childReply.symm

/-- In the expanded coordinates the child changes the two selected fields,
leaving both prefixes, both tails and the three spectator keys intact. -/
theorem exchange_split (s : Slice)
    (p : Pin s.parent.P) (l : Block 2 s.leftOffset) (a b : Block 2 s.width)
    (lt : Block 2 s.leftTail) (g : Pin s.parent.G)
    (r : Block 2 s.rightOffset) (rt : Block 2 s.rightTail) (z : Pin s.parent.B) :
    s.exchange (s.parentView.cast (p,(l,a,lt),g,(r,b,rt),z)) =
      s.parentView.cast (p,(l,b,lt),g,(r,a,rt),z) := by
  apply s.view.cast.injective
  change s.view.cast (s.view.cast.symm (swapper _ _ _
    (s.view.cast (s.parentView.cast (p,(l,a,lt),g,(r,b,rt),z))))) = _
  rw [Equiv.apply_symm_apply]
  change swapper _ _ _ (s.axis.view.cast (s.parentView.cast.symm
    (s.parentView.cast (p,(l,a,lt),g,(r,b,rt),z)))) =
    s.axis.view.cast (s.parentView.cast.symm (s.parentView.cast (p,(l,b,lt),g,(r,a,rt),z)))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

private theorem digit_segments {X : Type} (p m t : List X) :
    (p ++ m ++ t).take p.length = p ∧
    ((p ++ m ++ t).drop p.length).take m.length = m ∧
    (p ++ m ++ t).drop (p.length+m.length) = t := by
  simp only [List.append_assoc]
  refine ⟨List.take_left, ?_, ?_⟩
  · rw [List.drop_left, List.take_left]
  · rw [← List.drop_drop, List.drop_left, List.drop_left]

/-- A child exchanges exactly its two digit intervals. This statement uses
the original address coordinates, so adjacent or separated calls can be
composed without comparing their internal packet views. -/
theorem exchange_digits (s : Slice)
    (x : SpanKey s.parent.P s.parent.G s.parent.B (Block 2 s.parent.n)) :
    let y := s.exchange x
    y.1 = x.1 ∧ y.2.2.1 = x.2.2.1 ∧ y.2.2.2.2 = x.2.2.2.2 ∧
    Adic.most y.2.1 = (Adic.most x.2.1).take s.leftOffset ++
      ((Adic.most x.2.2.2.1).drop s.rightOffset).take s.width ++
      (Adic.most x.2.1).drop (s.leftOffset+s.width) ∧
    Adic.most y.2.2.2.1 = (Adic.most x.2.2.2.1).take s.rightOffset ++
      ((Adic.most x.2.1).drop s.leftOffset).take s.width ++
      (Adic.most x.2.2.2.1).drop (s.rightOffset+s.width) := by
  obtain ⟨⟨p, ⟨l,a,lt⟩, g, ⟨r,b,rt⟩, z⟩, rfl⟩ := s.parentView.cast.surjective x
  dsimp only
  rw [s.exchange_split]
  have lx (u : Block 2 s.width) :
      Adic.most (s.parentView.cast (p,(l,u,lt),g,(r,b,rt),z)).2.1 =
        Adic.most l ++ Adic.most u ++ Adic.most lt := assemble_most _ _ _ _
  have rx (u v : Block 2 s.width) :
      Adic.most (s.parentView.cast (p,(l,u,lt),g,(r,v,rt),z)).2.2.2.1 =
        Adic.most r ++ Adic.most v ++ Adic.most rt := assemble_most _ _ _ _
  have ly :
      Adic.most (s.parentView.cast (p,(l,b,lt),g,(r,a,rt),z)).2.1 =
        Adic.most l ++ Adic.most b ++ Adic.most lt := assemble_most _ _ _ _
  have dl := digit_segments (Adic.most l) (Adic.most a) (Adic.most lt)
  have dr := digit_segments (Adic.most r) (Adic.most b) (Adic.most rt)
  simp only [Adic.length] at dl dr
  exact ⟨rfl,rfl,rfl,by rw [ly,lx a,rx a b,dl.1,dr.2.1,dl.2.2],
    by rw [rx b a,lx a,rx a b,dr.1,dl.2.1,dr.2.2]⟩

#print axioms exchange_digits

private theorem aligned_digit {A : Type} (x y : List A) {start width : ℕ}
    (leftFits : start+width ≤ x.length) (rightFits : start+width ≤ y.length) (j : ℕ) :
    (x.take start ++ (y.drop start).take width ++ x.drop (start+width))[j]? =
      if start ≤ j ∧ j < start+width then y[j]? else x[j]? := by
  have leftLen : min start x.length = start := Nat.min_eq_left (by omega)
  have middleLen : min width (y.length-start) = width := Nat.min_eq_left (by omega)
  simp only [List.getElem?_append, List.length_append, List.length_take, List.length_drop,
    leftLen, middleLen, List.getElem?_take, List.getElem?_drop]
  by_cases before : j < start
  · simp [before, show j < start+width by omega, show ¬ start ≤ j by omega]
  · by_cases within : j < start+width
    · simp [before, within, show start ≤ j by omega, show j-start < width by omega,
        show start+(j-start) = j by omega]
    · simp [within, show start+width+(j-(start+width)) = j by omega]

theorem exchange_aligned (s : Slice) (aligned : s.rightOffset = s.leftOffset)
    (x : PacketAddress s.result) :
    AddressSwap (p := s.result) (q := s.parent)
      (fun j => decide (s.leftOffset ≤ j ∧ j < s.leftOffset+s.width)) x (s.exchange x) := by
  have h := s.exchange_digits x
  have lf : s.leftOffset+s.width ≤ (Adic.most x.2.1).length := by
    rw [Adic.length]
    exact s.leftFits
  have rf : s.leftOffset+s.width ≤ (Adic.most x.2.2.2.1).length := by
    rw [← aligned,Adic.length]
    exact s.rightFits
  refine ⟨heq_of_eq h.1,heq_of_eq h.2.1,heq_of_eq h.2.2.1,?_,?_⟩
  · intro j
    rw [h.2.2.2.1,aligned]
    have digit := aligned_digit _ _ lf rf j
    by_cases hit : s.leftOffset ≤ j ∧ j < s.leftOffset+s.width <;> simp [hit] at digit ⊢ <;> exact digit
  · intro j
    rw [h.2.2.2.2,aligned]
    have digit := aligned_digit _ _ rf lf j
    by_cases hit : s.leftOffset ≤ j ∧ j < s.leftOffset+s.width <;> simp [hit] at digit ⊢ <;> exact digit

private theorem embedded_digit {A : Type} (p m t p' m' t' out : List A) {offset width : ℕ}
    (hp : p.length = offset) (hp' : p'.length = offset)
    (hm : m.length = width) (hm' : m'.length = width) (hout : out.length = width)
    (selected : ℕ → Bool)
    (read : ∀ i, out[i]? = if selected i then m'[i]? else m[i]?) (j : ℕ) :
    (p ++ out ++ t)[j]? =
      if (decide (offset ≤ j ∧ j < offset+width) && selected (j-offset)) then
        (p' ++ m' ++ t')[j]? else (p ++ m ++ t)[j]? := by
  simp only [List.getElem?_append,List.length_append,hp,hp',hm,hm',hout]
  by_cases before : j < offset
  · simp [before,show ¬ offset ≤ j by omega,show j < offset+width by omega]
  · by_cases inField : j < offset+width
    · simp [before,inField,show offset ≤ j by omega,read]
    · simp [inField]

/-- A swap confined to the sliced layout acts on the same positions after
restoring the original packet dimensions. -/
theorem restore_swapped (s : Slice) (aligned : s.rightOffset = s.leftOffset)
    (bits : PacketAddress s.child → List Bool) (width : ∀ k, (bits k).length = s.child.w)
    (selected : ℕ → Bool)
    (run : ∀ y : PacketAddress s.child, ∃ x : PacketAddress s.child,
      bits y = s.child.bits x ∧ AddressSwap (p := s.child) (q := s.child) selected y x) :
    SwappedOn (fun j => decide (s.leftOffset ≤ j ∧ j < s.leftOffset+s.width) &&
      selected (j-s.leftOffset)) s.parent (s.restore bits width) := by
  intro y
  obtain ⟨⟨p,⟨l,a,lt⟩,g,⟨r,b,rt⟩,z⟩,rfl⟩ := s.parentView.cast.surjective y
  let q := s.axis.view.cast (p,(l,a,lt),g,(r,b,rt),z)
  obtain ⟨v,value,swapped⟩ := run q
  let vL : Block 2 s.width := v.2.1
  let vR : Block 2 s.width := v.2.2.2.1
  let target (u w : Block 2 s.width) := s.parentView.cast (p,(l,u,lt),g,(r,w,rt),z)
  have chart (u w : Block 2 s.width) : s.view.cast (target u w) =
      (q.1,u,q.2.2.1,w,q.2.2.2.2) := by
    change s.axis.view.cast (s.parentView.cast.symm (s.parentView.cast (p,(l,u,lt),g,(r,w,rt),z))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have viewResult : s.view.cast (target vL vR) = v := (chart vL vR).trans (by
    exact Prod.ext (eq_of_heq swapped.prefixKey).symm (Prod.ext rfl
      (Prod.ext (eq_of_heq swapped.gapKey).symm (Prod.ext rfl (eq_of_heq swapped.suffixKey).symm))))
  have viewInput : s.view.cast (target a b) = q := by
    change s.axis.view.cast (s.parentView.cast.symm (s.parentView.cast (p,(l,a,lt),g,(r,b,rt),z))) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨target vL vR, ?_, ⟨HEq.rfl, HEq.rfl, HEq.rfl, ?_, ?_⟩⟩
  · change bits (s.view.cast (target a b)) = s.parent.bits (target vL vR)
    rw [viewInput,value]
    change s.parent.bits (s.view.cast.symm v) = _
    exact congrArg s.parent.bits ((congrArg s.view.cast.symm viewResult.symm).trans
      (s.view.cast.symm_apply_apply (target vL vR)))
  · intro j
    have left (u w : Block 2 s.width) :
        Adic.most (target u w).2.1 = Adic.most l ++ Adic.most u ++ Adic.most lt := assemble_most _ _ _ _
    change (Adic.most (target vL vR).2.1)[j]? =
      if (decide (s.leftOffset ≤ j ∧ j < s.leftOffset+s.width) && selected (j-s.leftOffset)) then
        (Adic.most (target a b).2.2.2.1)[j]? else (Adic.most (target a b).2.1)[j]?
    rw [left vL vR, left a b, show (Adic.most (target a b).2.2.2.1) =
      Adic.most r ++ Adic.most b ++ Adic.most rt from assemble_most _ _ _ _]
    exact embedded_digit _ _ _ _ _ _ _ (Adic.length l) ((Adic.length r).trans aligned)
      (Adic.length a) (Adic.length b) (Adic.length vL)
      selected swapped.leftDigit j
  · intro j
    have right (u w : Block 2 s.width) :
        Adic.most (target u w).2.2.2.1 = Adic.most r ++ Adic.most w ++ Adic.most rt := assemble_most _ _ _ _
    change (Adic.most (target vL vR).2.2.2.1)[j]? =
      if (decide (s.leftOffset ≤ j ∧ j < s.leftOffset+s.width) && selected (j-s.leftOffset)) then
        (Adic.most (target a b).2.1)[j]? else (Adic.most (target a b).2.2.2.1)[j]?
    rw [right vL vR, right a b, show (Adic.most (target a b).2.1) =
      Adic.most l ++ Adic.most a ++ Adic.most lt from assemble_most _ _ _ _]
    exact embedded_digit _ _ _ _ _ _ _ ((Adic.length r).trans aligned) (Adic.length l)
      (Adic.length b) (Adic.length a) (Adic.length vR)
      selected swapped.rightDigit j

#print axioms restore_swapped

abbrev Ticket := Tally × Tally × Tally

def ticket (s : Slice) : Ticket := (tally s.leftOffset, tally s.rightOffset, tally s.width)

def parentHeader (s : Slice) : Header :=
  (tally s.parent.n, shape s.parent.P, shape s.parent.G, shape s.parent.B)

private abbrev Raw := Ticket × (Header × Tree)

private def encoded (s : Slice) : Raw := (s.ticket, s.parentHeader, payload s.parent)

/-- The parent parks its continuation and passes these three unary
coordinates together with the current packet. -/
def input (s : Slice) : Tree := .fork (send s.ticket) s.parent.input

private def selectedHeader (x : Ticket × Header) : Header :=
  let leftTail := (cutLists (x.1.1 ++ x.1.2.2, x.2.1)).2
  let rightTail := (cutLists (x.1.2.1 ++ x.1.2.2, x.2.1)).2
  (x.1.2.2,
    x.2.2.1 ++ fill (tally 2) x.1.1,
    fill (tally 2) leftTail ++ (x.2.2.2.1 ++ fill (tally 2) x.1.2.1),
    fill (tally 2) rightTail ++ x.2.2.2.2)

private theorem selectedHeader_easy : Easy selectedHeader := by
  let P := Ticket × Header
  have width : Easy (fun x : P => x.1.2.2) := by fun_prop
  have before : Easy (fun x : P => x.2.2.1 ++ fill (tally 2) x.1.1) := by fun_prop
  have leftCut : Easy (fun x : P => cutLists (x.1.1 ++ x.1.2.2, x.2.1)) :=
    easy_cut (by fun_prop)
  have rightCut : Easy (fun x : P => cutLists (x.1.2.1 ++ x.1.2.2, x.2.1)) :=
    easy_cut (by fun_prop)
  have middle : Easy (fun x : P => x.2.2.2.1 ++ fill (tally 2) x.1.2.1) := by fun_prop
  have rest : Easy (fun x : P => x.2.2.2.2) := by fun_prop
  have gap := ((easy_fill (tally 2) (leftCut.compose Easy.snd)).pair middle).compose Easy.append
  have suffix := ((easy_fill (tally 2) (rightCut.compose Easy.snd)).pair rest).compose Easy.append
  exact width.pair (before.pair (gap.pair suffix))

private theorem selectedHeader_eq (s : Slice) :
    send (selectedHeader (s.ticket, s.parentHeader)) = s.child.description := by
  have suffixTally (a : ℕ) :
      (cutLists (tally a ++ tally s.width, tally s.parent.n)).2 =
        tally (s.parent.n - (a + s.width)) := by
    rw [← recover_tally ((cutLists (tally a ++ tally s.width, tally s.parent.n)).2)]
    simp only [cutLists, List.length_drop, List.length_append, tally_length]
  unfold selectedHeader ticket parentHeader
  dsimp only
  rw [suffixTally, suffixTally]
  simp only [fill, InterchangeROMAddress.shape_field, Packet.description, InterchangeROMBinary.header,
    child, before, gap, suffix, shape, List.map_append]

/-- Derive the slotted packet's header from a ticket and the original
header, without examining any row data. -/
theorem preparedView {I : Type*} {r : Regime I} (s : I → Slice)
    (h : r.Has (fun i => ((s i).ticket,(s i).parentHeader))) :
    r.Small (fun i => (s i).child.description) := by
  have ready := h.ez selectedHeader_easy
  change r.Small (fun i => send (selectedHeader ((s i).ticket,(s i).parentHeader))) at ready
  simpa only [selectedHeader_eq] using ready

private def prepare (x : Raw) : Header × Tree :=
  (selectedHeader (x.1,x.2.1), x.2.2)

private theorem prepare_easy : Easy prepare :=
  ((Easy.fst.pair (Easy.snd.compose Easy.fst)).compose selectedHeader_easy).pair
    (Easy.snd.compose Easy.snd)

private theorem encoded_size (s : Slice) : size (s.encoded) ≤ 12*(packetVolume s.parent+1) := by
  have area := AdaptivePacketDirect.input_count s.parent
  have n : s.parent.n ≤ s.parent.description.count := by
    change s.parent.n ≤ size s.parentHeader
    rw [parentHeader, size_prod, size_tally, tally_length]
    omega
  have sizes : size s.ticket ≤ 6*s.parent.n+5 := by
    have hl := s.leftFits
    have hr := s.rightFits
    simp only [ticket, size_prod, size_tally, tally_length]
    omega
  change size s.ticket + s.parent.input.count + 1 ≤ _
  change size s.ticket + s.parent.input.count + 1 ≤
    12*(s.parent.rows.count * (s.parent.w+1) + s.parent.description.count + 1)
  change s.parent.input.count ≤
    2*(s.parent.rows.count * (s.parent.w+1) + s.parent.description.count + 1) at area
  omega

/-- Making the new geometry reads only the supplied packet and ticket.
The exact record stripe stays in the same order. -/
theorem preparePacket : BoundedTask (fun s : Slice => packetVolume s.parent) (fun s => packetVolume s.parent)
    input (fun s => s.child.input) := by
  have steps := prepare_easy.on encoded
  have correct : Task (fun s => size s.encoded) input (fun s => s.child.input) :=
    steps.conform (fun _ => rfl) (fun _ => rfl) (fun s => by
      change Tree.fork (send (selectedHeader (s.ticket,s.parentHeader))) (payload s.parent) = _
      rw [selectedHeader_eq, ← s.childPayload]
      rfl)
  refine (BoundedTask.of_time correct).bound 13 25 ?_ ?_
  · intro s
    have := encoded_size s
    omega
  · intro s
    have bound := encoded_size s
    change size s.encoded + size s.encoded + 1 ≤ _
    omega

theorem childVolume : ∃ C : ℕ, ∀ s : Slice, packetVolume s.child + 1 ≤ C*(packetVolume s.parent+1) := by
  obtain ⟨C, cap⟩ := selectedHeader_easy.length
  refine ⟨12*C+1, fun s => ?_⟩
  have header_le : size (s.ticket,s.parentHeader) ≤ size s.encoded := by
    simp only [size_prod, encoded]
    omega
  have desc := (cap (s.ticket,s.parentHeader)).trans
    (Nat.mul_le_mul_left C (header_le.trans (encoded_size s)))
  change (send (selectedHeader (s.ticket,s.parentHeader))).count ≤ _ at desc
  rw [selectedHeader_eq] at desc
  change s.child.description.count ≤ C * (12*(packetVolume s.parent+1)) at desc
  change s.child.rows.count*(s.parent.w+1) + s.child.description.count + 1 ≤ _
  rw [s.childRows, Nat.add_mul, Nat.one_mul]
  rw [← Nat.mul_assoc, Nat.mul_comm C 12] at desc
  have rows_le : s.parent.rows.count*(s.parent.w+1) ≤ packetVolume s.parent :=
    Nat.le_add_right _ _
  omega

/-- Issue one recursive call with the reinterpreted binary header. Return
to the surrounding command with the child reply and the parked deck. -/
theorem issueSlice :
    ∃ (prep : Cmd) (C : ℕ), ∀ (s : Slice) parent env time cells depth deck base,
      DeckCap base deck →
      (∀ d b, DeckCap b d →
        BoundedFits (parent :: env) parent (pile 0 s.child.input d) (pile 0 s.child.output d)
          time (b+cells) depth) →
      let localCost := C*(packetVolume s.parent+1)
      BoundedFits (parent :: env) (prep.join (.again 0)) (pile 0 s.input deck)
        (pile 0 s.child.output deck)
        (localCost+time+3) (base+max localCost cells) (max (localCost+1) depth) := by
  obtain ⟨prep,C,ready⟩ := preparePacket
  refine ⟨prep,C,?_⟩
  intro s parent env time cells depth deck base park recurse localCost
  have prepared : BoundedFits (parent :: env) prep (pile 0 s.input deck)
      (pile 0 s.child.input deck) localCost (base+localCost) localCost :=
    ready s (parent :: env) deck base park
  have front := prepared.mono (cap' := base + max localCost cells) le_rfl
    (Nat.add_le_add_left (le_max_left localCost cells) base) le_rfl
  have jump := ((recurse deck base park).again0).mono (cap' := base + max localCost cells) le_rfl
    (Nat.add_le_add_left (le_max_right localCost cells) base) (le_max_right (localCost+1) depth)
  exact (front.join jump (le_max_left (localCost+1) depth)).mono
    (show localCost + (time+1) + 2 ≤ localCost+time+3 by omega) le_rfl le_rfl

set_option maxHeartbeats 400000 in
/-- A cutoff swap may select narrow slots in an arbitrarily wide parent.
One fixed command runs the direct leaf on the changed header. -/
theorem swapBounded (K : ℕ) :
    BoundedTask (fun s : {s : Slice // s.width ≤ K} => packetVolume s.val.parent)
      (fun s => packetVolume s.val.parent) (input ∘ Subtype.val) (fun s => s.val.child.output) := by
  let I := {s : Slice // s.width ≤ K}
  let childAt (s : I) : {p : Packet // p.n ≤ K} := ⟨s.val.child, s.property⟩
  obtain ⟨op, run⟩ := AdaptivePacketDirect.directPacketRuns K
  obtain ⟨C, budget⟩ := childVolume
  have runAt : BoundedTask (fun s : I => packetVolume s.val.child) (fun s => packetVolume s.val.child)
      (fun s => s.val.child.input) (fun s => s.val.child.output) := ⟨op, run.on childAt⟩
  let cost (s : I) := packetVolume s.val.parent
  have leaf : BoundedTask cost cost (fun s : I => s.val.child.input) (fun s => s.val.child.output) :=
    runAt.bound C C
    (fun s => budget s.val) (fun s => budget s.val)
  have prep : BoundedTask cost cost (fun s : I => s.val.input) (fun s => s.val.child.input) :=
    preparePacket.on (Subtype.val : I → Slice)
  have sequence : BoundedTask (fun s => cost s + cost s) (fun s => max (cost s) (cost s))
      (fun s : I => s.val.input) (fun s => s.val.child.output) := prep.compose leaf
  exact sequence.bound (time' := cost) (space' := cost) 2 1
    (fun s => by rw [Nat.two_mul]; omega)
    (fun s => by simp only [max_self, Nat.one_mul, le_refl])

#print axioms exchange_split
#print axioms issueSlice
#print axioms swapBounded

/-- Compile the physical child headers from a shared bank header and a list
of slot tickets. All calls in the list operate on the same current bank. -/
theorem preparedHeaders {I : Type*} {r : Regime I} (uses : I → List Slice) (header : I → Header)
    (source : r.Has (fun i => (header i, (uses i).map ticket)))
    (same : ∀ i s, s ∈ uses i → s.parentHeader = header i) :
    r.Small (fun i => InterchangeBatch.headers (fun s : Slice => s.child.description) (uses i)) := by
  have program : Poly (polyPush (fun x : Header × Ticket => selectedHeader x.swap)) :=
    Poly.push (default : Header) (default : Ticket) (Easy.exchange.compose selectedHeader_easy).poly
  have work := source.thenDo program
  have eq (i : I) : send (polyPush (fun x : Header × Ticket => selectedHeader x.swap)
      (header i, (uses i).map ticket)) =
      InterchangeBatch.headers (fun s : Slice => s.child.description) (uses i) := by
    rw [← Task.forest_send]
    simp only [polyPush, List.map_map, Task.forest_map, InterchangeBatch.headers]
    apply List.recOn (motive := fun qs => (∀ s ∈ qs, s.parentHeader = header i) →
      Task.forest (fun s => send (selectedHeader ((header i, s.ticket).swap))) qs =
      Task.forest (fun s : Slice => s.child.description) qs) (uses i) _ _ (same i)
    · intro _
      rfl
    · intro s rest ih agree
      have hd : send (selectedHeader ((header i, s.ticket).swap)) = s.child.description := by
        change send (selectedHeader (s.ticket, header i)) = s.child.description
        rw [← agree s List.mem_cons_self, selectedHeader_eq]
      rw [Task.forest_cons, Task.forest_cons, hd, ih fun q hq => agree q (List.mem_cons_of_mem _ hq)]
  change r.Small (fun i => send (polyPush (fun x : Header × Ticket => selectedHeader x.swap)
    (header i, (uses i).map ticket))) at work
  simpa only [eq] using work

#print axioms preparedHeaders

end Slice

/-- The same slot ticket can be used on any packet of the given width. -/
structure Cut (n : ℕ) where
  leftOffset : ℕ
  rightOffset : ℕ
  width : ℕ
  leftFits : leftOffset + width ≤ n
  rightFits : rightOffset + width ≤ n

namespace Cut

def ticket {n : ℕ} (c : Cut n) : Slice.Ticket :=
  (tally c.leftOffset, tally c.rightOffset, tally c.width)

def request {n : ℕ} (c : Cut n) (p : Packet) (h : p.n = n) : Slice :=
  ⟨p, c.leftOffset, c.rightOffset, c.width, h.symm ▸ c.leftFits, h.symm ▸ c.rightFits⟩

private def scheduleAt {n : ℕ} : List (Cut n) → (p : Packet) → p.n = n → List Slice × Packet
  | [], p, _ => ([], p)
  | c :: cs, p, h =>
    let s := c.request p h
    let tail := scheduleAt cs s.result h
    (s :: tail.1, tail.2)

/-- Compute the child occurrences and final packet for an ordered list of
exchanges on one bank. Each child sees the previous child's exact reply. -/
def schedule (p : Packet) (cs : List (Cut p.n)) : List Slice × Packet := scheduleAt cs p rfl

def hits {n : ℕ} (c : Cut n) (j : ℕ) : Bool :=
  decide (c.leftOffset ≤ j ∧ j < c.leftOffset+c.width)

/-- The read permutation of a schedule is the parity of visits to a digit. -/
def digitMask {n : ℕ} : List (Cut n) → ℕ → Bool
  | [], _ => false
  | c :: cs, j => Bool.xor (digitMask cs j) (c.hits j)

theorem digitMask_append {n : ℕ} (cs ds : List (Cut n)) (j : ℕ) :
    digitMask (cs ++ ds) j = Bool.xor (digitMask ds j) (digitMask cs j) := by
  induction cs with
  | nil => simp [digitMask]
  | cons c cs ih =>
    simp only [List.cons_append,digitMask,ih]
    cases digitMask cs j <;> cases digitMask ds j <;> cases c.hits j <;> rfl

private theorem digitMask_false {n : ℕ} (cs : List (Cut n)) (j : ℕ)
    (noneHit : ∀ c ∈ cs, c.hits j = false) : digitMask cs j = false := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [digitMask, noneHit c List.mem_cons_self]
    rw [ih (fun d hd => noneHit d (List.mem_cons_of_mem _ hd))]
    rfl

private theorem digitMask_map_unique {n : ℕ} {I : Type} [DecidableEq I] (xs : List I)
    (distinct : xs.Nodup) (make : I → Cut n) (j : ℕ) (key : I)
    (hit : ∀ i, (make i).hits j = decide (i = key)) :
    digitMask (xs.map make) j = decide (key ∈ xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp distinct
    simp only [List.map_cons,digitMask,ih nd,hit,List.mem_cons]
    by_cases hx : x = key
    · subst x
      simp [absent]
    · have hy : key ≠ x := Ne.symm hx
      simp [hx,hy]

private theorem digitMask_slots {n count start width : ℕ} (make : Fin count → Cut n)
    (shape : ∀ i, (make i).leftOffset = start+i.val*width ∧ (make i).width = width)
    (j : ℕ) :
    digitMask ((List.finRange count).map make) j = decide (start ≤ j ∧ j < start+count*width) := by
  have miss (h : ∀ i : Fin count, ¬ (start+i.val*width ≤ j ∧ j < start+i.val*width+width)) :
      digitMask ((List.finRange count).map make) j = false := by
    apply digitMask_false
    intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    simpa only [hits,(shape i).1,(shape i).2,decide_eq_false_iff_not] using h i
  by_cases zero : width = 0
  · rw [miss (fun i => by rw [zero]; omega)]
    simp [zero]
  by_cases earlier : start ≤ j
  · let slot := (j-start)/width
    have positive := Nat.pos_of_ne_zero zero
    have inside (i : Fin count) :
        start+i.val*width ≤ j ∧ j < start+i.val*width+width ↔ i.val = slot := by
      calc
        _ ↔ i.val*width ≤ j-start ∧ j-start < (i.val+1)*width := by
          rw [Nat.add_mul,Nat.one_mul]
          omega
        _ ↔ i.val ≤ slot ∧ slot < i.val+1 := by
          dsimp only [slot]
          rw [Nat.le_div_iff_mul_le positive,Nat.div_lt_iff_lt_mul positive]
        _ ↔ _ := by omega
    have cover : slot < count ↔ start ≤ j ∧ j < start+count*width := by
      dsimp only [slot]
      rw [Nat.div_lt_iff_lt_mul positive]
      omega
    by_cases valid : slot < count
    · let key : Fin count := ⟨slot,valid⟩
      have hit (i : Fin count) : (make i).hits j = decide (i = key) := by
        rw [Bool.eq_iff_iff]
        simpa only [hits,(shape i).1,(shape i).2,decide_eq_true_eq,Fin.ext_iff] using inside i
      rw [digitMask_map_unique _ (List.nodup_finRange count) make j key hit]
      simp [List.mem_finRange,cover.mp valid]
    · rw [miss (fun i h => valid ((inside i).mp h ▸ i.isLt))]
      simp [show ¬ (start ≤ j ∧ j < start+count*width) from fun h => valid (cover.mpr h)]
  · rw [miss (fun i h => earlier ((Nat.le_add_right _ _).trans h.1))]
    simp [earlier]

private theorem scheduleAt_swapped {n : ℕ} (cs : List (Cut n))
    (aligned : ∀ c ∈ cs, c.rightOffset = c.leftOffset) :
    ∀ (p : Packet) (h : p.n = n), SwappedOn (digitMask cs) p (scheduleAt cs p h).2 := by
  induction cs with
  | nil => intro p h x; exact ⟨x,rfl,AddressSwap.same x⟩
  | cons c cs ih =>
    intro p h
    let s := c.request p h
    have first : SwappedOn c.hits p s.result := by
      intro y
      exact ⟨s.exchange y,rfl,s.exchange_aligned (aligned c List.mem_cons_self) y⟩
    have rest := ih (fun e he => aligned e (List.mem_cons_of_mem _ he)) s.result h
    exact first.trans rest

theorem schedule_swapped (p : Packet) (cs : List (Cut p.n))
    (aligned : ∀ c ∈ cs, c.rightOffset = c.leftOffset) :
    SwappedOn (digitMask cs) p (schedule p cs).2 :=
  scheduleAt_swapped cs aligned p rfl

#print axioms schedule_swapped
#print axioms SwappedOn.fullRows

private theorem scheduleAt_spec {n : ℕ} (cs : List (Cut n)) :
    ∀ (p : Packet) (h : p.n = n),
    let planned := scheduleAt cs p h
    InterchangeBatch.Chain (fun s : Slice => Slice.payload s.parent) (fun s => s.child.output)
        (Slice.payload p) planned.1 (Slice.payload planned.2) ∧
      planned.1.map Slice.ticket = cs.map ticket ∧
      (∀ s ∈ planned.1, s.parentHeader = (tally p.n, shape p.P, shape p.G, shape p.B)) := by
  induction cs with
  | nil =>
    intro p h
    exact ⟨.nil _, rfl, by simp [scheduleAt]⟩
  | cons c cs ih =>
    intro p h
    let s := c.request p h
    obtain ⟨chain,tickets,common⟩ := ih s.result h
    refine ⟨?_, ?_, ?_⟩
    · rw [s.resultPayload] at chain
      exact .cons s chain
    · exact congrArg (List.cons s.ticket) tickets
    · intro q present
      change q ∈ s :: (scheduleAt cs s.result h).1 at present
      rcases List.mem_cons.mp present with rfl | later
      · rfl
      · exact common q later

theorem schedule_spec (p : Packet) (cs : List (Cut p.n)) :
    let planned := schedule p cs
    InterchangeBatch.Chain (fun s : Slice => Slice.payload s.parent) (fun s => s.child.output)
        (Slice.payload p) planned.1 (Slice.payload planned.2) ∧
      planned.1.map Slice.ticket = cs.map ticket ∧
      (∀ s ∈ planned.1, s.parentHeader = (tally p.n, shape p.P, shape p.G, shape p.B)) :=
  scheduleAt_spec cs p rfl

#print axioms schedule_spec

private theorem scheduleAt_width_volume {n : ℕ} (cs : List (Cut n)) :
    ∀ (p : Packet) (h : p.n = n),
      ((scheduleAt cs p h).1.map (fun s => s.child.n) = cs.map Cut.width) ∧
      (∀ s ∈ (scheduleAt cs p h).1, AdaptivePacketDirect.volume s.parent = AdaptivePacketDirect.volume p) := by
  induction cs with
  | nil =>
    intro p h
    exact ⟨rfl, by simp [scheduleAt]⟩
  | cons c cs ih =>
    intro p h
    let s := c.request p h
    have tail := ih s.result h
    refine ⟨congrArg (List.cons c.width) tail.1, ?_⟩
    intro q hq
    change q ∈ s :: (scheduleAt cs s.result h).1 at hq
    rcases List.mem_cons.mp hq with rfl | later
    · rfl
    · exact tail.2 q later

/-- The exact emitted widths are the ticket widths. The workspace after a
bank exchange keeps the original packet size, so one child-volume factor
applies to every occurrence in the schedule. -/
theorem schedule_resources : ∃ C : ℕ, ∀ (p : Packet) (cs : List (Cut p.n)),
    let issued := (schedule p cs).1.map Slice.child
    issued.map Packet.n = cs.map Cut.width ∧
      ∀ q ∈ issued, AdaptivePacketDirect.volume q + 1 ≤ C * (AdaptivePacketDirect.volume p + 1) := by
  obtain ⟨C, cap⟩ := Slice.childVolume
  refine ⟨C, fun p cs => ?_⟩
  obtain ⟨widths, sizes⟩ := scheduleAt_width_volume cs p rfl
  refine ⟨by simpa only [schedule, List.map_map, Function.comp_def] using widths, ?_⟩
  intro q seen
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp seen
  simpa only [sizes s hs] using cap s

#print axioms schedule_resources

private theorem scheduleAt_result_volume {n : ℕ} (cs : List (Cut n)) :
    ∀ (p : Packet) (h : p.n = n),
      AdaptivePacketDirect.volume (scheduleAt cs p h).2 = AdaptivePacketDirect.volume p := by
  induction cs with
  | nil => intro p h; rfl
  | cons c cs ih =>
    intro p h
    let s := c.request p h
    exact ih s.result h

/-- After the last child returns, the bank still has its original geometry
and record width. -/
theorem schedule_result_volume (p : Packet) (cs : List (Cut p.n)) :
    AdaptivePacketDirect.volume (schedule p cs).2 = AdaptivePacketDirect.volume p :=
  scheduleAt_result_volume cs p rfl

private theorem scheduleAt_result_geometry {n : ℕ} (cs : List (Cut n)) :
    ∀ (p : Packet) (h : p.n = n),
      let q := (scheduleAt cs p h).2
      q.n = p.n ∧ q.P = p.P ∧ q.G = p.G ∧ q.B = p.B := by
  induction cs with
  | nil => intro p h; exact ⟨rfl,rfl,rfl,rfl⟩
  | cons c cs ih =>
    intro p h
    let s := c.request p h
    exact ih s.result h

/-- A schedule only changes the records' contents. The next stage can use
the descriptor of the original bank. -/
theorem schedule_result_geometry (p : Packet) (cs : List (Cut p.n)) :
    let q := (schedule p cs).2
    q.n = p.n ∧ q.P = p.P ∧ q.G = p.G ∧ q.B = p.B :=
  scheduleAt_result_geometry cs p rfl

theorem schedule_payload_bound (p : Packet) (cs : List (Cut p.n)) :
    let plan := schedule p cs
    (∀ s ∈ plan.1, (Slice.payload s.parent).count ≤ 2*(AdaptivePacketDirect.volume p+1)) ∧
    (Slice.payload plan.2).count ≤ 2*(AdaptivePacketDirect.volume p+1) := by
  have payloadBound (q : Packet) : (Slice.payload q).count ≤ 2*(AdaptivePacketDirect.volume q+1) := by
    have h := AdaptivePacketDirect.input_count q
    change q.description.count + (Slice.payload q).count + 1 ≤ _ at h
    omega
  have volume := (scheduleAt_width_volume cs p rfl).2
  exact ⟨fun s hs => by simpa only [volume s hs] using payloadBound s.parent,
    by simpa only [schedule_result_volume] using payloadBound (schedule p cs).2⟩

/-- The two reserve ranges follow the leading fragment, on either side of
the main slots. Each ticket exchanges the same slot in both fields. -/
def reserveCuts {n : ℕ} (fragment reserve main width : ℕ)
    (fit : fragment + (reserve + main + reserve)*width ≤ n) : List (Cut n) :=
  let cut (j : ℕ) (inside : j < reserve + main + reserve) : Cut n :=
    let bound : fragment + j*width + width ≤ n := by
      rw [Nat.add_assoc, ← Nat.succ_mul]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right width inside) fragment).trans fit
    ⟨fragment+j*width, fragment+j*width, width, bound, bound⟩
  (List.finRange reserve).map (fun j => cut j.val (by omega)) ++
    (List.finRange reserve).map (fun j => cut (reserve+main+j.val) (by omega))

@[simp] theorem reserveCuts_length {n fragment reserve main width : ℕ}
    (fit : fragment + (reserve+main+reserve)*width ≤ n) :
    (reserveCuts fragment reserve main width fit).length = 2*reserve := by
  simp only [reserveCuts, List.length_append, List.length_map, List.length_finRange]
  omega

theorem reserveCuts_aligned {n fragment reserve main width : ℕ}
    (fit : fragment + (reserve+main+reserve)*width ≤ n) :
    ∀ c ∈ reserveCuts fragment reserve main width fit, c.rightOffset = c.leftOffset := by
  intro c hc
  simp only [reserveCuts,List.mem_append,List.mem_map] at hc
  rcases hc with ⟨j,_,rfl⟩ | ⟨j,_,rfl⟩ <;> rfl

theorem reserveCuts_mask {n fragment reserve main width : ℕ}
    (fit : fragment + (reserve+main+reserve)*width ≤ n) (j : ℕ) :
    digitMask (reserveCuts fragment reserve main width fit) j =
      Bool.xor (decide (fragment+(reserve+main)*width ≤ j ∧
        j < fragment+(reserve+main)*width+reserve*width))
        (decide (fragment ≤ j ∧ j < fragment+reserve*width)) := by
  simp only [reserveCuts,digitMask_append]
  apply congrArg₂ Bool.xor
  · apply digitMask_slots (start := fragment+(reserve+main)*width) (width := width)
    intro i
    constructor
    · simp only [Nat.add_mul,Nat.add_assoc]
    · rfl
  · exact digitMask_slots (start := fragment) (width := width) _ (fun _ => ⟨rfl,rfl⟩) _

abbrev ReserveGeometry := Tally × Tally × Tally × Tally

private def multiplyTally (p : Tally × Tally) : Tally := (p.1.map (fun _ => p.2)).flatten

private theorem multiplyTally_poly : Poly multiplyTally :=
  (Packed.chamber (X := Tally)).compose Easy.flatten.poly

private theorem multiplyTally_eq (a b : ℕ) : multiplyTally (tally a, tally b) = tally (a*b) := by
  induction a with
  | zero => simp [multiplyTally, tally]
  | succ a ih =>
    change ((tally (a+1)).map (fun _ => tally b)).flatten = _
    rw [tally_succ, List.map_cons, List.flatten_cons]
    change tally b ++ multiplyTally (tally a, tally b) = _
    rw [ih, Nat.succ_mul, Nat.add_comm (a*b)]
    simp only [tally, List.replicate_add]

private def reserveOrdinals (p : ReserveGeometry) : List Tally :=
  Iter.lineup p.2.1 ++ polyPush (fun q : Tally × Tally => q.1 ++ q.2)
    (p.2.1 ++ p.2.2.1, Iter.lineup p.2.1)

private theorem reserveOrdinals_poly : Poly reserveOrdinals := by
  have count : Poly (fun p : ReserveGeometry => p.2.1) := by fun_prop
  have early : Poly (fun p : ReserveGeometry => Iter.lineup p.2.1) := count.compose Iter.poly_line
  have start : Easy (fun p : ReserveGeometry => p.2.1 ++ p.2.2.1) := by fun_prop
  exact (early.pair ((start.poly.pair early).compose (Poly.push [] [] Easy.append.poly))).compose
    Easy.append.poly

private def reserveTicket (p : (Tally × Tally) × Tally) : Slice.Ticket :=
  let offset := p.1.1 ++ multiplyTally (p.2,p.1.2)
  (offset, offset, p.1.2)

private theorem reserveTicket_poly : Poly reserveTicket := by
  have arg : Easy (fun p : (Tally × Tally) × Tally => (p.2,p.1.2)) := by fun_prop
  have head : Easy (fun p : (Tally × Tally) × Tally => p.1.1) := by fun_prop
  have width : Easy (fun p : (Tally × Tally) × Tally => p.1.2) := by fun_prop
  have offset := (head.poly.pair (arg.poly.compose multiplyTally_poly)).compose Easy.append.poly
  exact offset.pair (offset.pair width.poly)

/-- Physical ticket list from the four computed unary dimensions. -/
def reserveTickets (p : ReserveGeometry) : List Slice.Ticket :=
  polyPush reserveTicket ((p.1,p.2.2.2), reserveOrdinals p)

theorem reserveTickets_eq {n fragment reserve main width : ℕ}
    (fit : fragment + (reserve+main+reserve)*width ≤ n) :
    reserveTickets (tally fragment,tally reserve,tally main,tally width) =
      (reserveCuts fragment reserve main width fit).map ticket := by
  have appendTally (a b : ℕ) : tally a ++ tally b = tally (a+b) := by
    simp only [tally, List.replicate_add]
  simp only [reserveTickets, reserveOrdinals, Iter.lineup, tally_length, List.ofFn_eq_map,
    polyPush, List.map_append, List.map_map, reserveCuts, Function.comp_def]
  apply congrArg₂ List.append <;> apply List.map_congr_left <;> intro j _
  all_goals simp only [reserveTicket, ticket, Fin.val_cast, appendTally, multiplyTally_eq]

private theorem reserveTickets_poly : Poly reserveTickets := by
  have dimensions : Easy (fun p : ReserveGeometry => (p.1,p.2.2.2)) := by fun_prop
  exact (dimensions.poly.pair reserveOrdinals_poly).compose (Poly.push ([],[]) [] reserveTicket_poly)

theorem reserveTickets_bounded :
    ∃ C d : ℕ, let work (p : ReserveGeometry) := C*(size p+1)^d
    BoundedTask work (fun p => size p + work p) (fun p => send p) (fun p => send (reserveTickets p)) := by
  obtain ⟨_, ⟨d,C,bound⟩, task⟩ := reserveTickets_poly
  exact ⟨C,d, BoundedTask.of_time (task.mono bound)⟩

/-- Attach the generated reserve tickets to the header sent to the recursive
slice batch. -/
theorem reserveCuts_has {I : Type*} {r : Regime I} (p : I → Packet) (header : I → Header)
    (fragment reserve main width : I → ℕ)
    (fit : ∀ i, fragment i + (reserve i + main i + reserve i)*width i ≤ (p i).n)
    (geometry : r.Has (fun i => (header i, (tally (fragment i), tally (reserve i),
      tally (main i), tally (width i))))) :
    r.Has (fun i => (header i, (reserveCuts (fragment i) (reserve i) (main i) (width i) (fit i)).map ticket)) := by
  have keep : Poly (fun q : Header × ReserveGeometry => (q.1, reserveTickets q.2)) :=
    Easy.fst.poly.pair (Easy.snd.poly.compose reserveTickets_poly)
  have emitted := geometry.thenDo keep
  change r.Has (fun i => (header i, reserveTickets (tally (fragment i), tally (reserve i),
    tally (main i), tally (width i)))) at emitted
  convert emitted using 1
  exact funext fun i => congrArg (Prod.mk (header i)) (reserveTickets_eq (fit i)).symm

#print axioms reserveTickets_eq
#print axioms reserveTickets_bounded
#print axioms reserveCuts_has

/-- The prefix and the uncovered tail are exchanged one bit at a time. -/
def edgeCuts {n head tail : ℕ} (ordered : head ≤ tail) (inside : tail ≤ n) :
    List (Cut n) :=
  (List.finRange head).map (fun j => ⟨j.val,j.val,1,by omega,by omega⟩) ++
    (List.finRange (n-tail)).map (fun j =>
      ⟨tail+j.val,tail+j.val,1,by omega,by omega⟩)

@[simp] theorem edgeCuts_length {n head tail : ℕ} (ordered : head ≤ tail) (inside : tail ≤ n) :
    (edgeCuts ordered inside).length = head+(n-tail) := by
  simp [edgeCuts]

theorem edgeCuts_width {n head tail : ℕ} (ordered : head ≤ tail) (inside : tail ≤ n)
    (c : Cut n) (mem : c ∈ edgeCuts ordered inside) : c.width = 1 := by
  simp only [edgeCuts, List.mem_append, List.mem_map] at mem
  rcases mem with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;> rfl

theorem edgeCuts_aligned {n head tail : ℕ} (ordered : head ≤ tail) (inside : tail ≤ n) :
    ∀ c ∈ edgeCuts ordered inside, c.rightOffset = c.leftOffset := by
  intro c hc
  simp only [edgeCuts,List.mem_append,List.mem_map] at hc
  rcases hc with ⟨j,_,rfl⟩ | ⟨j,_,rfl⟩ <;> rfl

theorem edgeCuts_mask {n head tail : ℕ} (ordered : head ≤ tail) (inside : tail ≤ n) (j : ℕ) :
    digitMask (edgeCuts ordered inside) j =
      Bool.xor (decide (tail ≤ j ∧ j < n)) (decide (j < head)) := by
  simp only [edgeCuts,digitMask_append]
  calc
    _ = Bool.xor (decide (tail ≤ j ∧ j < tail+(n-tail)*1))
        (decide (0 ≤ j ∧ j < 0+head*1)) := by
      apply congrArg₂ Bool.xor
      · exact digitMask_slots _ (fun _ => by simp) _
      · exact digitMask_slots _ (fun _ => by simp) _
    _ = _ := by simp [Nat.add_sub_of_le inside]

#print axioms reserveCuts_mask
#print axioms edgeCuts_mask

private theorem fullDigitMask {fragment mainStart mainEnd tail n j : ℕ}
    (first : fragment ≤ mainStart) (middle : mainStart ≤ mainEnd)
    (last : mainEnd ≤ tail) (inside : j < n) :
    Bool.xor (Bool.xor (decide (tail ≤ j ∧ j < n)) (decide (j < fragment)))
      (Bool.xor (Bool.xor (decide (mainEnd ≤ j ∧ j < tail))
        (decide (fragment ≤ j ∧ j < mainStart))) (decide (mainStart ≤ j ∧ j < mainEnd))) = true := by
  simp only [inside, and_true]
  by_cases hTail : tail ≤ j
  · simp [hTail, show ¬ j < tail by omega, show ¬ j < fragment by omega,
      show ¬ j < mainStart by omega, show ¬ j < mainEnd by omega]
  by_cases hMainEnd : mainEnd ≤ j
  · simp [hTail, hMainEnd, show j < tail by omega, show ¬ j < fragment by omega,
      show ¬ j < mainStart by omega, show ¬ j < mainEnd by omega]
  by_cases hMainStart : mainStart ≤ j
  · simp [hTail, hMainEnd, hMainStart, show j < mainEnd by omega, show ¬ j < mainStart by omega,
      show ¬ j < fragment by omega]
  by_cases hFragment : fragment ≤ j
  · simp [hTail, hMainEnd, hMainStart, hFragment, show j < mainStart by omega, show ¬ j < fragment by omega]
  · simp [hTail, hMainEnd, hMainStart, hFragment, show j < fragment by omega]

/-- The reserve and edge schedules complete the exchange of the main slots. -/
theorem finishMainSwap {source afterMain : Packet} {fragment reserve main width : ℕ}
    (geometry : afterMain.n = source.n ∧ afterMain.P = source.P ∧
      afterMain.G = source.G ∧ afterMain.B = source.B)
    (fit : fragment+(reserve+main+reserve)*width ≤ afterMain.n)
    (center : SwappedOn (fun j => decide (fragment+reserve*width ≤ j ∧
      j < fragment+(reserve+main)*width)) source afterMain) :
    let tail := fragment+(reserve+main+reserve)*width
    let reserves := reserveCuts fragment reserve main width fit
    let afterReserve := (schedule afterMain reserves).2
    let stable := schedule_result_geometry afterMain reserves
    let edges := edgeCuts (tail := tail) (Nat.le_add_right fragment _) (fit.trans_eq stable.1.symm)
    let result := (schedule afterReserve edges).2
    result.rows.tab result.bits = source.rows.tab (source.bits ∘ swapper source.P source.G source.B) := by
  intro tail reserves afterReserve stable edges result
  have swappedReserve := schedule_swapped afterMain reserves (reserveCuts_aligned fit)
  have swappedEdge := schedule_swapped afterReserve edges
    (edgeCuts_aligned (Nat.le_add_right fragment _) (fit.trans_eq stable.1.symm))
  have swapped := (center.trans swappedReserve).trans swappedEdge
  have edgeGeometry := schedule_result_geometry afterReserve edges
  apply swapped.fullRows
  · exact ⟨edgeGeometry.1.trans (stable.1.trans geometry.1),
      edgeGeometry.2.1.trans (stable.2.1.trans geometry.2.1),
      edgeGeometry.2.2.1.trans (stable.2.2.1.trans geometry.2.2.1),
      edgeGeometry.2.2.2.trans (stable.2.2.2.trans geometry.2.2.2)⟩
  · intro j hj
    dsimp only [reserves,edges]
    rw [edgeCuts_mask,reserveCuts_mask]
    have inside : j < afterReserve.n := (stable.1.trans geometry.1).symm ▸ hj
    have tailEq : fragment+(reserve+main)*width+reserve*width = tail := by
      simp only [tail,Nat.add_mul,Nat.add_assoc]
    rw [tailEq]
    exact fullDigitMask (Nat.le_add_right _ _)
      (Nat.add_le_add_left (Nat.mul_le_mul_right width (Nat.le_add_right reserve main)) fragment)
      ((Nat.le_add_right _ _).trans_eq tailEq) inside

#print axioms finishMainSwap

private def edgeTickets (p : Tally × Tally × Tally) : List Slice.Ticket :=
  let offsets := Iter.lineup p.1 ++ polyPush (fun q : Tally × Tally => q.1 ++ q.2)
    (p.2.1, Iter.lineup p.2.2)
  polyPush (fun q : Unit × Tally => (q.2, q.2, tally 1)) ((), offsets)

private theorem edgeTickets_poly : Poly edgeTickets := by
  let Geometry := Tally × Tally × Tally
  have earlier : Poly (fun p : Geometry => Iter.lineup p.1) := Easy.fst.poly.compose Iter.poly_line
  have tailStart : Easy (fun p : Geometry => p.2.1) := by fun_prop
  have tailLen : Easy (fun p : Geometry => p.2.2) := by fun_prop
  have tailOffsets := (tailStart.poly.pair (tailLen.poly.compose Iter.poly_line)).compose
    (Poly.push [] [] Easy.append.poly)
  have offsets := (earlier.pair tailOffsets).compose Easy.append.poly
  have make : Easy (fun t : Unit × Tally => (t.2, t.2, tally 1)) := by fun_prop
  exact ((IntegerMultiplication.Code.Poly.const ()).pair offsets).compose (Poly.push () [] make.poly)

private theorem edgeTickets_eq {n head tail : ℕ} (ordered : head ≤ tail) (inside : tail ≤ n) :
    edgeTickets (tally head,tally tail,tally (n-tail)) = (edgeCuts ordered inside).map ticket := by
  have appendTally (a b : ℕ) : tally a ++ tally b = tally (a+b) := by
    simp only [tally, List.replicate_add]
  simp only [edgeTickets, Iter.lineup, tally_length, List.ofFn_eq_map, polyPush,
    List.map_append, List.map_map, edgeCuts, Function.comp_def]
  apply congrArg₂ List.append <;> apply List.map_congr_left <;> intro j _
  all_goals simp only [ticket, Fin.val_cast, appendTally]

/-- Produce the elementary swap tickets from the emitted fragment and
tail geometry, with the packet header retained for slice extraction. -/
theorem edgeCuts_has {I : Type*} {r : Regime I} (p : I → Packet) (header : I → Header)
    (head tail : I → ℕ) (ordered : ∀ i, head i ≤ tail i) (inside : ∀ i, tail i ≤ (p i).n)
    (geometry : r.Has (fun i => (header i, (tally (head i), tally (tail i), tally ((p i).n-tail i))))) :
    r.Has (fun i => (header i, (edgeCuts (ordered i) (inside i)).map ticket)) := by
  have keep : Poly (fun q : Header × (Tally × Tally × Tally) => (q.1, edgeTickets q.2)) :=
    Easy.fst.poly.pair (Easy.snd.poly.compose edgeTickets_poly)
  have emitted := geometry.thenDo keep
  change r.Has (fun i => (header i, edgeTickets (tally (head i), tally (tail i), tally ((p i).n-tail i)))) at emitted
  convert emitted using 1
  exact funext fun i => congrArg (Prod.mk (header i)) (edgeTickets_eq (ordered i) (inside i)).symm

#print axioms edgeCuts_has

end Cut

end

end OAI.Computability.NearSquareRoot.AdaptivePacketSlice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

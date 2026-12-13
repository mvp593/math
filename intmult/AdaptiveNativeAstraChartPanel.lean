/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartOrdinal

/-! Serialize a bank whose outer (label,prefix,shift,clock) axis cannot
in general be a single legal `Packet` dimension. One extra binary dimension
suffices. Fill the end by copying a prefix; no per-record indices or zero
rulers are needed. -/
namespace AdaptiveTape.NativeAstraChart
open OAI.Computability.IntegerMultiplication Code Strip Strip.Dims Loom Adic
open OAI.Computability.NearSquareRoot InterchangeROMBinary AdaptivePacketSlice
noncomputable section
set_option maxHeartbeats 1200000

abbrev Rows := List (List Bool)

def lineUp (p : Packet) := stock 2 (2 :: p.P) p.G p.B p.n

theorem lineUp_count (p : Packet) : (lineUp p).count = 2 * p.rows.count := by
  unfold lineUp Packet.rows stock Loom.Path Loom.Board
  simp only [Series.count_cart,space,room_cons, Nat.mul_assoc]

structure Panel where
  p : Packet
  left : ℕ
  right : ℕ
  width : ℕ
  leftOK : left + width ≤ p.n
  rightOK : right + width ≤ p.n
  live : ℕ
  pref : ℕ
  short : pref ≤ 2 * room p.P * 2^left
  lo : p.rows.count ≤ live
  hi : live ≤ 2 * p.rows.count
  extent : count pref (2^width)
    (room (field 2 (p.n - (left + width)) ++ (p.G ++ field 2 right)))
    (room (field 2 (p.n - (right + width)) ++ p.B)) = live

namespace Panel
variable (a : Panel)

abbrev perm := exchange a.extent

theorem perm_involutive : Function.Involutive a.perm := exchange_involutive _

structure Payload (a : Panel) where
  w : ℕ
  words : Fin a.live → List Bool
  uniform : ∀ i, (words i).length = w

namespace Payload
variable {a} (v : a.Payload)

def bank : Rows := List.ofFn v.words

def extend : Rows := (v.bank ++ v.bank).take (2*a.p.rows.count)

theorem extend_length : v.extend.length = (lineUp a.p).count := by
  simp only [extend,List.length_take,List.length_append,bank,List.length_ofFn,lineUp_count]
  have := a.lo; omega

theorem extend_get (i : Fin a.live) : v.extend[i.val]? = some (v.words i) := by
  rw [extend,List.getElem?_take_of_lt (i.isLt.trans_le a.hi),
    List.getElem?_append_left (by rw [bank,List.length_ofFn]; exact i.isLt)]
  simp [bank]

theorem extend_width (y : List Bool) (hy : y ∈ v.extend) : y.length = v.w := by
  have hm := List.mem_of_mem_take hy
  simp only [List.mem_append,or_self,bank,List.mem_ofFn] at hm
  obtain ⟨i,rfl⟩ := hm
  exact v.uniform i

def parent : Packet where
  P := 2 :: a.p.P
  G := a.p.G
  B := a.p.B
  n := a.p.n
  w := v.w
  admissible := by
    intro d hd
    rw [List.cons_append,List.cons_append,List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact ⟨le_rfl,Net.Shuttle.base_large.le⟩
    · exact a.p.admissible d hd
  bits := (lineUp a.p).untab v.extend v.extend_length
  exactWidth := fun _ => v.extend_width _ (List.getElem_mem _)

theorem parent_tab : v.parent.rows.tab v.parent.bits = v.extend :=
  (lineUp a.p).recover _ v.extend_length

def cut : Slice := ⟨v.parent,a.left,a.right,a.width,a.leftOK,a.rightOK⟩

theorem cut_pref : a.pref ≤ room v.cut.before := by
  change _ ≤ room ((2 :: a.p.P) ++ field 2 a.left)
  rw [room_cat, room_cons, room_field]; exact a.short

def answer : Rows := List.ofFn (v.words ∘ a.perm)

theorem answer_eq :
    (v.cut.child.rows.tab (v.cut.child.bits ∘ swapper _ _ _)).take a.live = v.answer :=
  reply_take v.cut v.cut_pref a.extent v.words (fun i => by
    change (v.parent.rows.tab v.parent.bits)[i.val]? = _
    rw [v.parent_tab]; exact v.extend_get i)

def reply : Rows := v.cut.child.rows.tab (v.cut.child.bits ∘ swapper _ _ _)

theorem child_output : v.cut.child.output = send v.reply :=
  stripe_eq' v.cut.child.rows (v.cut.child.bits ∘ swapper _ _ _)

theorem child_input : v.cut.input = send (v.cut.ticket, v.cut.parentHeader, v.extend) := by
  have h : Slice.payload v.parent = send v.extend := by
    exact (stripe_eq' v.parent.rows v.parent.bits).trans (congrArg send v.parent_tab)
  change Tree.fork (send v.cut.ticket) (Tree.fork v.parent.description (Slice.payload v.parent)) = _
  rw [h]; rfl

theorem count_reply : v.reply.length = 2 * a.p.rows.count :=
  (Series.card _ _).trans (v.cut.childRows.trans (lineUp_count _))

theorem parent_description : v.parent.description.count = a.p.description.count + 6 := by
  change size ((tally a.p.n,shape (2 :: a.p.P),shape a.p.G,shape a.p.B) : Header) =
    size ((tally a.p.n,shape a.p.P,shape a.p.G,shape a.p.B) : Header) + 6
  simp only [size_prod,shape_cons,size_cons,size_tally,tally_length]; omega

theorem parent_volume : AdaptivePacketDirect.volume v.parent =
    2 * a.p.rows.count * (v.w+1) + a.p.description.count + 6 := by
  change (lineUp a.p).count * (v.w+1) + v.parent.description.count = _
  rw [lineUp_count, parent_description, Nat.add_assoc]

end Payload
end Panel
#print axioms Panel.Payload.answer_eq
#print axioms Panel.Payload.child_input
#print axioms Panel.Payload.child_output
#print axioms Panel.Payload.parent_volume
end
end AdaptiveTape.NativeAstraChart
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

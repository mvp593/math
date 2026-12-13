/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartLayout
import AdaptiveNativeAstraChartPass
import AdaptiveNativeAstraChartSheet
import AdaptiveNativeSceneInputs

/-! A physical visit knows only its parent header, row marks, two slot
numbers and the bank to transform.  Width and every byte count below are
functions of the genuine production packet, including zero-width parents. -/
namespace AdaptiveTape.NativeAstraChart
open OAI.Computability.IntegerMultiplication.Code (Codec size send Tree Tally tally size_tally
  tally_length size_prod size_nil size_cons Easy ruler)
open OAI.Computability.IntegerMultiplication Bits Carry
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice
open NativeLabelWire NativeStrideGather NativeLiveFrame NativeMergeDims InterchangeFrameExec
open InterchangeStepLedger Layout
noncomputable section
set_option maxHeartbeats 340000
variable {cutoff parameter : ℕ} (D : Radices cutoff parameter)

def wordCap (m : ℕ) := (born (m+2)).length + 2

theorem wordCap_lo (m : ℕ) : Nat.clog 2 (m+2) + 2 ≤ wordCap m := by
  have h := value_lt (born (m+2))
  rw [birthValue] at h
  exact Nat.add_le_add_right (Nat.clog_le_of_le_pow h.le) 2

theorem wordCap_hi (m : ℕ) : wordCap m ≤ m+4 := by
  have h := birthLen (m+2); unfold wordCap; omega

theorem serialize_size {n d : ℕ} (x : Fin n → Word) (h : ∀ i, (x i).length ≤ d) :
    size (serialize x) ≤ n*(2*d+4)+1 := by
  have he (xs : List Word) (hx : ∀ w ∈ xs, w.length ≤ d) :
      size (xs.map fun w => [w]) ≤ xs.length*(2*d+4)+1 := by
    induction xs with
    | nil => simp
    | cons w xs ih =>
      have hw := hx w List.mem_cons_self
      have hi := ih (fun u hu => hx u (List.mem_cons_of_mem _ hu))
      simp only [List.map_cons,size_cons,size_word,size_nil,List.length_cons]
      rw [Nat.succ_mul xs.length]; omega
  have ht := he (List.ofFn x) (fun w hw => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw; exact h i)
  simpa only [List.length_ofFn,List.map_ofFn,Function.comp_def,serialize] using ht

/-- Query input on the tape. Index `i` is part of the uniformity domain,
not an oracle for the data or for its permutation. -/
structure Selection (j : StrideStage cutoff parameter) where
  l : Loc j
  r : Loc j
  x : Fin (live j * (src j).w) → Word
  bound : ∀ k, (x k).length ≤ wordCap (m j)

structure Visit (D : Radices cutoff parameter) where
  i : WidePacket cutoff
  selection : Selection (D.job i)

namespace Visit
variable {D} (v : Visit D)

abbrev j := D.job v.i
abbrev p := v.i.val
abbrev l := v.selection.l
abbrev r := v.selection.r
abbrev x := v.selection.x
abbrev bound := v.selection.bound
abbrev arity := interchangeArity parameter v.p.n
abbrev cap := wordCap v.arity
abbrev V := packetVolume v.p
abbrev E := Entry.scale parameter v.i 100000
abbrev A := cross v.j v.l v.r

def sheet : Sheet := ⟨v.A,v.cap,v.x,v.bound⟩

abbrev Wire := (Radices.Meta × Tally × Tally) × TapeBuffer

def wire : Wire := ((D.context v.i,tally v.l.val,tally v.r.val),serialize v.x)

theorem paid : (v.V+1)*(v.arity+2) ≤ v.E := by
  apply Nat.mul_le_mul_left
  rw [Nat.add_comm]
  exact (pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))

theorem vol_paid : v.V + 1 ≤ v.E :=
  (Nat.le_mul_of_pos_right _ (by omega : 0 < v.arity+2)).trans v.paid

theorem n_le : v.p.n ≤ v.V := by
  have h : v.p.n ≤ v.p.description.count := by
    change v.i.val.n ≤ size (InterchangePivotHeader.packetHeader v.i)
    simp only [InterchangePivotHeader.packetHeader,size_prod,size_tally,tally_length]; omega
  exact h.trans (Nat.le_add_left _ _)

theorem loc_le (k : Loc v.j) : k.val < v.p.n :=
  k.isLt.trans_le (v.j.1.slotFits.trans (Nat.sub_le _ _))

theorem contract : v.sheet.child.n * v.arity ≤ v.p.n := width_drop v.j

theorem smaller : 0 < v.sheet.child.n ∧ v.sheet.child.n < v.p.n :=
  ⟨width_pos v.j,width_lt v.j⟩

theorem entries : v.sheet.N ≤ 2 * v.V := by
  change live v.j * (v.p.w+1) ≤ _
  have h : live v.j ≤ 2 * v.p.rows.count := (live_bounds v.j).2
  exact (Nat.mul_le_mul_right _ h).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

theorem payload_rate : v.sheet.packetCost ≤ (4*v.cap+9)*v.V := by
  rw [Sheet.packetCost,Panel.Payload.parent_volume]
  change 2 * v.p.rows.count * ((v.p.w+1)*(2*v.cap)+1) + v.p.description.count + 6 ≤ _
  have h : 1 ≤ v.V := (show 1 ≤ v.p.n from Nat.le_trans (Nat.succ_pos _) v.i.2).trans v.n_le
  have h₁ : v.p.rows.count * (v.p.w+1) ≤ v.V := Nat.le_add_right ..
  have h₂ : v.p.rows.count ≤ v.V := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans h₁
  have h₃ : v.p.description.count ≤ v.V := Nat.le_add_left ..
  have h₄ := Nat.mul_le_mul_left (4*v.cap) h₁
  rw [show 2 * v.p.rows.count * ((v.p.w+1)*(2*v.cap)+1) =
    4*v.cap * (v.p.rows.count * (v.p.w+1)) + 2*v.p.rows.count by ring,Nat.add_mul]; omega

theorem payload_paid : v.sheet.packetCost ≤ 16*v.E := by
  apply v.payload_rate.trans
  have h := wordCap_hi v.arity
  have hc : 4*v.cap+9 ≤ 16*(v.arity+2) := by unfold cap; omega
  refine (Nat.mul_le_mul hc (Nat.le_succ v.V)).trans ?_
  rw [Nat.mul_assoc,Nat.mul_comm (v.arity+2)]; exact Nat.mul_le_mul_left _ v.paid

theorem buffer_paid : size (serialize v.x) ≤ 14*v.E := by
  have h₁ : 2*v.cap+4 ≤ 6*(v.arity+2) := by
    have h := wordCap_hi v.arity; have h' : 0 < v.arity := m_pos v.j
    unfold cap; omega
  have h₂ : v.sheet.N*(2*v.cap+4) ≤ 12*v.E := by
    refine (Nat.mul_le_mul v.entries h₁).trans ?_
    calc 2*v.V*(6*(v.arity+2)) = 12*(v.V*(v.arity+2)) := by ring
      _ ≤ 12*v.E := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans v.paid)
  have h₃ := v.vol_paid
  exact (serialize_size v.x v.bound).trans (by
    change v.sheet.N*(2*v.cap+4)+1 ≤ _; omega)

theorem wire_paid : Fits (E : Visit D → ℕ) (fun z => size z.wire) := by
  obtain ⟨K,hK⟩ := D.metaStock.paid
  refine ⟨K+20,fun z => ?_⟩
  have hm : size (D.context z.i) ≤ K*z.E := hK _
  have hb := z.buffer_paid
  have hn := z.n_le.trans (Nat.le_succ _ |>.trans z.vol_paid)
  have hl := z.loc_le z.l; have hr := z.loc_le z.r
  rw [Nat.add_mul,Nat.mul_succ K]
  change size (D.context z.i) + (size (tally z.l.val) + size (tally z.r.val) + 1) + 1 +
    size (serialize z.x) + 1 ≤ _
  simp only [size_tally,tally_length]; omega

#print axioms contract
#print axioms smaller
#print axioms payload_rate
#print axioms wire_paid
end Visit
end
end AdaptiveTape.NativeAstraChart
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

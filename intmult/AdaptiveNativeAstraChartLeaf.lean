/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartRulers

/-! Per-pivot row input and cost. Only a thin header and one label's
markers are needed in the loop. No full input traversal per pivot. -/
namespace AdaptiveTape.NativeAstraChart.Slab
open OAI.Computability.IntegerMultiplication Code Bits Carry Strip Strip.Dims Adic
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice
open NativeLabelWire NativeStrideGather NativeLiveFrame NativeLiveFragment
open Layout InterchangeFrameExec InterchangeStepLedger
noncomputable section
set_option maxHeartbeats 700000
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter)

abbrev Compact := Header × Tally × Tally × Tally × List Tally

def marksOne := List.replicate (cells j) (tally (src j).w)

def compact : Compact := (headerVal (thin j),tally (small j),tally (f j),
  tally (2*wordCap (m j)),marksOne j)

abbrev total := (thin j).rows.count * ((thin j).w + 1)
abbrev rate := total j * (m j + 2)

variable {j}
theorem absorb (h : slack j) : labels j * total j ≤ (src j).rows.count * ((src j).w+1) := by
  unfold total; rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (pay h)

theorem row_le (j : StrideStage cutoff parameter) : (thin j).rows.count ≤ total j :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem one_le (j : StrideStage cutoff parameter) : 1 ≤ total j :=
  (Rulers.bounds _ _ (Nat.le_refl (thin j).n)).1.trans (row_le j)

theorem paid (j : StrideStage cutoff parameter) : total j ≤ rate j :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem dim_le (j : StrideStage cutoff parameter) : (thin j).n ≤ total j :=
  (Rulers.bounds _ _ (Nat.le_refl (thin j).n)).2.1.trans (row_le j)

theorem slots_le (j : StrideStage cutoff parameter) : slots j ≤ (thin j).n :=
  j.1.slotFits.trans (Nat.sub_le_sub_left (Nat.sub_le _ (small j)) _)

theorem m_le (j : StrideStage cutoff parameter) : m j ≤ total j :=
  (show m j ≤ slots j by unfold slots; omega).trans ((slots_le j).trans (dim_le j))

theorem cells_le (h : slack j) : cells j ≤ 2*(thin j).rows.count :=
  (panel h (main j ⟨0,m_pos j⟩) (main j ⟨0,m_pos j⟩)).hi

private theorem rulers_size (n w : ℕ) :
    size (List.replicate n (tally w)) = 2 * (n*(w+1)) + 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,size_cons,size_tally,tally_length,ih,Nat.succ_mul n]; omega

theorem marks_le (h : slack j) : size (marksOne j) ≤ 4 * total j + 1 := by
  rw [marksOne,rulers_size]
  have hh : cells j * (1+(src j).w) ≤ 2 * total j := by
    rw [Nat.add_comm]; exact (Nat.mul_le_mul_right _ (cells_le h)).trans (Nat.mul_assoc _ _ _).le
  rw [Nat.add_comm 1] at hh; omega

theorem compact_paid (h : slack j) : size (compact j) ≤ 80*total j := by
  have hh := (Rulers.header (thin j)).trans (Nat.mul_le_mul_left _ (row_le j))
  have hs := (small_n h).trans (dim_le j)
  have hf := (show f j ≤ (thin j).n from (Nat.le_add_left _ _).trans
    (inside h (main j ⟨0,m_pos j⟩))).trans (dim_le j)
  have hw := wordCap_hi (m j); have hm := m_le j
  have h₁ := one_le j; have hr := marks_le h
  simp only [compact,size_prod,size_tally,tally_length] at hh ⊢; omega

structure Leaf (cutoff parameter : ℕ) where
  j : StrideStage cutoff parameter
  ok : slack j
  l : Loc j
  r : Loc j
  x : Fin (cells j * (src j).w) → Word
  bound : ∀ k, (x k).length ≤ wordCap (m j)

namespace Leaf
variable (v : Leaf cutoff parameter)

abbrev cap := wordCap (m v.j)
abbrev E := rate v.j
abbrev T := total v.j

def sheet : Sheet := ⟨panel v.ok v.l v.r,v.cap,v.x,v.bound⟩

abbrev Wire := (Compact × Tally × Tally) × TapeBuffer

def wire : Wire := ((compact v.j,tally v.l.val,tally v.r.val),serialize v.x)

theorem count : v.sheet.N ≤ 2*v.T := by
  have h : cells v.j * (src v.j).w ≤ cells v.j * ((src v.j).w+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  exact (h.trans (Nat.mul_le_mul_right _ (cells_le v.ok))).trans (Nat.mul_assoc _ _ _).le

theorem buffer : size (serialize v.x) ≤ 16*v.E := by
  have h₁ : 2*v.cap+4 ≤ 6*(m v.j+2) := by
    have := wordCap_hi (m v.j); unfold cap; omega
  have h₂ : v.sheet.N * (2*v.cap+4) ≤ 12*v.E :=
    (Nat.mul_le_mul v.count h₁).trans (le_of_eq (by unfold E rate T; ring))
  have he : 1 ≤ v.E := (one_le _).trans (paid _)
  exact (serialize_size v.x v.bound).trans (by change v.sheet.N * (2*v.cap+4)+1 ≤ _; omega)

theorem wire_paid : NativeAstraChart.Fits (E : Leaf cutoff parameter → ℕ) (fun v => size v.wire) := by
  refine ⟨110,fun v => ?_⟩
  have hh := (compact_paid v.ok).trans (Nat.mul_le_mul_left _ (paid v.j))
  have h : slots v.j ≤ v.E := (slots_le _).trans ((dim_le _).trans (paid _))
  have hl := v.l.isLt; have hr := v.r.isLt; have hb := v.buffer
  change size (compact v.j) + (size (tally v.l.val) + size (tally v.r.val) + 1) + 1 +
    size (serialize v.x) + 1 ≤ _
  change size (compact v.j) ≤ 80*v.E at hh
  simp only [size_tally,tally_length]; omega

theorem cost : v.sheet.packetCost + 1 ≤ (4*v.cap+38)*v.T := by
  rw [Sheet.packetCost,Panel.Payload.parent_volume]
  let p := thin v.j
  change 2 * p.rows.count * (p.w * (2*v.cap)+1) + size (headerVal p) + 6 + 1 ≤ _
  have h := Rulers.header p
  have hh : 1 ≤ v.T := one_le _; have h₁ : p.rows.count ≤ v.T := row_le _
  have h₂ : p.rows.count * p.w ≤ v.T := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have h₃ := Nat.mul_le_mul_left (4*v.cap) h₂
  rw [show 2 * p.rows.count * (p.w*(2*v.cap)+1) =
    4*v.cap * (p.rows.count*p.w) + 2*p.rows.count by ring,Nat.add_mul]
  omega

theorem payload_paid : v.sheet.packetCost ≤ 28*v.E := by
  have hh : 4*v.cap+38 ≤ 28*(m v.j+2) := by
    have := wordCap_hi (m v.j); unfold cap; omega
  exact ((Nat.le_succ _).trans v.cost).trans ((Nat.mul_le_mul_right _ hh).trans
    (le_of_eq (by unfold E T rate; ring)))

#print axioms wire_paid
#print axioms payload_paid
end Leaf
end
end AdaptiveTape.NativeAstraChart.Slab
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

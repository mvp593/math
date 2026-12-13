/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartGrid
import AdaptiveNativeLabelBitRead
import AdaptiveNativeUnwire

/-! The actual `StrideStage`: label then prefix then shift and clock,
then left tail, gap, full right axis, suffix, and *finally* bit. -/
namespace AdaptiveTape.NativeAstraChart.Layout
open OAI.Computability.IntegerMultiplication Code Bits Strip Strip.Dims Adic
open OAI.Computability.NearSquareRoot InterchangeROMBinary AdaptivePacketSlice
open NativeLabelWire NativeStrideGather NativeLabelControls NativeLiveFragment NativePaddedRead
open PackedSignedClock.Stream.Slot.Rect
noncomputable section
set_option maxHeartbeats 1600000
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter)

abbrev src := j.1.packet.1
abbrev frag := j.1.fragment
abbrev m := interchangeArity parameter (src j).n
abbrev a := j.1.reserve
abbrev slots := a j + m j + a j
abbrev f := ((src j).n - frag j) / slots j
abbrev cols := j.1.geometry.batches * j.1.geometry.labels
abbrev J := j.1.geometry.stride
abbrev pre := prefixCount (src j)
abbrev tail := tailCount (src j) (frag j)
def live := cols j * (pre j * (J j * tail j))

theorem fill_bounds : 2^(frag j) ≤ cols j * J j ∧ cols j * J j ≤ 2*2^(frag j) := by
  have hh : Geometry.Valid j.1.geometry 1 := Geometry.valid_of_live j.1.batchFits
    (Nat.mul_pos j.1.labelsPositive (Nat.mul_pos j.1.shiftsPositive j.1.clocksPositive)) (by decide)
  unfold Geometry.Valid at hh
  simp only [Nat.mul_one] at hh; exact hh.2.2

theorem pre_room : pre j = room (src j).P := space _
theorem live_bounds : (src j).rows.count ≤ live j ∧ live j ≤ 2*(src j).rows.count := by
  have hl : live j = pre j * ((cols j * J j) * tail j) := by unfold live; ac_rfl
  have hs : (src j).rows.count = pre j * (2^(frag j) * tail j) :=
    stock_count_factor _ _ j.1.fragmentFits
  rw [hl,hs]
  obtain ⟨lo,hi⟩ := fill_bounds j
  refine ⟨Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ lo),?_⟩
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hi)).trans (le_of_eq (by ac_rfl))

theorem length : (bits (strideLabels j)).length = live j * (src j).w := by
  rw [bits_strideLabels_length,strideLabels_length,labelFullControls_eq]
  simp only [tally_length]; rfl

theorem marks_counts : rowCounts (marks (strideLabels j)) =
    List.replicate (live j) (tally (src j).w) := by
  rw [rowCounts_marks]
  let ls := (strideLabels j).map Prod.snd
  have hw : ∀ z ∈ ls.flatten, z.length = (src j).w := by
    intro z hz; obtain ⟨ys,hy,hz⟩ := List.mem_flatten.mp hz
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hy
    exact strideLabels_record_length j _ hl _ hz
  have hh : ∀ z ∈ ls, z.length = pre j * (J j * tail j) := by
    intro z hz; obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hz
    have h := strideLabels_label_length j _ hl
    rw [labelFullControls_eq] at h; simpa only [tally_length] using h
  have he : ls.flatten.length = live j := by
    rw [flatten_length_const ls _ hh]
    unfold ls; rw [List.length_map,strideLabels_length,labelFullControls_eq]
    simp only [tally_length]; rfl
  exact Strip.many ls.flatten _ _ he hw

theorem m_pos : 0 < m j := by
  unfold m interchangeArity; positivity

theorem width_pos : 0 < f j :=
  Nat.div_pos j.1.slotFits (by have := m_pos j; unfold slots; omega)

theorem width_drop : f j * m j ≤ (src j).n :=
  (Nat.mul_le_mul_left _ (show m j ≤ slots j by unfold slots; omega)).trans
    ((Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _))

theorem width_lt : f j < (src j).n := by
  have h : f j ≤ (src j).n - frag j := Nat.div_le_self _ _
  have hb : 0 < frag j := j.2
  have hn : frag j ≤ (src j).n := j.1.fragmentFits
  omega

abbrev Loc := Fin (slots j)
def main (u : Fin (m j)) : Loc j := ⟨a j + u.val,by unfold slots; omega⟩
abbrev start (u : Loc j) := frag j + u.val * f j

theorem inside (u : Loc j) : start j u + f j ≤ (src j).n := by
  have h := (Nat.mul_le_mul_right (f j) u.isLt).trans (Nat.mul_div_le ((src j).n - frag j) (slots j))
  rw [Nat.succ_mul] at h
  have := show frag j ≤ (src j).n from j.1.fragmentFits
  unfold start; omega

abbrev before (u : Loc j) := (cols j * pre j * J j) * 2^(u.val * f j)

theorem before_fits (u : Loc j) : before j u ≤ 2 * room (src j).P * 2^start j u := by
  rw [start,pow_add,← pre_room]
  calc before j u = (cols j * J j) * (pre j * 2^(u.val*f j)) := by unfold before; ac_rfl
    _ ≤ 2 * 2^(frag j) * (pre j * 2^(u.val*f j)) := Nat.mul_le_mul_right _ (fill_bounds j).2
    _ = _ := by ac_rfl

theorem extent (u v : Loc j) :
    count (before j u) (2^f j)
      (room (field 2 ((src j).n - (start j u + f j)) ++ ((src j).G ++ field 2 (start j v))))
      (room (field 2 ((src j).n - (start j v + f j)) ++ (src j).B)) = live j := by
  have hl : 2^((src j).n - frag j) =
      2^(u.val*f j) * 2^f j * 2^((src j).n - (start j u + f j)) := by
    rw [← pow_add,← pow_add]
    have h := inside j u
    unfold start at h ⊢; congr 1; omega
  have hr : 2^(src j).n = 2^start j v * 2^f j * 2^((src j).n - (start j v + f j)) := by
    rw [← pow_add,← pow_add,Nat.add_sub_of_le (inside j v)]
  unfold live tail tailCount count before
  simp only [room_cat,room_field]
  rw [hl,hr]; ac_rfl

/-- Cross-band swaps, including independently addressed reserve slots. -/
def cross (u v : Loc j) : Panel where
  p := src j
  left := start j u
  right := start j v
  width := f j
  leftOK := inside j u
  rightOK := inside j v
  live := live j
  pref := before j u
  short := before_fits j u
  lo := (live_bounds j).1
  hi := (live_bounds j).2
  extent := extent j u v

/-- Query `k+1` (the constant term is **not** an argument of this function). -/
def query (k : Fin (m j)) := cross j (main j k) (main j k)

def Q (k : Fin (m j)) : Equiv.Perm (Fin (bits (strideLabels j)).length) :=
  let u := finCongr (length j)
  (u.trans (extendPerm (query j k).perm (src j).w)).trans u.symm

theorem Q_involutive (k : Fin (m j)) : Function.Involutive (Q j k) := by
  let h := finCongr (length j)
  let e : Equiv.Perm (Fin (live j * (src j).w)) := extendPerm (query j k).perm (src j).w
  have he : Function.Involutive e := by
    change Function.Involutive (extendPerm (query j k).perm (src j).w)
    intro z; obtain ⟨⟨p,b⟩,rfl⟩ := finProdFinEquiv.surjective z
    rw [extendPerm_at,extendPerm_at,(query j k).perm_involutive]
  intro z
  change h.symm (e (h (h.symm (e (h z))))) = z
  rw [Equiv.apply_symm_apply,he,Equiv.symm_apply_apply]

#print axioms marks_counts
#print axioms cross
#print axioms Q_involutive
end
end AdaptiveTape.NativeAstraChart.Layout
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartVolume

/-! Each pivot uses *one* label row, not the full batch.  Set `b₀` to
floor(log₂ (shifts * clocks)) and move `fragment - b₀` untouched bits
of the *right* field into the gap.  This consumes no permutation of the
stream and saves the full label factor on every recursive query. -/
namespace AdaptiveTape.NativeAstraChart.Slab
open OAI.Computability.IntegerMultiplication Code Bits Carry Strip Strip.Dims Adic
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice
open NativeLabelWire NativeStrideGather NativeLiveFrame NativeLiveFragment NativeDyadicPrice
open Layout InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 800000
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter)

abbrev labels := j.1.geometry.labels
abbrev small := (born (J j)).length - 1
abbrev moved := frag j - small j
abbrev cells := pre j * (J j * tail j)
abbrev slack := labels j * J j ≤ 2 ^ frag j

theorem job_slack (D : Radices cutoff parameter) (i : WidePacket cutoff) : slack (D.job i) := by
  have h : frag (D.job i) = Nat.clog 2 (labels (D.job i) * J (D.job i)) := D.layout i
  unfold slack; rw [h]; exact Nat.le_pow_clog (by decide) _

theorem lower : 2 ^ small j ≤ J j :=
  AdaptiveNativeStagePrime.pow_length_sub_one_le_born (show 0 < J j from
    Nat.mul_pos j.1.shiftsPositive j.1.clocksPositive)

theorem upper : J j ≤ 2 * 2 ^ small j := by
  have h := value_lt (born (J j)); rw [birthValue] at h
  rw [Nat.mul_comm,← pow_succ]
  exact h.le.trans (Nat.pow_le_pow_right (by decide) (by unfold small; omega))

variable {j} (h : slack j)
include h

theorem small_le : small j ≤ frag j := by
  have hu : J j ≤ 2 ^ frag j := (Nat.le_mul_of_pos_left _ j.1.labelsPositive).trans h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp ((lower j).trans hu)

theorem saved : labels j ≤ 2 ^ moved j := by
  have hs := small_le h
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by decide : (0:ℕ) < 2) (small j))
  rw [← pow_add,show moved j + small j = frag j from Nat.sub_add_cancel hs]
  exact (Nat.mul_le_mul_left _ (lower j)).trans h

theorem inside (u : Loc j) : small j + u.val * f j + f j ≤ (src j).n - moved j := by
  have hs := small_le h; have hi := Layout.inside j u
  unfold Layout.start at hi; unfold moved; omega

omit h in
def thin (j : StrideStage cutoff parameter) : Packet where
  P := (src j).P
  G := (src j).G ++ field 2 (moved j)
  B := (src j).B
  n := (src j).n - moved j
  w := (src j).w
  admissible := by
    intro d hd
    simp only [List.mem_append] at hd
    rcases hd with (hd|hd|hd)|hd
    · exact (src j).admissible d (by simp [hd])
    · exact (src j).admissible d (by simp [hd])
    · have he : ∀ k : ℕ, d ∈ field 2 k → d = 2 := by
        intro k; induction k with
        | zero => simp [field]
        | succ k ih => simp [field]; exact fun z => z.elim id ih
      rw [he _ hd]; exact ⟨le_rfl,Net.Shuttle.base_large.le⟩
    · exact (src j).admissible d (by simp [hd])
  bits := fun _ => List.replicate (src j).w false
  exactWidth := fun _ => List.length_replicate

theorem small_n : small j ≤ (thin j).n := by
  change _ ≤ (src j).n - moved j
  have hs := small_le h; have hb : frag j ≤ (src j).n := j.1.fragmentFits
  unfold moved; omega

theorem tail_same : tailCount (thin j) (small j) = tail j := by
  have hs := small_le h; have hb : frag j ≤ (src j).n := j.1.fragmentFits
  have hn : (thin j).n - small j = (src j).n - frag j := by
    change (src j).n - moved j - _ = _; unfold moved; omega
  have hw : 2^(src j).n = 2^moved j * 2^(thin j).n := by
    rw [← pow_add]; congr 1; change _ = _ + ((src j).n - moved j); unfold moved; omega
  unfold tail tailCount; rw [hn,hw]
  change _ * room ((src j).G ++ field 2 (moved j)) * _ * room (src j).B = _
  rw [room_cat,room_field]; ac_rfl

theorem count_thin : (thin j).rows.count = pre j * (2^small j * tail j) := by
  rw [stock_count_factor _ _ (small_n h),liveWidthStock,tail_same h]; rfl

theorem pay : labels j * (thin j).rows.count ≤ (src j).rows.count := by
  rw [count_thin h,stock_count_factor _ _ j.1.fragmentFits]
  have hs : labels j * 2^small j ≤ 2^frag j := (Nat.mul_le_mul_left _ (lower j)).trans h
  exact le_trans (le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left (pre j) (Nat.mul_le_mul_right (tail j) hs))

abbrev left (j : StrideStage cutoff parameter) (u : Loc j) := small j + u.val * f j
abbrev pref (j : StrideStage cutoff parameter) (u : Loc j) := (pre j * J j) * 2^(u.val * f j)

theorem extent (u v : Loc j) :
    count (pref j u) (2^f j)
      (room (field 2 ((thin j).n - (left j u + f j)) ++ ((thin j).G ++ field 2 (left j v))))
      (room (field 2 ((thin j).n - (left j v + f j)) ++ (thin j).B)) = cells j := by
  have hl : 2^((thin j).n - small j) =
      2^(u.val*f j) * 2^f j * 2^((thin j).n - (left j u + f j)) := by
    rw [← pow_add,← pow_add]
    have hh : left j u + f j ≤ (thin j).n := inside h _
    unfold left at hh ⊢; congr 1; omega
  have hr : 2^(thin j).n = 2^left j v * 2^f j * 2^((thin j).n - (left j v + f j)) := by
    rw [← pow_add,← pow_add,Nat.add_sub_of_le (show left j v + f j ≤ (thin j).n from inside h _)]
  unfold cells; rw [← tail_same h]; unfold tailCount count pref
  simp only [room_cat,room_field]; rw [hl,hr]; ac_rfl

def panel (u v : Loc j) : Panel where
  p := thin j
  left := left j u
  right := left j v
  width := f j
  leftOK := inside h u
  rightOK := inside h v
  live := cells j
  pref := pref j u
  short := by
    change pref j u ≤ 2 * room (src j).P * 2^left j u
    rw [left,pow_add,← pre_room]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (pre j) (upper j))).trans (le_of_eq (by ac_rfl))
  lo := by rw [count_thin h]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (lower j))
  hi := by
    rw [count_thin h]; unfold cells
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (upper j))).trans (le_of_eq (by ac_rfl))
  extent := extent h u v

#print axioms job_slack
#print axioms pay
#print axioms panel
end
end AdaptiveTape.NativeAstraChart.Slab
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

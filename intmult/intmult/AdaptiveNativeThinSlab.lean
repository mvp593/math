/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI

/-! Generalised thin slab: arbitrary depth `D>0` and arbitrary label
count `L>0` with `L * D ≤ 2 ^ frag j`, in place of the concrete
`J j = shifts * clocks` and `labels j` of `AdaptiveNativeAstraChartSlab`.
The packet thins by `moved = frag - small`, where `small` is defined
from `D` (via `born D`); the panel is the same exchange panel with
`live = pre * (D * tail)`.  Pay: `L * (thin j D).rows.count ≤ (src j).rows.count`.

The `B / g / hp` variables of the slim ABI are included for interface
compatibility; the slab statement itself is about packets. -/
namespace AdaptiveTape.NativeFourier.Batch
open OAI.Computability.IntegerMultiplication Code Bits Carry Strip Strip.Dims Adic
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice
open AdaptiveTape.NativeLiveFragment AdaptiveTape.NativeStrideGather
open AdaptiveTape
noncomputable section
set_option maxHeartbeats 800000

variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n) (g : Generated p B.m)
variable (hp : 2 < p)

namespace ThinSlabGen
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter) (D L : ℕ)

abbrev src := j.1.packet.1
abbrev frag := j.1.fragment
abbrev m := interchangeArity parameter (src j).n
abbrev a := j.1.reserve
abbrev slots := a j + m j + a j
abbrev f := ((src j).n - frag j) / slots j
abbrev pre := prefixCount (src j)
abbrev tail := tailCount (src j) (frag j)
abbrev Loc := Fin (slots j)

/-- `small D := (born D).length - 1`; then `2^small ≤ D ≤ 2·2^small` for `D>0`. -/
abbrev small (D : ℕ) := (born D).length - 1
abbrev moved (D : ℕ) := frag j - small D
abbrev cells (D : ℕ) := pre j * (D * tail j)
abbrev slack (D L : ℕ) := L * D ≤ 2 ^ frag j

theorem lower (hD : 0 < D) : 2 ^ small D ≤ D :=
  AdaptiveNativeStagePrime.pow_length_sub_one_le_born hD

theorem upper (hD : 0 < D) : D ≤ 2 * 2 ^ small D := by
  have h := Bits.value_lt (born D)
  rw [Carry.birthValue] at h
  rw [Nat.mul_comm, ← pow_succ]
  exact h.le.trans (Nat.pow_le_pow_right (by decide) (by unfold small; omega))

theorem small_le (hD : 0 < D) (hL : 0 < L) (h : slack j D L) : small D ≤ frag j := by
  have hu : D ≤ 2 ^ frag j := (Nat.le_mul_of_pos_left _ hL).trans h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp ((lower D hD).trans hu)

theorem saved (hD : 0 < D) (hL : 0 < L) (h : slack j D L) : L ≤ 2 ^ moved j D := by
  have hs := small_le j D L hD hL h
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by decide : (0:ℕ) < 2) (small D))
  rw [← pow_add, show moved j D + small D = frag j from Nat.sub_add_cancel hs]
  exact (Nat.mul_le_mul_left _ (lower D hD)).trans h

theorem inside (hD : 0 < D) (hL : 0 < L) (h : slack j D L) (u : Loc j) :
    small D + u.val * f j + f j ≤ (src j).n - moved j D := by
  have hs := small_le j D L hD hL h
  have hi : frag j + u.val * f j + f j ≤ (src j).n := by
    have hh := (Nat.mul_le_mul_right (f j) u.isLt).trans
      (Nat.mul_div_le ((src j).n - frag j) (slots j))
    rw [Nat.succ_mul] at hh
    have hf : frag j ≤ (src j).n := j.1.fragmentFits
    omega
  unfold moved
  omega

/-- The thinned packet: append `moved` binary dimensions to `G`, shrink `n`. -/
def thin (D : ℕ) : Packet where
  P := (src j).P
  G := (src j).G ++ field 2 (moved j D)
  B := (src j).B
  n := (src j).n - moved j D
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
      rw [he _ hd]; exact ⟨le_rfl, Net.Shuttle.base_large.le⟩
    · exact (src j).admissible d (by simp [hd])
  bits := fun _ => List.replicate (src j).w false
  exactWidth := fun _ => List.length_replicate

theorem small_n (hD : 0 < D) (hL : 0 < L) (h : slack j D L) : small D ≤ (thin j D).n := by
  change _ ≤ (src j).n - moved j D
  have hs := small_le j D L hD hL h
  have hb : frag j ≤ (src j).n := j.1.fragmentFits
  unfold moved; omega

theorem room_field' (p k : ℕ) : room (field p k) = p ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show field p (k + 1) = p :: field p k from rfl, room_cons, ih, pow_succ, Nat.mul_comm]

theorem tail_same (hD : 0 < D) (hL : 0 < L) (h : slack j D L) : tailCount (thin j D) (small D) = tail j := by
  have hs := small_le j D L hD hL h
  have hb : frag j ≤ (src j).n := j.1.fragmentFits
  have hn : (thin j D).n - small D = (src j).n - frag j := by
    change (src j).n - moved j D - _ = _; unfold moved; omega
  have hw : 2 ^ (src j).n = 2 ^ moved j D * 2 ^ (thin j D).n := by
    rw [← pow_add]; congr 1; change _ = _ + ((src j).n - moved j D); unfold moved; omega
  unfold tail tailCount
  rw [hn, hw]
  change _ * room ((src j).G ++ field 2 (moved j D)) * _ * room (src j).B = _
  rw [room_cat, room_field']; ac_rfl

theorem count_thin (hD : 0 < D) (hL : 0 < L) (h : slack j D L) :
    (thin j D).rows.count = pre j * (2 ^ small D * tail j) := by
  rw [stock_count_factor _ _ (small_n j D L hD hL h), liveWidthStock, tail_same j D L hD hL h]; rfl

/-- Pay: `L` copies of the thinned bank fit in the source bank. -/
theorem pay (hD : 0 < D) (hL : 0 < L) (h : slack j D L) :
    L * (thin j D).rows.count ≤ (src j).rows.count := by
  have hs : L * 2 ^ small D ≤ 2 ^ frag j := (Nat.mul_le_mul_left _ (lower D hD)).trans h
  have hsrc : (src j).rows.count = pre j * (2 ^ frag j * tail j) := by
    rw [stock_count_factor _ _ j.1.fragmentFits]; rfl
  rw [count_thin j D L hD hL h, hsrc]
  exact le_trans (le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left (pre j) (Nat.mul_le_mul_right (tail j) hs))

abbrev left (D : ℕ) (u : Loc j) := small D + u.val * f j
abbrev pref (u : Loc j) := (pre j * D) * 2 ^ (u.val * f j)

/-- The panel extent: count of the thinned box equals `cells`. -/
theorem extent (hD : 0 < D) (hL : 0 < L) (h : slack j D L) (u v : Loc j) :
    (pref j D u) * (2 ^ f j * (room (field 2 ((thin j D).n - (left j D u + f j)) ++ ((thin j D).G ++ field 2 (left j D v))) *
      (2 ^ f j * room (field 2 ((thin j D).n - (left j D v + f j)) ++ (thin j D).B)))) = cells j D := by
  have hl : 2 ^ ((thin j D).n - small D) =
      2 ^ (u.val * f j) * 2 ^ f j * 2 ^ ((thin j D).n - (left j D u + f j)) := by
    rw [← pow_add, ← pow_add]
    have hh : left j D u + f j ≤ (thin j D).n := inside j D L hD hL h u
    unfold left at hh ⊢; congr 1; omega
  have hr : 2 ^ (thin j D).n = 2 ^ left j D v * 2 ^ f j * 2 ^ ((thin j D).n - (left j D v + f j)) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le (show left j D v + f j ≤ (thin j D).n from inside j D L hD hL h v)]
  unfold cells
  rw [← tail_same j D L hD hL h]
  unfold tailCount pref
  simp only [room_cat, room_field']
  rw [hl, hr]; ac_rfl


theorem panel_lo (hD : 0 < D) (hL : 0 < L) (h : slack j D L) :
    (thin j D).rows.count ≤ cells j D := by
  rw [count_thin j D L hD hL h]; unfold cells
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (lower D hD))

theorem panel_hi (hD : 0 < D) (hL : 0 < L) (h : slack j D L) :
    cells j D ≤ 2 * (thin j D).rows.count := by
  rw [count_thin j D L hD hL h]; unfold cells
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (upper D hD))).trans (le_of_eq (by ac_rfl))

theorem panel_short (hD : 0 < D) (hL : 0 < L) (h : slack j D L) (u : Loc j) :
    pref j D u ≤ 2 * room (src j).P * 2 ^ left j D u := by
  rw [show left j D u = small D + u.val * f j from rfl, pow_add, ← show pre j = room (src j).P from space _]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (pre j) (upper D hD))).trans (le_of_eq (by ac_rfl))

/-- Real skinny panel for arbitrary `D,L`: thinned packet, offsets,
width, live count, prefix, and the five proved field conditions. -/
structure SkinnyPanel (hD : 0 < D) (hL : 0 < L) (h : slack j D L) (u v : Loc j) where
  p : Packet
  p_eq : p = thin j D
  lft : ℕ
  lft_eq : lft = left j D u
  rgt : ℕ
  rgt_eq : rgt = left j D v
  wid : ℕ
  wid_eq : wid = f j
  leftOK : lft + wid ≤ p.n
  rightOK : rgt + wid ≤ p.n
  live : ℕ
  live_eq : live = cells j D
  prf : ℕ
  prf_eq : prf = pref j D u
  short : prf ≤ 2 * room (src j).P * 2 ^ lft
  lo : p.rows.count ≤ live
  hi : live ≤ 2 * p.rows.count
  extent : prf * (2 ^ wid * (room (field 2 (p.n - (lft + wid)) ++ (p.G ++ field 2 rgt)) *
    (2 ^ wid * room (field 2 (p.n - (rgt + wid)) ++ p.B)))) = live

def skinnyPanel (hD : 0 < D) (hL : 0 < L) (h : slack j D L) (u v : Loc j) :
    SkinnyPanel j D L hD hL h u v where
  p := thin j D
  p_eq := rfl
  lft := left j D u
  lft_eq := rfl
  rgt := left j D v
  rgt_eq := rfl
  wid := f j
  wid_eq := rfl
  leftOK := inside j D L hD hL h u
  rightOK := inside j D L hD hL h v
  live := cells j D
  live_eq := rfl
  prf := pref j D u
  prf_eq := rfl
  short := panel_short j D L hD hL h u
  lo := panel_lo j D L hD hL h
  hi := panel_hi j D L hD hL h
  extent := extent j D L hD hL h u v

end ThinSlabGen

#print axioms ThinSlabGen.pay
#print axioms ThinSlabGen.skinnyPanel
#print axioms ThinSlabGen.extent
end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

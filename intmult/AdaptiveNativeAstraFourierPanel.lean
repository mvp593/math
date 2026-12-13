/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierOrder
import AdaptiveNativeThinSlab
import AdaptiveNativeThinSlack

/-! Actual skinny `NativeAstraChart.Panel` at D = cols*(thin*C).
Moving bits from the right fragment into the gap changes neither the
right endpoint nor the mixed-radix exchange on the live tail. -/
namespace AdaptiveTape.NativeFourier.Wire.Skinny
open NativeAstraChart NativeAstraChart.Layout NativeStrideGather NativeGood NativeLarge
open OAI.Computability.IntegerMultiplication Strip Strip.Dims Adic
open Batch.ThinSlabGen (small moved left pref thin)
noncomputable section
set_option maxHeartbeats 1200000
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter) (hm : 2 ≤ m j)
    (hJ : J j = rows (m j) * capacity (m j))

abbrev L := (batch j hm).m ^ 3 / 2

theorem depth_pos : 0 < D j hm :=
  Nat.mul_pos (Nat.pos_of_mul_pos_right ((Nat.two_pow_pos _).trans_le (fill_bounds j).1))
    (Nat.mul_pos (Batch.physical_thin_pos j hm) (capacity_pos _))

theorem saved_pos : 0 < L j hm := by
  have h := Nat.pow_le_pow_left hm 3
  change 0 < m j ^ 3 / 2
  omega

include hJ in
theorem fits : Batch.ThinSlabGen.slack j (D j hm) (L j hm) := by
  change L j hm * D j hm ≤ 2 ^ frag j
  rw [Nat.mul_comm]; exact Batch.physical_thin_slack j hm hJ

variable (k : Fin (m j))

/-- The packet accessible to `Panel.Payload`, not a surrogate permutation.
The grade of the physical exchange is exactly `f j`. -/
def panel : Panel where
  p := thin j (D j hm)
  left := left j (D j hm) (main j k)
  right := left j (D j hm) (main j k)
  width := f j
  leftOK := Batch.ThinSlabGen.inside j _ _ (depth_pos j hm) (saved_pos j hm) (fits j hm hJ) _
  rightOK := Batch.ThinSlabGen.inside j _ _ (depth_pos j hm) (saved_pos j hm) (fits j hm hJ) _
  live := cells j hm
  pref := pref j (D j hm) (main j k)
  short := Batch.ThinSlabGen.panel_short j _ _ (depth_pos j hm) (saved_pos j hm) (fits j hm hJ) _
  lo := Batch.ThinSlabGen.panel_lo j _ _ (depth_pos j hm) (saved_pos j hm) (fits j hm hJ)
  hi := Batch.ThinSlabGen.panel_hi j _ _ (depth_pos j hm) (saved_pos j hm) (fits j hm hJ)
  extent := Batch.ThinSlabGen.extent j _ _ (depth_pos j hm) (saved_pos j hm) (fits j hm hJ) _ _

theorem extent : count (pre j * D j hm * slotPre j k) (2^f j) (slotGap j k) (slotTail j k) =
    cells j hm := by
  unfold cells
  rw [← slotCount j k]
  unfold NativeAstraChart.count; ac_rfl

private theorem gap (k : Fin (m j)) :
    let a := panel j hm hJ k
    let u := Layout.start j (main j k)
    room (field 2 (a.p.n - (a.left + a.width)) ++ (a.p.G ++ field 2 a.right)) =
      room (field 2 ((src j).n - (u + f j)) ++ ((src j).G ++ field 2 u)) ∧
    room (field 2 (a.p.n - (a.right + a.width)) ++ a.p.B) =
      room (field 2 ((src j).n - (u + f j)) ++ (src j).B) := by
  let z := D j hm
  let s := left j z (main j k)
  let u := Layout.start j (main j k)
  have hz : small z ≤ frag j :=
    Batch.ThinSlabGen.small_le j _ _ (depth_pos j hm) (saved_pos j hm) (fits j hm hJ)
  have he : moved j z + s = u := by
    change frag j - small z + (small z + (main j k).val * f j) = frag j + (main j k).val * f j
    omega
  have hn : (src j).n - moved j z - (s + f j) = (src j).n - (u + f j) := by omega
  change room (field 2 ((src j).n - moved j z - (s + f j)) ++
      (((src j).G ++ field 2 (moved j z)) ++ field 2 s)) = _ ∧
    room (field 2 ((src j).n - moved j z - (s + f j)) ++ (src j).B) = _
  rw [hn]
  refine ⟨?_,rfl⟩
  simp only [room_cat,room_field,Nat.mul_assoc,← pow_add,he]
  rfl

/-- The new packet has the identical normalized exchange as the old
packet on the suffix and one prefix of size pre*D. -/
theorem perm : (panel j hm hJ k).perm = exchange (extent j hm k) := by
  let q := frag j + a j * f j
  let e := (src j).n - (q + m j * f j)
  let u := Layout.start j (main j k)
  have hq : q + m j * f j ≤ (src j).n :=
    Packet.fits parameter (src j) (frag j) (a j) j.1.fragmentFits
  have hu : u = q + k.val * f j := by
    change frag j + (a j + k.val) * f j = _; unfold q; ring
  have ht : (src j).n - (u + f j) = (m j-k.val-1)*f j + e := by
    have hr : m j * f j = k.val * f j + f j + (m j-k.val-1)*f j := by
      rw [← Nat.succ_mul,← Nat.add_mul]; congr 1; omega
    unfold e; omega
  have hp : 2^((src j).n-(u+f j)) = slotPost j k * 2^e := by
    rw [ht,pow_add,slotPost,Nat.mul_comm (m j-k.val-1),pow_mul]
  have hv : 2^u = 2^q * (2^f j)^k.val := by rw [hu,pow_add,Nat.mul_comm k.val,pow_mul 2 (f j) k.val]
  apply Axis.congr (panel j hm hJ k).extent (extent j hm k)
  · change pre j * D j hm * 2^((a j + k.val) * f j) =
      pre j * D j hm * (2^(a j * f j) * (2^f j)^k.val)
    rw [Nat.add_mul,pow_add,Nat.mul_comm k.val,pow_mul 2 (f j) k.val]
  · rfl
  · apply Eq.trans (gap j hm hJ k).1
    change room (field 2 ((src j).n-(u+f j)) ++ ((src j).G ++ field 2 u)) =
      slotPost j k * room (field 2 e ++ ((src j).G ++ field 2 q)) * (2^f j)^k.val
    simp only [room_cat,NativeAstraChart.room_field,hp,hv]; ac_rfl
  · apply Eq.trans (gap j hm hJ k).2
    change room (field 2 ((src j).n-(u+f j)) ++ (src j).B) =
      slotPost j k * room (field 2 e ++ (src j).B)
    simp only [room_cat,NativeAstraChart.room_field,hp]; ac_rfl

#print axioms panel
#print axioms perm
end
end AdaptiveTape.NativeFourier.Wire.Skinny
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

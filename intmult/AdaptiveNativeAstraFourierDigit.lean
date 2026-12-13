/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierBoard
import AdaptiveNativeAstraFourierChart

namespace AdaptiveTape.NativeFourier.Triangle
open NativeAstraChart NativeAstraChart.Layout NativeStrideGather NativeLabelWire NativeLiveFragment
open NativeGood NativeLarge Wire
open OAI.Computability.IntegerMultiplication Strip Strip.Dims
noncomputable section
set_option maxHeartbeats 900000
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter) (hm : 2 ≤ m j) (k : Fin (m j))

abbrev digit := 2 ^ f j
abbrev gap := 2 ^ ((src j).n - f j) * room (src j).G
abbrev back := room (src j).B * (src j).w
abbrev rest := (src j).n - (Layout.start j (main j k) + f j)
abbrev tick := 2 ^ rest j k * back j
abbrev lead := (batch j hm).span * slotPre j k

theorem gap_tick : slotGap j k = gap j ∧ slotTail j k * (src j).w = tick j k := by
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
  constructor
  · change slotPost j k * room (Adic.field 2 e ++ ((src j).G ++ Adic.field 2 q)) * (2^f j)^k.val = _
    have h : u+f j ≤ (src j).n := inside j _
    have he : (src j).n - f j = (src j).n-(u+f j) + u := by omega
    rw [gap,he,pow_add,hp,hv]
    simp only [room_cat,NativeAstraChart.room_field]; ac_rfl
  · change slotPost j k * room (Adic.field 2 e ++ (src j).B) * (src j).w = 2^((src j).n-(u+f j)) * back j
    simp only [room_cat,NativeAstraChart.room_field,hp,back]; ac_rfl

theorem count_suffix : count (slotPre j k) (digit j) (gap j) (tick j k) = (batch j hm).S := by
  change _ = tail j * (src j).w
  rw [← (gap_tick j k).1,← (gap_tick j k).2,← slotCount j k]
  unfold digit count; ac_rfl

theorem count_all : count (lead j hm k) (digit j) (gap j) (tick j k) =
    (batch j hm).span * (batch j hm).S := by
  rw [← count_suffix j hm k]; unfold lead count; ac_rfl

def bank (B : Batch) (k : Fin B.m) := List.ofFn fun u : Fin (B.span * B.S) =>
  flags (B.swaps.Q k) (finProdFinEquiv.symm u).2

theorem read : board (lead j hm k) (digit j) (gap j) (tick j k) = bank (batch j hm) k := by
  have h := Axis.atSlot (Packet.bitCount parameter (src j) (frag j) (a j) j.1.fragmentFits) k
  have e : (batch j hm).swaps.Q k = exchange (count_suffix j hm k) :=
    congrArg (fun p : Equiv.Perm _ => p.toFun) (Axis.congr h (count_suffix j hm k) rfl rfl (gap_tick j k).1
      ((Nat.mul_assoc _ _ _).symm.trans (gap_tick j k).2))
  unfold Triangle.bank; rw [e]; exact board_copies (count_suffix j hm k)

#print axioms read
#print axioms count_all
end
end AdaptiveTape.NativeFourier.Triangle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

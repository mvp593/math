/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierPhysical

/-! Align the full chart permutation of packed bit words with each
positive query used in the physical prediction theorem. -/
namespace AdaptiveTape.NativeFourier.Wire
open NativeAstraChart NativeAstraChart.Layout NativeStrideGather NativeLabelWire NativeLiveFragment
open NativeGood NativeLarge
open OAI.Computability.IntegerMultiplication Strip Strip.Dims
noncomputable section
set_option maxHeartbeats 1200000
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter) (k : Fin (m j))

abbrev Jpre := cols j * pre j * J j
abbrev slotPre := Packet.span parameter (src j) (frag j) (a j) * (2^f j)^k.val
abbrev slotPost := (2^f j)^(m j-k.val-1)
abbrev slotGap := slotPost j k * Packet.middle parameter (src j) (frag j) (a j) j.1.fragmentFits * (2^f j)^k.val
abbrev slotTail := slotPost j k * Packet.back parameter (src j) (frag j) (a j) j.1.fragmentFits

theorem slotCount : count (slotPre j k) (2^f j) (slotGap j k) (slotTail j k) = tail j :=
  Axis.atSlot (Packet.rowCount parameter (src j) (frag j) (a j) j.1.fragmentFits) k

theorem slotFull : count (Jpre j * slotPre j k) (2^f j) (slotGap j k) (slotTail j k) = live j := by
  have he : live j = Jpre j * tail j := by unfold live Jpre; ac_rfl
  rw [he,← slotCount j k]; unfold count; ac_rfl

theorem perm_eq : (query j k).perm = exchange (slotFull j k) := by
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
  apply Axis.congr (extent j (main j k) (main j k)) (slotFull j k)
  · change Jpre j * 2^((a j + k.val) * f j) = Jpre j * (2^(a j * f j) * (2^f j)^k.val)
    rw [Nat.add_mul,pow_add,Nat.mul_comm k.val,pow_mul 2 (f j) k.val]
  · rfl
  · change room (Adic.field 2 ((src j).n-(u+f j)) ++ ((src j).G ++ Adic.field 2 u)) =
      slotPost j k * room (Adic.field 2 e ++ ((src j).G ++ Adic.field 2 q)) * (2^f j)^k.val
    simp only [room_cat,NativeAstraChart.room_field,hp,hv]; ac_rfl
  · change room (Adic.field 2 ((src j).n-(u+f j)) ++ (src j).B) =
      slotPost j k * room (Adic.field 2 e ++ (src j).B)
    simp only [room_cat,NativeAstraChart.room_field,hp]; ac_rfl

abbrev step := exchange (slotCount j k)

/-- Physical chart query on a packed bit position. -/
theorem chart_at (l : Fin (cols j)) (u : Fin (pre j)) (v : Fin (J j))
    (t : Fin (tail j)) (d : Fin (src j).w) (z : Fin (initial j).length)
    (hz : z.val = pos j l u v t d) : (Q j k z).val = pos j l u v (step j k t) d := by
  let b := Axis.cat (Axis.cat l u) v
  have h : Jpre j * tail j = live j := by unfold live Jpre; ac_rfl
  let r := Fin.cast h (Axis.cat b t)
  have hr : r.val = b.val*tail j + t.val := Axis.cat_val _ _
  have he : Fin.cast (Layout.length j) z = finProdFinEquiv (r,d) := by
    apply Fin.ext
    change z.val = (Axis.cat r d).val
    rw [hz,Axis.cat_val,hr]
    simp only [pos,b,Axis.cat_val]
  change (extendPerm (query j k).perm (src j).w (Fin.cast (Layout.length j) z)).val = _
  erw [he,extendPerm_at,perm_eq]
  change (Axis.cat (exchange (slotFull j k) r) d).val = _
  rw [Axis.cat_val,Axis.outer (slotCount j k) (slotFull j k) b t r hr]
  simp only [pos,b,Axis.cat_val,step]

/-- Exchange extends over the bit index as a true spectator. -/
theorem batch_step (hm : 2 ≤ m j) (t : Fin (tail j)) (d : Fin (src j).w) :
    (batch j hm).swaps.Q k (Axis.cat t d) = Axis.cat (step j k t) d := by
  have h : count (slotPre j k) (2^f j) (slotGap j k) (slotTail j k * (src j).w) =
      tail j * (src j).w := by rw [← slotCount j k]; unfold count; ac_rfl
  have e := Axis.congr (Axis.atSlot (Packet.bitCount parameter (src j) (frag j) (a j) j.1.fragmentFits) k)
    h rfl rfl rfl (Nat.mul_assoc _ _ _).symm
  exact (congrArg (fun g : Equiv.Perm _ => g (Axis.cat t d)) e).trans
    (Axis.inner (slotCount j k) h t d)

#print axioms chart_at
#print axioms batch_step
end
end AdaptiveTape.NativeFourier.Wire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

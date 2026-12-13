/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierWire
import AdaptiveNativeAstraFourierModel

/-! The physical `Batch` on a stride-stage wire. -/
namespace AdaptiveTape.NativeFourier.Wire
open NativeAstraChart.Layout NativeStrideGather NativeLabelWire NativeLiveFragment
open NativeLabelControls NativeRetarget NativeGood NativeLarge
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.IntegerMultiplication.Strip.Dims
noncomputable section
set_option maxHeartbeats 1000000
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter)

abbrev initial := bits (strideLabels j)
abbrev finalBits := bits (strideLabels (retarget j))

theorem preserved : (initial j).length = (finalBits j).length := (bits_retarget_length j).symm

def input (p : ℕ) : Fin (finalBits j).length → ZMod p :=
  Batch.digits p (initial j) ∘ finCongr (preserved j).symm

def batch (hm : 2 ≤ m j) : Batch where
  m := m j
  arity := hm
  P := cols j * pre j
  S := tail j * (src j).w
  pre := by
    have hcols := Nat.pos_of_mul_pos_right ((Nat.two_pow_pos _).trans_le (fill_bounds j).1)
    refine Nat.mul_pos hcols ?_
    rw [pre_room]
    exact room_pos_of_admissible (src j) _ (fun d hd => ((src j).admissible d (by simp [hd])).1)
  post := Nat.mul_pos (tailCount_pos _ _) j.1.wordPositive
  swaps := Packet.swaps parameter (src j) (frag j) (a j) j.1.fragmentFits

variable (hm : 2 ≤ m j) (hJ : J j = rows (m j) * capacity (m j))

include hJ in
theorem size : (batch j hm).N = (finalBits j).length := by
  rw [← preserved,initial,NativeAstraChart.Layout.length]
  change cols j * pre j * rows (m j) * capacity (m j) * (tail j * (src j).w) = _
  unfold live
  rw [hJ]; ac_rfl

/-- Joint shift/clock digit in the exact label order. -/
def joint (hJ : J j = rows (m j) * capacity (m j))
    (i : Fin (rows (m j))) (c : Fin (capacity (m j))) : Fin (J j) :=
  Fin.cast hJ.symm (Axis.cat i c)

def pos (k : Fin (cols j)) (u : Fin (pre j)) (v : Fin (J j)) (t : Fin (tail j)) (d : Fin (src j).w) :=
  (((k.val * pre j + u.val) * J j + v.val) * tail j + t.val) * (src j).w + d.val

theorem flat (hn : (batch j hm).N = (finalBits j).length)
    (k : Fin (cols j)) (u : Fin (pre j)) (i : Fin (rows (m j)))
    (c : Fin (capacity (m j))) (t : Fin (tail j)) (d : Fin (src j).w) :
    ((batch j hm).addr hn (i,Axis.cat (Axis.cat (Axis.cat k u) c) (Axis.cat t d))).val =
      pos j k u (joint j hJ i c) t d := by
  have e := (batch j hm).addr_val hn (Axis.cat k u) i c (Axis.cat t d)
  refine e.trans ?_
  change ((((Axis.cat k u).val * rows (m j) + i.val) * capacity (m j) + c.val) *
    (tail j * (src j).w) + (Axis.cat t d).val) = _
  simp only [pos,joint,Fin.val_cast,Axis.cat_val]
  rw [hJ]; ring

private theorem digit_eq (p : ℕ) (x y : List Bool) (r : Fin x.length) (s : Fin y.length)
    (e : x[r.val]? = y[s.val]?) : Batch.digits p x r = Batch.digits p y s := by
  rw [List.getElem?_eq_getElem r.isLt,List.getElem?_eq_getElem s.isLt] at e
  unfold Batch.digits; rw [Option.some.inj e]

include hJ in
/-- The actual permutation target on the entire labelled bank, including
pre-existing padding, leading fragment and bit number spectators. -/
theorem dest (p : ℕ) [Fact p.Prime] (hn : (batch j hm).N = (finalBits j).length) :
    Batch.digits p (finalBits j) = (batch j hm).target hn (input j p) := by
  apply (batch j hm).ext_block hn
  intro i r
  rw [Batch.target,Batch.block_join]
  change Fin (cols j * pre j * capacity (m j)) at r
  obtain ⟨r,c,rfl⟩ := Axis.cat_surj r
  obtain ⟨k,u,rfl⟩ := Axis.cat_surj r
  funext z
  change Fin (tail j * (src j).w) at z
  obtain ⟨t,d,rfl⟩ := Axis.cat_surj z
  let r := Axis.cat (Axis.cat k u) c
  have ht := Packet.target parameter (src j) (frag j) (a j) j.1.fragmentFits
    ((batch j hm).block hn (input j p) i r) t d
  refine Eq.trans ?_ ht.symm
  let addr (t : Fin (tail j)) := (batch j hm).addr hn (i,Axis.cat r (Axis.cat t d))
  apply digit_eq p (finalBits j) (initial j) (addr t) (Fin.cast (preserved j).symm (addr (move j t)))
  have he (v : Fin (tail j)) : (addr v).val = pos j k u (joint j hJ i c) v d :=
    flat j hm hJ hn k u i c v d
  rw [Fin.val_cast,he,he]
  exact bits_retarget j k u (joint j hJ i c) t d

#print axioms batch
#print axioms flat
#print axioms dest
end
end AdaptiveTape.NativeFourier.Wire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

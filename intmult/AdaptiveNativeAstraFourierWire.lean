/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartLayout
import AdaptiveNativeAstraFourierSuffix

/-! Exact readback on the label wire, for any packet, including a label
which starts past the end of the live interval. -/
namespace AdaptiveTape.NativeFourier.Wire
open OAI.Computability.IntegerMultiplication.Code
open NativeLabelWire NativeStrideGather NativeLabelControls NativeLiveFragment NativePaddedRead
open NativeAstraChart.Layout
noncomputable section
set_option maxHeartbeats 1000000

private theorem interval_pad (u : ℕ) (zero : Record) (j i : ℕ) (row : List Record)
    (hi : i < u) (hout : row.length ≤ j*u+i) : (recordInterval u zero j row)[i]? = some zero := by
  let q := j + 1 + row.length
  have hq : j < q := by unfold q; omega
  have hlen : row.length ≤ q*u := by
    exact Nat.le_trans (by unfold q; omega : row.length ≤ q) (Nat.le_mul_of_pos_right _ (by omega))
  have hit : j*u+i < q*u := by
    have := Nat.mul_le_mul_right u hq
    rw [Nat.succ_mul] at this; omega
  rw [recordInterval_eq_slice u zero j row q hq hlen,List.getElem?_take_of_lt hi,
    List.getElem?_drop,List.getElem?_append_right hout,List.getElem?_replicate,ite_eq_left (by omega)]

private theorem pair_lt {i j m n : ℕ} (hi : i < m) (hj : j < n) : i*n+j < m*n := by
  have := Nat.mul_le_mul_right n hi
  rw [Nat.succ_mul] at this
  omega

variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter)

abbrev U := J j * tail j
abbrev records := ((strideLabels j).map Prod.snd).flatten
abbrev zero := List.replicate (src j).w false

theorem interval (k : Fin (cols j)) (u : Fin (pre j)) (t : Fin (U j)) :
    (records j)[k.val*(pre j*U j)+(u.val*U j+t.val)]? =
    (recordInterval (U j) (zero j) k.val (stockChunk (src j) (frag j) u.val))[t.val]? := by
  have hcols : (labelFullControls j.1).1.length = cols j := by
    rw [labelFullControls_eq]; simp only [tally_length]
  have hU : (labelFullControls j.1).2.1.length = U j := by
    rw [labelFullControls_eq]; simp only [tally_length]
  have hL : k.val < (strideLabels j).length := by rw [strideLabels_length,hcols]; exact k.isLt
  have hu : u.val * U j + t.val < pre j * U j := pair_lt u.isLt t.isLt
  have hw : ∀ l ∈ (strideLabels j).map Prod.snd, l.length = pre j * U j := by
    intro l hl
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hl
    rw [strideLabels_label_length _ _ hy,hU]
  rw [records,getElem?_flatten_uniform hw (by rw [List.length_map]; exact hL) hu,List.getElem_map]
  have he := strideLabel_cell j k.val u.val t.val (k.isLt.trans_eq hcols.symm) u.isLt (t.isLt.trans_eq hU.symm)
  have get := congrArg some he
  rw [← List.getElem?_eq_getElem,← List.getElem?_eq_getElem,zeroOfControls_labelFullControls,hU] at get
  exact get

/-- Every suffix of a fragment has *one* common live predicate. -/
theorem record (k : Fin (cols j)) (u : Fin (pre j)) (v : Fin (J j)) (t : Fin (tail j)) :
    (records j)[((k.val*pre j+u.val)*J j+v.val)*tail j+t.val]? =
    if k.val*J j+v.val < 2^frag j then
      (parentBank (src j))[(u.val*2^frag j+(k.val*J j+v.val))*tail j+t.val]?
    else some (zero j) := by
  let i : Fin (U j) := ⟨v.val*tail j+t.val,pair_lt v.isLt t.isLt⟩
  have he : ((k.val*pre j+u.val)*J j+v.val)*tail j+t.val =
      k.val*(pre j*U j)+(u.val*U j+i.val) := by unfold i U; simp only; ring
  rw [he,interval]
  have hk : k.val*U j + i.val = (k.val*J j+v.val)*tail j + t.val := by unfold i U; simp only; ring
  have hw : liveWidthStock (src j) (frag j) = 2^frag j * tail j := rfl
  split
  · rename_i h
    have hin : k.val*U j + i.val < liveWidthStock (src j) (frag j) := by
      rw [hk,hw]; exact pair_lt h t.isLt
    have g := congrArg some (forward_label_readback_in (src j) (frag j) (U j) (zero j) u.val k.val i.val
      j.1.fragmentFits u.isLt i.isLt hin)
    rw [← List.getElem?_eq_getElem,← List.getElem?_eq_getElem,hk,hw] at g
    rw [g]; congr 1; ring
  · rename_i h
    apply interval_pad _ _ _ _ _ i.isLt
    rw [stockChunk_length _ _ j.1.fragmentFits _ u.isLt,hk,hw]
    exact (Nat.mul_le_mul_right _ (Nat.le_of_not_gt h)).trans (Nat.le_add_right _ _)

/-- Unflatten a bit without changing the row key. -/
theorem bit (k : ℕ) (d : Fin (src j).w) :
    (bits (strideLabels j))[k*(src j).w+d.val]? = (records j)[k]?.bind (fun r => r[d.val]?) := by
  have hw : ∀ r ∈ records j, r.length = (src j).w := by
    intro r hr
    obtain ⟨ys,hy,hr⟩ := List.mem_flatten.mp hr
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hy
    exact strideLabels_record_length j _ hl _ hr
  change (records j).flatten[_]? = _
  by_cases hk : k < (records j).length
  · rw [getElem?_flatten_uniform hw hk d.isLt,List.getElem?_eq_getElem hk]; rfl
  · have h : (records j).flatten.length ≤ k * (src j).w + d.val := by
      rw [flatten_length_const _ _ hw]
      exact (Nat.mul_le_mul_right _ (Nat.le_of_not_gt hk)).trans (Nat.le_add_right _ _)
    rw [List.getElem?_eq_none h,List.getElem?_eq_none (Nat.le_of_not_gt hk)]; rfl

open NativeRetarget

abbrev move := Packet.row parameter (src j) (frag j) (a j) j.1.fragmentFits

theorem records_retarget (k : Fin (cols j)) (u : Fin (pre j)) (v : Fin (J j)) (t : Fin (tail j)) :
    (records (retarget j))[((k.val*pre j+u.val)*J j+v.val)*tail j+t.val]? =
    (records j)[((k.val*pre j+u.val)*J j+v.val)*tail j+(move j t).val]? := by
  rw [record j k u v (move j t)]
  have h := record (retarget j) k u v t
  change (records (retarget j))[((k.val*pre j+u.val)*J j+v.val)*tail j+t.val]? =
    if k.val*J j+v.val < 2^frag j then
      (parentBank (InterchangeFrameExec.mainRestored parameter (src j) (frag j) (a j) j.1.fragmentFits))[
        (u.val*2^frag j+(k.val*J j+v.val))*tail j+t.val]?
    else some (zero j) at h
  rw [h]
  split
  · rename_i hl
    exact Packet.row_read parameter (src j) (frag j) (a j) j.1.fragmentFits u ⟨_,hl⟩ t
  · rfl

theorem bits_retarget (k : Fin (cols j)) (u : Fin (pre j)) (v : Fin (J j))
    (t : Fin (tail j)) (d : Fin (src j).w) :
    (bits (strideLabels (retarget j)))[(((k.val*pre j+u.val)*J j+v.val)*tail j+t.val)*(src j).w+d.val]? =
    (bits (strideLabels j))[(((k.val*pre j+u.val)*J j+v.val)*tail j+(move j t).val)*(src j).w+d.val]? := by
  rw [bit j _ d,← records_retarget]
  exact bit (retarget j) _ d

#print axioms bits_retarget
#print axioms record
#print axioms bit
end
end AdaptiveTape.NativeFourier.Wire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

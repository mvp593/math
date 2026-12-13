/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartPath
import AdaptiveNativeAstraPivotPhysical

/-! Turn a pair of coordinates in the physical early-left/late-right bank
into `Slab` selectors.  The two main wings and their physical spacer are
strictly between these banks. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing
open OAI.Computability.IntegerMultiplication Strip Strip.Dims Adic
open OAI.Computability.NearSquareRoot.Interchange
open NativeStrideGather Layout NativeFourier.Axis
noncomputable section
set_option maxHeartbeats 1200000
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter)

abbrev L := 2^f j
abbrev D := L j ^ m j
abbrev G := NativeFourier.Packet.middle parameter (src j) (frag j) (a j) j.1.fragmentFits
abbrev S := AstraPivot.lastCount parameter (src j) (frag j) (a j)
abbrev gap := D j * G j * D j
abbrev P := pre j * J j
abbrev T := tail j * (src j).w
abbrev M := cells j * (src j).w

theorem suffix : count (L j ^ a j) (D j) (G j) ((L j ^ a j)*S j) = T j := by
  have h := NativeFourier.Packet.bitCount parameter (src j) (frag j) (a j) j.1.fragmentFits
  rw [AstraPivot.span_eq,AstraPivot.back_eq] at h; exact h

theorem full : count (P j) (L j ^ a j) (gap j) (S j) = M j := by
  have h : M j = P j * T j := by unfold M P T cells; ac_rfl
  rw [h,← suffix]; unfold count gap; ac_rfl

variable {j}

def early (i : Fin (a j)) : Loc j := ⟨i.val,by unfold slots; omega⟩
def late (i : Fin (a j)) : Loc j := ⟨a j+m j+i.val,by unfold slots; omega⟩
def select (i : Fin (a j)) : Walk.Move j := (early i,late i)

theorem lower (i : Fin (a j)) (k : Fin (m j)) :
    (early i).val < (main j k).val ∧ (main j k).val < (late i).val := by
  change i.val < a j + k.val ∧ a j + k.val < a j + m j + i.val; omega

private theorem stretch {A B U V n w : ℕ} (h : count A B U V = n) :
    count A B U (V*w) = n*w := by rw [← h]; unfold count; ac_rfl

private theorem addBit {A B U V n : ℕ} (h : count A B U V = n) (w : ℕ) :
    extendPerm (exchange h) w = exchange (stretch h) := by
  apply Equiv.ext; intro z
  obtain ⟨z,b,rfl⟩ := cat_surj z
  exact (extendPerm_at _ _ _).trans (inner _ _ _ _).symm

private theorem rem (h : slack j) (u : Loc j) :
    (thin j).n - (left j u + f j) = (src j).n - (start j u + f j) := by
  have := small_le h
  change ((src j).n - moved j) - _ = _
  unfold moved left start; omega

private theorem power (d : ℕ) : L j ^ d = 2^(d * f j) := by unfold L; rw [← pow_mul,Nat.mul_comm]

private abbrev fullBits (j : StrideStage cutoff parameter) :=
  frag j + a j * f j + m j * f j + a j * f j

private theorem room_back (h : slack j) (i : Fin (a j)) :
    room (field 2 ((thin j).n - (left j (late i) + f j)) ++ (thin j).B) * (src j).w =
    L j^(a j-i.val-1) * S j := by
  rw [room_cat,room_field,rem h,power]
  have fit : fullBits j ≤ (src j).n :=
    AstraPivot.spareFits parameter (src j) (frag j) (a j) j.1.fragmentFits
  have he : (src j).n - (start j (late i) + f j) = (a j-i.val-1)*f j + ((src j).n - fullBits j) := by
    have hx : (a j-i.val-1)*f j + i.val*f j + f j = a j*f j := by
      rw [← Nat.add_mul,show a j-i.val-1+i.val = a j - 1 by omega,← Nat.succ_mul,
        show (a j - 1).succ = a j by have := i.isLt; omega]
    change _ - (frag j+(a j + m j + i.val)*f j+f j) = _
    unfold fullBits at *; rw [Nat.add_mul,Nat.add_mul]; omega
  rw [he,pow_add]
  change _ * room (src j).B * (src j).w = _ * (2^((src j).n-fullBits j) * room (src j).B * (src j).w)
  ac_rfl

private theorem room_gap (h : slack j) (i : Fin (a j)) :
    room (field 2 ((thin j).n - (left j (early i) + f j)) ++ ((thin j).G ++ field 2 (left j (late i)))) =
      L j^(a j-i.val-1) * gap j * L j^i.val := by
  have fit : frag j+a j*f j + m j*f j ≤ (src j).n :=
    NativeFourier.Packet.fits parameter (src j) (frag j) (a j) j.1.fragmentFits
  have hx : (a j-i.val-1)*f j + i.val*f j + f j = a j*f j := by
    rw [← Nat.add_mul,show a j-i.val-1+i.val = a j - 1 by omega,← Nat.succ_mul,
      show (a j - 1).succ = a j by have := i.isLt; omega]
  have he : (src j).n - (start j (early i) + f j) = (a j-i.val-1)*f j + m j*f j +
      ((src j).n - (frag j + a j*f j + m j*f j)) := by
    change _ - (frag j + i.val*f j + f j) = _; omega
  have hh : moved j + left j (late i) = (frag j+a j*f j) + m j*f j + i.val*f j := by
    have := small_le h
    change _ + (small j + (a j + m j + i.val)*f j) = _
    unfold moved; rw [Nat.add_mul,Nat.add_mul]; omega
  have hg : G j = 2^((src j).n-(frag j+a j*f j+m j*f j)) * (room (src j).G * 2^(frag j+a j*f j)) := by
    change room (field 2 ((src j).n-(frag j+a j*f j+m j*f j)) ++ ((src j).G ++ field 2 (frag j+a j*f j))) = _
    simp only [room_cat,room_field]
  rw [room_cat,room_field,rem h,he,room_cat,room_field]
  change _ * (room ((src j).G ++ field 2 (moved j)) * _) = _
  rw [room_cat,room_field,Nat.mul_assoc (room (src j).G),← pow_add,hh]
  unfold gap D; simp only [hg,power,pow_add]; ac_rfl

theorem digit_eq (h : slack j) (i : Fin (a j)) : act h (early i) (late i) = digit (full j) i := by
  change extendPerm (exchange (extent h (early i) (late i))) (src j).w = _
  rw [addBit]
  exact NativeFourier.Axis.congr _ _ (by rw [power]; rfl) rfl (room_gap h i) (room_back h i)

#print axioms full
#print axioms digit_eq
end
end AdaptiveTape.NativeAstraChart.Slab.Wing
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

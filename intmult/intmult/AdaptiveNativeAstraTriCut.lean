/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintSegment
import OAI.Computability.IntegerMultiplication.Match

/-! A unary cut on complete spectator blocks implements a cyclic address
translation. A single-unit cut followed by reversal implements negation. -/
namespace AdaptiveTape.NativeSite.AstraTri
open OAI.Computability.IntegerMultiplication Code Bits Strip
variable {A : Type} {n : ℕ}

def slide (x : Tally × List A) := (cutLists x).2 ++ (cutLists x).1

def flip (x : List A) := (slide (tally 1,x)).reverse

theorem slide_easy [Codec A] : Easy (slide (A := A)) := by
  have h : Easy (cutLists (X := A)) := easy_cut Easy.identity
  exact (h.sndCompose.pair h.fstCompose).compose Easy.append

theorem flip_easy [Codec A] : Easy (flip (A := A)) :=
  (((Easy.const (tally 1)).pair Easy.identity).compose slide_easy).compose Easy.reverse

def tab (x : ZMod n → A) := List.ofFn fun i : Fin n => x i.val

@[simp] theorem length_tab (x : ZMod n → A) : (tab x).length = n := List.length_ofFn

theorem slide_rotate (x : ZMod n → A) (d : ℕ) (hd : d ≤ n) :
    slide (tally d,tab x) = (tab x).rotate d := by
  rw [List.rotate_eq_drop_append_take (by simpa using hd : d ≤ (tab x).length)]
  simp only [slide,cutLists,tally_length]

theorem slide_tab [NeZero n] (x : ZMod n → A) (d : ZMod n) :
    slide (tally d.val,tab x) = tab (fun z => x (z+d)) := by
  rw [slide_rotate x _ (ZMod.val_lt d).le]
  apply List.ext_getElem
  · simp
  intro j h k
  rw [List.getElem_rotate]
  simp only [tab,List.getElem_ofFn,List.length_ofFn]
  apply congrArg x
  rw [← ZMod.val_natCast n (j+d.val), ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val]

theorem flip_tab [NeZero n] (x : ZMod n → A) :
    flip (tab x) = tab (fun z => x (-z)) := by
  rw [flip,slide_rotate x 1 (Nat.pos_of_ne_zero (NeZero.ne n))]
  apply List.ext_getElem
  · simp
  intro j h k
  rw [List.getElem_reverse,List.getElem_rotate]
  simp only [tab,List.getElem_ofFn,List.length_ofFn,List.length_rotate]
  apply congrArg x
  simp only [length_tab] at k
  rw [← ZMod.val_natCast, ZMod.natCast_zmod_val]
  apply eq_neg_of_add_eq_zero_left
  rw [← Nat.cast_add, show n - 1 - j + 1 + j = n by omega, ZMod.natCast_self]

#print axioms slide_easy
#print axioms flip_easy
#print axioms slide_tab
#print axioms flip_tab
end AdaptiveTape.NativeSite.AstraTri
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTriFlat

/-! The shift instruction on a flat record bank. Its additional operand
is at most one unary digit per prefix, charged to the same payload. -/
namespace AdaptiveTape.NativeSite.AstraTri
open OAI.Computability.IntegerMultiplication Code Bits Strip
open AstraMint
noncomputable section
variable {A : Type} {p n s N : ℕ} [NeZero n]

def applyShift (h : p*n*s=N) (x : Fin N → A) (d : Fin p → ZMod n) :=
  bank (permute (fun u z => z+d u) (view h x))

theorem applyShift_read (h : p*n*s=N) (x : Fin N → A) (d : Fin p → ZMod n) (i j : Fin N)
    (u : Fin p) (z : ZMod n) (v : Fin s)
    (hi : i.val = (u.val*n+z.val)*s+v.val) (hj : j.val = (u.val*n+(z+d u).val)*s+v.val) :
    (applyShift h x d)[i.val]? = some (x j) := by
  rw [hi,← ordinal_val,applyShift,read]
  exact congrArg (fun k => some (x k)) (Fin.ext ((ordinal_val u (z+d u) v).trans hj.symm))

section Family
variable {I : Type} [Codec A] {R N p n s : I → ℕ} [∀ i, NeZero (n i)]
  (h : ∀ i, p i*n i*s i=N i) (hp : ∀ i, 0 < p i) (hs : ∀ i, 0 < s i)
  (x : (i : I) → Fin (N i) → A) (hx : ∀ i j, size (x i j) ≤ R i)
  (d : (i : I) → Fin (p i) → ZMod (n i))
include hp hs hx

theorem paidShift : Fast R N (fun i => (bare (p i) (n i) (s i) (x i),offsets (d i)))
    (fun i => applyShift (h i) (x i) (d i)) := by
  have a := from_bare h hp hs x hx
  have hd : Fits R N (fun i => offsets (d i)) := by
    refine (((Cost.vol R N).times 4).add (Cost.const R N 1)).mono ?_
    intro i
    have hz : ∀ j, size (tally (d i j).val) ≤ 2*n i+1 := by
      intro j; rw [size_tally,tally_length]; have := (d i j).val_lt; omega
    refine (sizeTab _ hz).trans ?_
    have hle := (Nat.le_mul_of_pos_right (p i*n i) (hs i)).trans (h i).le
    have hpn := Nat.le_mul_of_pos_right (p i) (Nat.pos_of_ne_zero (NeZero.ne (n i)))
    nlinarith
  have w := a.payload.start.pair hd
  have f := Fast.easy w Easy.fst
  have b : Start R N (fun i => (bare (p i) (n i) (s i) (x i),offsets (d i)))
      (fun i => view (h i) (x i)) := ⟨hs,a.volume,f.thenDo a.pre,f.thenDo a.radix,
      f.thenDo a.tail,f.thenDo a.payload⟩
  exact b.shift (Fast.easy w Easy.snd)
end Family

#print axioms applyShift_read
#print axioms paidShift
end
end AdaptiveTape.NativeSite.AstraTri
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

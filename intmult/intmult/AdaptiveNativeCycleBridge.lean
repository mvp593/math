/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleABI

namespace AdaptiveTape.NativeCycle

open AdaptiveTape

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- The length-`d` cyclic segment of `l` (viewed modulo `b`) starting at
position `k`: drop the first `k` entries, then wrap around to the front. -/
private def seg (l : List (Module.End R M)) (b k d : ℕ) : List (Module.End R M) :=
  ((l.drop k) ++ (l.take (k + d - b))).take d

private lemma seg_length {b : ℕ} (l : List (Module.End R M)) (hl : l.length = b)
    {k d : ℕ} (hk : k < b) (hd : d ≤ b) : (seg l b k d).length = d := by
  unfold seg
  rw [List.length_take]
  apply Nat.min_eq_left
  rw [List.length_append, List.length_drop, List.length_take, hl]
  by_cases h : k + d ≤ b
  · have hkdb : k + d - b = 0 := by omega
    rw [hkdb]
    simp
    omega
  · have : b ≤ k + d - b + b := by omega
    have hmin : min (k + d - b) b = k + d - b := by
      apply Nat.min_eq_left
      omega
    rw [hmin]
    omega

private lemma seg_getElem? {b : ℕ} (l : List (Module.End R M)) (hl : l.length = b)
    {k d : ℕ} (hk : k < b) (hd : d ≤ b) (j : ℕ) :
    (seg l b k d)[j]? = if j < d then l[(k + j) % b]? else none := by
  unfold seg
  rw [List.getElem?_take]
  by_cases hj : j < d
  · rw [if_pos hj, if_pos hj]
    by_cases hkj : k + j < b
    · rw [List.getElem?_append_left (by rw [List.length_drop, hl]; omega),
        List.getElem?_drop, Nat.mod_eq_of_lt hkj]
    · have h1 : b - k ≤ j := by omega
      rw [List.getElem?_append_right (by rw [List.length_drop, hl]; omega),
        List.getElem?_take, List.length_drop, hl]
      have h2 : j - (b - k) < k + d - b := by omega
      rw [if_pos h2]
      have h3 : (k + j) % b = j - (b - k) := by
        have heq : k + j = (j - (b - k)) + b := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h3]
  · rw [if_neg hj, if_neg hj]

private lemma seg_succ {b : ℕ} (l : List (Module.End R M)) (hl : l.length = b)
    {k d : ℕ} (hk : k < b) (hd : d + 1 ≤ b) :
    seg l b k (d + 1) = seg l b k d ++ [l[(k + d) % b]?.getD 1] := by
  apply List.ext_getElem?
  intro j
  rw [seg_getElem? (d := d + 1) l hl hk hd j, List.getElem?_append,
    seg_getElem? (d := d) l hl hk (by omega) j]
  have hlen : (seg l b k d).length = d := seg_length l hl hk (by omega)
  by_cases hj : j < d
  · rw [if_pos hj, hlen, if_pos hj, if_pos (by omega : j < d + 1)]
  · by_cases hjd : j = d
    · subst hjd
      rw [hlen, if_neg (by omega : ¬ j < j), if_pos (by omega : j < j + 1)]
      have hlt : (k + j) % b < l.length := by
        rw [hl]
        exact Nat.mod_lt _ (by omega)
      simp only [Nat.sub_self, List.getElem?_cons_zero, List.getElem?_eq_getElem hlt]
      simp
    · rw [hlen, if_neg hj, if_neg (by omega : ¬ j < d + 1)]
      have h2 : [l[(k + d) % b]?.getD 1][j - d]? = none := by
        rw [List.getElem?_eq_none_iff]
        simp only [List.length_cons, List.length_nil]
        omega
      rw [h2]

private lemma stages_sub_one {b : ℕ} [NeZero b] (l : List (Module.End R M)) (i : ZMod b) :
    stages (b := b) l (i - 1) = l[(i.val + b - 1) % b]?.getD 1 := by
  unfold stages
  have hcast : ((i.val + b - 1 : ℕ) : ZMod b) = i - 1 := by
    rw [Nat.cast_sub (by have := i.val_lt; omega), Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_self, Nat.cast_one]
    simp
  have hval : (i - 1).val = (i.val + b - 1) % b := by
    rw [← hcast, ZMod.val_natCast]
  rw [hval]

private lemma k_sub_one {b : ℕ} [NeZero b] (i : ZMod b) {d : ℕ} (hd : d + 1 ≤ b) :
    ((i - 1).val + b - d) % b = (i.val + b - (d + 1)) % b := by
  have hcast : ((i.val + b - 1 : ℕ) : ZMod b) = i - 1 := by
    rw [Nat.cast_sub (by have := i.val_lt; omega), Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_self, Nat.cast_one]
    simp
  have hval : (i - 1).val = (i.val + b - 1) % b := by
    rw [← hcast, ZMod.val_natCast]
  rw [hval]
  have h1 : (i.val + b - 1) % b + b - d = (i.val + b - 1) % b + (b - d) := by omega
  rw [h1, Nat.mod_add_mod]
  have h2 : (i.val + b - 1) + (b - d) = (i.val + b - (d + 1)) + b := by
    have := i.val_lt
    omega
  rw [h2, Nat.add_mod_right]

private lemma cyclicProduct_eq_seg_reverse_prod {b : ℕ} [NeZero b]
    (l : List (Module.End R M)) (hl : l.length = b) :
    ∀ d : ℕ, d ≤ b → ∀ i : ZMod b,
      cyclicProduct (stages (b := b) l) d i =
        (seg l b ((i.val + b - d) % b) d).reverse.prod := by
  intro d
  induction d with
  | zero =>
    intro _ i
    simp [cyclicProduct, seg]
  | succ d ih =>
    intro hd i
    have hd' : d ≤ b := by omega
    have hk : (i.val + b - (d + 1)) % b < b := Nat.mod_lt _ (NeZero.pos b)
    rw [cyclicProduct, ih hd' (i - 1), k_sub_one i (by omega : d + 1 ≤ b)]
    rw [seg_succ l hl hk hd, List.reverse_append]
    simp only [List.reverse_singleton, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    congr 1
    rw [stages_sub_one]
    congr 2
    have hmod : ((i.val + b - (d + 1)) % b + d) % b = (i.val + b - 1) % b := by
      rw [Nat.mod_add_mod]
      have heq : (i.val + b - (d + 1)) + d = i.val + b - 1 := by
        have := i.val_lt
        omega
      rw [heq]
    rw [hmod]

/-- The bridge: if every cyclic rotation of `l` (in execution order) has
reversed product `a • 1` and `l` has length `b`, then the length-`b` cyclic
product of the associated stage function at every clock position is `a • 1`. -/
theorem cycles_cyclicProduct {b : ℕ} [NeZero b] {l : List (Module.End R M)} {a : R}
    (hc : Cycles l a) (hl : l.length = b) (i : ZMod b) :
    cyclicProduct (stages (b := b) l) b i = a • 1 := by
  rw [cyclicProduct_eq_seg_reverse_prod l hl b le_rfl i]
  have hk : (i.val + b - b) % b = i.val := by
    rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt i.val_lt]
  have hseg : seg l b ((i.val + b - b) % b) b = l.drop i.val ++ l.take i.val := by
    unfold seg
    rw [hk]
    have hiv : i.val < b := i.val_lt
    have hlen : (l.drop i.val ++ l.take (i.val + b - b)).length ≤ b := by
      rw [List.length_append, List.length_drop, List.length_take, hl]
      have h1 : i.val + b - b = i.val := by omega
      rw [h1, Nat.min_eq_left (le_of_lt hiv)]
      omega
    have htake : ((l.drop i.val ++ l.take (i.val + b - b))).take b =
        l.drop i.val ++ l.take (i.val + b - b) := List.take_of_length_le hlen
    rw [htake]
    have h1 : i.val + b - b = i.val := by omega
    rw [h1]
  rw [hseg]
  exact hc (l.take i.val) (l.drop i.val) (List.take_append_drop i.val l).symm

#print axioms cycles_cyclicProduct

end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

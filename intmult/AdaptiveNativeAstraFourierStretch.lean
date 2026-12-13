/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierBand

namespace AdaptiveTape.NativeFourier.Axis
open NativeAstraChart
noncomputable section
variable {P L G S N M A D : ℕ}

/-- A leading spectator may be arbitrarily large/non-binary. -/
theorem outer (h : count P L G S = N) (k : count (A*P) L G S = M)
    (a : Fin A) (z : Fin N) (i : Fin M) (hi : i.val = a.val*N + z.val) :
    (exchange k i).val = a.val*N + (exchange h z).val := by
  obtain ⟨p,l,g,r,s,rfl⟩ := atRow_surj h z
  have e (l r : Fin L) : (atRow k (cat a p) l g r s).val =
      a.val*N + (atRow h p l g r s).val := by
    simp only [val,cat_val]
    rw [← h]; unfold count; ring
  have he : i = atRow k (cat a p) l g r s := Fin.ext (hi.trans (e l r).symm)
  rw [he,swap,swap,e]

/-- A final spectator is carried at exactly the same ordinal. -/
theorem inner (h : count P L G S = N) (k : count P L G (S*D) = N*D)
    (z : Fin N) (d : Fin D) : exchange k (cat z d) = cat (exchange h z) d := by
  obtain ⟨p,l,g,r,s,rfl⟩ := atRow_surj h z
  have e (l r : Fin L) : cat (atRow h p l g r s) d = atRow k p l g r (cat s d) := by
    apply Fin.ext; simp only [val,cat_val]; ring
  rw [e,swap,swap,e]

/-- The sign comparison is made on the two selected slot ordinals only. -/
theorem sign (h : count P L G S = N) (p : Fin P) (l : Fin L) (g : Fin G)
    (r : Fin L) (s : Fin S) : exchange h (atRow h p l g r s) < atRow h p l g r s ↔ r < l := by
  rw [swap,Fin.lt_def,val,val]
  have hs : 0 < S := Nat.zero_lt_of_lt s.isLt
  have hg : 0 < G := Nat.zero_lt_of_lt g.isLt
  rw [Nat.add_lt_add_iff_right, Nat.mul_lt_mul_right hs]
  have hle (a b : Fin L) (hab : a < b) :
      ((p.val*L+a.val)*G+g.val)*L+b.val < ((p.val*L+b.val)*G+g.val)*L+a.val := by
    have ht : (p.val*L+a.val)*G+g.val < (p.val*L+b.val)*G+g.val := by
      rw [Nat.add_lt_add_iff_right,Nat.mul_lt_mul_right hg,Nat.add_lt_add_iff_left]; exact hab
    have := Nat.mul_le_mul_right L ht
    rw [Nat.succ_mul] at this
    omega
  rcases lt_trichotomy r l with hlt|rfl|hgt
  · exact iff_of_true (hle r l hlt) hlt
  · simp
  · exact iff_of_false (not_lt_of_gt (hle l r hgt)) (not_lt_of_gt hgt)

#print axioms outer
#print axioms inner
#print axioms sign
end
end AdaptiveTape.NativeFourier.Axis
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

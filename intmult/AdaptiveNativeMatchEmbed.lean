/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatchABI

namespace AdaptiveTape.NativeMatch

open NativePairLoop.Path NativeCycle NativeSite NativeLarge
open AdaptiveNativeDigitOrdinal

variable {p : ℕ} [Fact p.Prime]

variable {P b S n : ℕ} {hn : P * b * S = n} {u u2 : Fin P} {v v2 : Fin S}

/-- Equality of cast flat ordinals is equality of the three coordinates. -/
theorem cast_idx_eq_iff {j i : Fin b} :
    Fin.cast hn (idx u j v) = Fin.cast hn (idx u2 i v2) ↔ u = u2 ∧ j = i ∧ v = v2 := by
  constructor
  · intro heq
    have hidx : idx u j v = idx u2 i v2 :=
      Fin.ext (by simpa using congrArg Fin.val heq)
    have htriple := idx_injective (a₁ := ((u, j), v)) (a₂ := ((u2, i), v2)) hidx
    have hfst := congrArg Prod.fst htriple
    exact ⟨congrArg Prod.fst hfst, congrArg Prod.snd hfst, congrArg Prod.snd htriple⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- A column is linear in its scalar entry (addition). -/
theorem column_add (i : Fin b) (a c : ZMod p) :
    column hn u i v (a + c) = column hn u i v a + column hn u i v c := by
  classical
  ext k
  by_cases h : Fin.cast hn (idx u i v) = k
  · rw [← h]; simp [column]
  · simp only [column, Pi.add_apply, Pi.single_eq_of_ne' h, add_zero]

/-- A column is linear in its scalar entry (scalar multiplication). -/
theorem column_smul (i : Fin b) (c a : ZMod p) :
    column hn u i v (c • a) = c • column hn u i v a := by
  classical
  ext k
  by_cases h : Fin.cast hn (idx u i v) = k
  · rw [← h]; simp [column]
  · simp only [column, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne' h, mul_zero]

theorem column_zero (i : Fin b) : column hn u i v (0 : ZMod p) = 0 := by
  simp [column]

/-- Any column is the scalar multiple of the unit column at the same slot. -/
theorem column_eq_smul_one (i : Fin b) (a : ZMod p) :
    column hn u i v a = a • column hn u i v 1 := by
  have h : column hn u i v (a • (1 : ZMod p)) = a • column hn u i v 1 :=
    column_smul i a 1
  simpa using h

/-- Reading an embedded vector at the flat ordinal of `(u2, i, v2)`:
it is `y i` exactly on its own `(u, v)` slot and `0` elsewhere. -/
theorem embed_cast_idx (y : Vec p b) (i : Fin b) :
    embed hn u v y (Fin.cast hn (idx u2 i v2)) =
      if u = u2 ∧ v = v2 then y i else 0 := by
  unfold embed
  rw [Finset.sum_apply]
  by_cases h : u = u2 ∧ v = v2
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩]
    calc (∑ c, column hn u c v (y c) (Fin.cast hn (idx u i v)))
        = column hn u i v (y i) (Fin.cast hn (idx u i v)) := by
          apply Finset.sum_eq_single i
          · intro j _ hji
            have hne : Fin.cast hn (idx u j v) ≠ Fin.cast hn (idx u i v) := by
              intro heq
              exact hji (cast_idx_eq_iff.mp heq).2.1
            simp [column, Pi.single_eq_of_ne' hne]
          · simp
      _ = y i := by simp [column]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j _
    have hne : Fin.cast hn (idx u j v) ≠ Fin.cast hn (idx u2 i v2) := by
      intro heq
      obtain ⟨hu, -, hv⟩ := cast_idx_eq_iff.mp heq
      exact h ⟨hu, hv⟩
    simp [column, Pi.single_eq_of_ne' hne]

/-- Embedding a single basis vector gives the corresponding column. -/
theorem embed_single (i : Fin b) (a : ZMod p) :
    embed hn u v (Pi.single i a : Vec p b) = column hn u i v a := by
  unfold embed
  have hsingle : (∑ j, column hn u j v ((Pi.single i a : Vec p b) j) : Vec p n)
      = column hn u i v ((Pi.single i a : Vec p b) i) := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji, column_zero]
    · simp
  rw [hsingle]
  simp

/-- Unit-specialisation of `embed_single`. -/
theorem embed_single_one (i : Fin b) :
    embed hn u v (Pi.single i (1 : ZMod p)) = column hn u i v 1 :=
  embed_single i 1

theorem embed_zero : embed hn u v (0 : Vec p b) = 0 := by
  simp [embed, column_zero]

theorem embed_add (y z : Vec p b) :
    embed hn u v (y + z) = embed hn u v y + embed hn u v z := by
  simp only [embed, Pi.add_apply, column_add, Finset.sum_add_distrib]

theorem embed_smul (c : ZMod p) (y : Vec p b) :
    embed hn u v (c • y) = c • embed hn u v y := by
  unfold embed
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply, column_smul]

theorem embed_sum {ι : Type*} (s : Finset ι) (w : ι → Vec p b) :
    embed hn u v (∑ i ∈ s, w i) = ∑ i ∈ s, embed hn u v (w i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [embed_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, embed_add, ih]

/-- Embedding is the sum of scalar multiples of the unit columns. -/
theorem embed_eq_sum_smul_column (y : Vec p b) :
    embed hn u v y = ∑ i, (y i) • column hn u i v (1 : ZMod p) := by
  unfold embed
  apply Finset.sum_congr rfl
  intro i _
  exact column_eq_smul_one i (y i)

/-- If a linear endomorphism `L` of the long bank sends each unit column
`column hn u i v 1` to the embedding of the `i`-th column of `F`, then
`L` intertwines the embedding with `F` on every vector. -/
theorem linearMap_embed_apply (L : Vec p n →ₗ[ZMod p] Vec p n)
    (F : Vec p b →ₗ[ZMod p] Vec p b)
    (hL : ∀ i : Fin b, L (column hn u i v (1 : ZMod p)) =
      embed hn u v (F (Pi.single i (1 : ZMod p))))
    (y : Vec p b) :
    L (embed hn u v y) = embed hn u v (F y) := by
  have hy : y = ∑ i, (y i) • Pi.single i (1 : ZMod p) := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  have hFy : F y = ∑ i, (y i) • F (Pi.single i (1 : ZMod p)) := by
    conv_lhs => rw [hy]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact map_smul F _ _
  calc L (embed hn u v y)
      = ∑ i, (y i) • embed hn u v (F (Pi.single i (1 : ZMod p))) := by
        rw [embed_eq_sum_smul_column, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, hL i]
    _ = embed hn u v (F y) := by
        rw [hFy, embed_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [embed_smul]

#print axioms embed_cast_idx
#print axioms embed_single
#print axioms embed_single_one
#print axioms linearMap_embed_apply

end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

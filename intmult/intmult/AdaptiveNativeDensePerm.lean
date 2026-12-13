/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI
import AdaptiveNativeRowMultiply

namespace AdaptiveTape.NativePoly
open NativeMatrix NativePrice Polynomial
open OAI.Computability.IntegerMultiplication Code
variable {p : ℕ} [Fact p.Prime]

/-- Lift a permutation of encoded rows to a permutation of polynomials.
`enc n` need not be injective, so there is no inverse of `List.Perm.map`
in general; instead induct on `l`: the head row `enc n f` occurs in
`rows`, split `rows` at that occurrence, apply the induction hypothesis
to the remaining rows, then reinsert `f` at the same position (splitting
the lifted list `l₂` at the corresponding length). -/
theorem exists_perm_map_enc_eq {n : ℕ} {l : List (ZMod p)[X]} {rows : List Row}
    (h : rows.Perm (l.map (enc n))) :
    ∃ l₂ : List (ZMod p)[X], l₂.Perm l ∧ rows = l₂.map (enc n) := by
  induction l generalizing rows with
  | nil =>
    have hrows : rows = [] := by
      have hlen := h.length_eq
      simp only [List.map_nil, List.length_nil] at hlen
      exact List.length_eq_zero_iff.mp hlen
    exact ⟨[], List.Perm.refl [], by simp [hrows]⟩
  | cons f l ih =>
    simp only [List.map_cons] at h
    have hf : enc n f ∈ rows := h.symm.subset (List.mem_cons_self)
    obtain ⟨s, t, hs⟩ := List.append_of_mem hf
    have htail : (s ++ t).Perm (l.map (enc n)) := by
      have h' : (enc n f :: (s ++ t)).Perm (enc n f :: l.map (enc n)) :=
        (List.perm_middle (l₁ := s) (l₂ := t)).symm.trans (hs ▸ h)
      exact h'.cons_inv
    obtain ⟨l₂, hl₂perm, hl₂eq⟩ := ih htail
    have hmap : l₂.map (enc n) = s ++ t := hl₂eq.symm
    set a := l₂.take s.length with ha
    set b := l₂.drop s.length with hb
    have hab : a ++ b = l₂ := List.take_append_drop _ _
    have htake : a.map (enc n) = s := by
      have hh := congrArg (fun r : List Row => r.take s.length) hmap
      simpa [ha, List.map_take] using hh
    have hdrop : b.map (enc n) = t := by
      have hh := congrArg (fun r : List Row => r.drop s.length) hmap
      rw [← List.map_drop,
        List.drop_append_of_le_length (le_refl _), List.drop_length] at hh
      exact hh
    refine ⟨a ++ f :: b, ?_, ?_⟩
    · have h1 : (a ++ f :: b).Perm (f :: (a ++ b)) := List.perm_middle
      have h2 : f :: (a ++ b) = f :: l₂ := by rw [hab]
      exact h1.trans (h2 ▸ hl₂perm.cons f)
    · rw [List.map_append, List.map_cons, htake, hdrop]
      exact hs

/-- The row product is unchanged by permuting the encoded rows. -/
theorem multiply_list_perm (n : ℕ) (l : List (ZMod p)[X]) (rows : List Row)
    (h : rows.Perm (l.map (enc n))) :
    prodT mulRow (tally n, tally p, oneT (tally n, tally p), rows) = enc n l.prod := by
  obtain ⟨l₂, hl₂perm, rfl⟩ := exists_perm_map_enc_eq h
  rw [multiply_list, hl₂perm.prod_eq]

#print axioms multiply_list_perm
end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

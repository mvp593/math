/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshHermite

/-! Native good-window cover (completion-proof chapter 03, §1).

Given a row indexing `e : (Fin v → F) ≃ Fin R` and a finset `S` of shifts
(e.g. the bad set outside the good window), enumerate the image `e(S)` in
increasing order.  The resulting embedding `bad : Fin S.card ↪ Fin R`
satisfies: a row index `i` is outside the range of `bad` iff its shift
`e.symm i` is outside `S`, and `bad` is strictly monotone (sorted order).
-/

namespace AdaptiveTape.NativeGood

variable {F : Type*} {v R : ℕ}

/-- The image of `S` under the row indexing `e`, as a finset of row indices. -/
def rowSet (e : (Fin v → F) ≃ Fin R) (S : Finset (Fin v → F)) : Finset (Fin R) :=
  S.map e.toEmbedding

/-- Enumerate `e(S)` in sorted (increasing) order, via `Finset.orderEmbOfFin`. -/
noncomputable def badEmbedding (e : (Fin v → F) ≃ Fin R) (S : Finset (Fin v → F)) :
    Fin S.card ↪ Fin R :=
  ((rowSet e S).orderEmbOfFin (by simp [rowSet])).toEmbedding

theorem rowSet_card (e : (Fin v → F) ≃ Fin R) (S : Finset (Fin v → F)) :
    (rowSet e S).card = S.card := by
  simp [rowSet]

/-- The range of `badEmbedding e S` is exactly the finset image `e(S)`. -/
theorem badEmbedding_range (e : (Fin v → F) ≃ Fin R) (S : Finset (Fin v → F)) :
    Set.range (badEmbedding e S) = ↑(S.map e.toEmbedding) := by
  unfold badEmbedding rowSet
  exact Finset.range_orderEmbOfFin _ _

/-- Membership in the image finset, pulled back along `e`. -/
theorem mem_rowSet_iff (e : (Fin v → F) ≃ Fin R) (S : Finset (Fin v → F)) (i : Fin R) :
    i ∈ rowSet e S ↔ e.symm i ∈ S := by
  constructor
  · intro hi
    simp only [rowSet, Finset.mem_map, Equiv.toEmbedding_apply] at hi
    obtain ⟨a, ha, hai⟩ := hi
    rw [← hai]
    simpa using ha
  · intro hi
    have : i ∈ rowSet e S := by
      simp only [rowSet, Finset.mem_map, Equiv.toEmbedding_apply]
      exact ⟨e.symm i, hi, by simp⟩
    exact this

/-- A row index is missed by the sorted enumeration iff its shift is good
(not in `S`). -/
theorem badEmbedding_not_mem_range_iff (e : (Fin v → F) ≃ Fin R) (S : Finset (Fin v → F))
    (i : Fin R) :
    i ∉ Set.range (badEmbedding e S) ↔ e.symm i ∉ S := by
  rw [badEmbedding_range]
  simp only [Finset.mem_coe]
  constructor
  · intro hi hmem
    apply hi
    rw [Finset.mem_map]
    exact ⟨e.symm i, hmem, by simp⟩
  · intro hi hmem
    rw [Finset.mem_map] at hmem
    obtain ⟨a, ha, hai⟩ := hmem
    simp only [Equiv.toEmbedding_apply] at hai
    apply hi
    rw [← hai]
    simpa using ha

/-- The sorted enumeration is strictly monotone. -/
theorem badEmbedding_strictMono (e : (Fin v → F) ≃ Fin R) (S : Finset (Fin v → F)) :
    StrictMono (badEmbedding e S) :=
  ((rowSet e S).orderEmbOfFin (by simp [rowSet])).strictMono

theorem badEmbedding_monotone (e : (Fin v → F) ≃ Fin R) (S : Finset (Fin v → F)) :
    Monotone (badEmbedding e S) :=
  (badEmbedding_strictMono e S).monotone

/-- Every enumerated index pulls back to a member of `S`. -/
theorem badEmbedding_symm_mem (e : (Fin v → F) ≃ Fin R) (S : Finset (Fin v → F))
    (j : Fin S.card) :
    e.symm (badEmbedding e S j) ∈ S := by
  rw [← mem_rowSet_iff e S (badEmbedding e S j)]
  unfold badEmbedding
  exact Finset.orderEmbOfFin_mem _ _ _

/-- Main existential statement, with all expressions explicit. -/
theorem exists_badEmbedding (e : (Fin v → F) ≃ Fin R) (S : Finset (Fin v → F)) :
    ∃ bad : Fin S.card ↪ Fin R,
      (∀ i : Fin R, i ∉ Set.range bad ↔ e.symm i ∉ S) ∧
      StrictMono bad ∧
      Monotone bad ∧
      (∀ j : Fin S.card, e.symm (bad j) ∈ S) ∧
      Set.range bad = ↑(S.map e.toEmbedding) := by
  exact ⟨badEmbedding e S,
    fun i => badEmbedding_not_mem_range_iff e S i,
    badEmbedding_strictMono e S,
    badEmbedding_monotone e S,
    fun j => badEmbedding_symm_mem e S j,
    badEmbedding_range e S⟩

/-! ### Instantiation: the Walsh bad set outside the good window (chapter 03 §1)

Here `S` is `compactExceptionalShifts` (shifts whose shifted count falls
outside the good window), `e` is given by a `WalshShiftOrder` row indexing
inverted, and the cardinality bound `S.card ≤ walshRepairChecks k`
(`= ⌊R / m³⌋`) is `AdaptiveTape.walshExceptionalShifts_card`. -/

variable [Field F] [Fintype F]

theorem exists_walsh_badEmbedding (k : ℕ)
    (hF : Fintype.card F = 2 ^ walshShiftDegree k)
    (project : F →+ ZMod 2) (hproject : Function.Surjective project)
    (node : Fin (walshQueryCount k) → F) (hnode : Function.Injective node)
    (row : WalshShiftOrder k F)
    (sign : Fin (walshQueryCount k) → ZMod 2) :
    ∃ bad : Fin (compactExceptionalShifts (v := walshShiftMoment k) project node sign (walshWindowRadius k)).card ↪
        Fin (walshShiftCount k),
      (∀ i : Fin (walshShiftCount k),
        i ∉ Set.range bad ↔
          row i ∉ compactExceptionalShifts (v := walshShiftMoment k) project node sign (walshWindowRadius k)) ∧
      StrictMono bad ∧
      (compactExceptionalShifts (v := walshShiftMoment k) project node sign (walshWindowRadius k)).card ≤
        walshRepairChecks k := by
  obtain ⟨bad, hbad, hmono, -, -, -⟩ :=
    exists_badEmbedding row.symm
      (compactExceptionalShifts (v := walshShiftMoment k) project node sign (walshWindowRadius k))
  refine ⟨bad, ?_, hmono,
    walshExceptionalShifts_card k hF project hproject node hnode sign⟩
  intro i
  exact hbad i

end AdaptiveTape.NativeGood

#print axioms AdaptiveTape.NativeGood.exists_badEmbedding
#print axioms AdaptiveTape.NativeGood.badEmbedding_not_mem_range_iff
#print axioms AdaptiveTape.NativeGood.badEmbedding_strictMono
#print axioms AdaptiveTape.NativeGood.exists_walsh_badEmbedding
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.EliminationRowContent

namespace IntegerFactoring

/-- Read a coordinate of an augmented row, with zero padding. -/
def eliminationEntry : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: rest, j + 1 => eliminationEntry rest j

theorem eliminationEntry_eq_getElem {row : List Int} {j : Nat} (hj : j < row.length) :
    eliminationEntry row j = row[j] := by
  induction row generalizing j with
  | nil => exact False.elim (Nat.not_lt_zero _ hj)
  | cons a row ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih (Nat.lt_of_succ_lt_succ hj)

theorem eliminationEntry_eq_zero {row : List Int} {j : Nat} (hj : row.length ≤ j) :
    eliminationEntry row j = 0 := by
  induction row generalizing j with
  | nil => rfl
  | cons a row ih =>
    cases j with
    | zero => simp at hj
    | succ j => exact ih (Nat.le_of_succ_le_succ hj)

theorem eliminationEntry_scale (a : Int) (row : List Int) (j : Nat) :
    eliminationEntry (row.map (a * ·)) j = a * eliminationEntry row j := by
  induction row generalizing j with
  | nil => simp [eliminationEntry]
  | cons x xs ih => cases j <;> simp [eliminationEntry, ih]

theorem eliminationEntry_cross (a b : Int) (left right : List Int) (j : Nat) :
    eliminationEntry (crossCoefficients a b left right) j =
      a * eliminationEntry left j - b * eliminationEntry right j := by
  induction left generalizing right j with
  | nil =>
    cases right with
    | nil => simp [crossCoefficients, eliminationEntry]
    | cons y ys =>
      change eliminationEntry ((y :: ys).map (fun t => -(b * t))) j = _
      have e : (fun t : Int => -(b * t)) = (-b * ·) := by
        funext t
        rw [Int.neg_mul]
      rw [e, eliminationEntry_scale]
      simp [eliminationEntry, Int.neg_mul]
  | cons x xs ih =>
    cases right with
    | nil =>
      change eliminationEntry ((x :: xs).map (a * ·)) j = _
      rw [eliminationEntry_scale]
      simp only [eliminationEntry, Int.mul_zero, Int.sub_zero]
    | cons y ys => cases j <;> simp [crossCoefficients, eliminationEntry, ih]

theorem eliminationEntry_restore_zero (processed j : Nat) (row : RelationEquation)
    (hj : j < processed) : eliminationEntry (restoreEliminationColumns processed row) (j + 1) = 0 := by
  change eliminationEntry (List.replicate processed 0 ++ row.1) j = 0
  induction processed generalizing j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j (by omega)

theorem eliminationEntry_restore_head (processed : Nat) (row : RelationEquation) :
    eliminationEntry (restoreEliminationColumns processed row) (processed + 1) = equationLead row := by
  obtain ⟨coeffs, rhs⟩ := row
  change eliminationEntry (List.replicate processed 0 ++ coeffs) processed = equationLead (coeffs, rhs)
  induction processed with
  | zero => cases coeffs <;> rfl
  | succ n ih => exact ih

/-- After restoring eliminated columns as zeros, a row is a scaled original
row plus an integer combination of the original rows selected as pivots. -/
def HasEliminationSourceFrom (selected : List (List Int)) (source current : List Int) : Prop :=
  ∃ divisor factor : Int, divisor ≠ 0 ∧ factor ≠ 0 ∧
    ∃ weights : List Int, weights.length = selected.length ∧ ∀ j, divisor * eliminationEntry current j =
      factor * eliminationEntry source j +
        relationDot weights (selected.map (fun row => eliminationEntry row j))

def HasEliminationSource (original selected : List (List Int)) (current : List Int) : Prop :=
  ∃ source ∈ original, HasEliminationSourceFrom selected source current

theorem hasEliminationSource_initial (original : List (List Int)) {row : List Int}
    (hr : row ∈ original) : HasEliminationSource original [] row := by
  refine ⟨row, hr, 1, 1, by decide, by decide, [], rfl, ?_⟩
  intro j
  simp [relationDot]

private theorem elim_mul_ne_zero {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  exact (Int.mul_eq_zero.mp h).elim ha hb

private theorem crossCoefficients_length_of_same (a b : Int) (xs ys : List Int)
    (hl : xs.length = ys.length) : (crossCoefficients a b xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at hl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have h : xs.length = ys.length := by simpa using hl
      simp [crossCoefficients, ih ys h]

/-- Transfer provenance through a normalized cross-product. The selected
rows grow by the original source of the pivot. -/
theorem HasEliminationSource.cross {original selected : List (List Int)}
    {row pivot pivotSource output : List Int}
    {lead other content : Int} (hl : lead ≠ 0) (hc : content ≠ 0)
    (hr : HasEliminationSource original selected row)
    (hp : HasEliminationSourceFrom selected pivotSource pivot)
    (hout : output.map (content * ·) = crossCoefficients lead other row pivot) :
    HasEliminationSource original (pivotSource :: selected) output := by
  obtain ⟨r, hr, dr, ar, hdr, har, wr, hwr, hrow⟩ := hr
  obtain ⟨dp, ap, hdp, _, wp, hwp, hpivot⟩ := hp
  let u := dp * lead
  let v := dr * other
  refine ⟨r, hr, (dp * dr) * content, u * ar,
    elim_mul_ne_zero (elim_mul_ne_zero hdp hdr) hc,
    elim_mul_ne_zero (elim_mul_ne_zero hdp hl) har,
    (-(v * ap)) :: crossCoefficients u v wr wp, ?_, ?_⟩
  · simp only [List.length_cons, crossCoefficients_length_of_same _ _ _ _ (hwr.trans hwp.symm), hwr]
  intro j
  have hentry : eliminationEntry (output.map (content * ·)) j =
      eliminationEntry (crossCoefficients lead other row pivot) j :=
    congrArg (fun xs => eliminationEntry xs j) hout
  rw [eliminationEntry_scale, eliminationEntry_cross] at hentry
  change (dp * dr * content) * eliminationEntry output j =
    (u * ar) * eliminationEntry r j +
      (-(v * ap) * eliminationEntry pivotSource j +
        relationDot (crossCoefficients u v wr wp) (selected.map (fun s => eliminationEntry s j)))
  rw [relationDot_cross]
  calc
    _ = (dp * dr) * (content * eliminationEntry output j) := Int.mul_assoc _ _ _
    _ = u * (dr * eliminationEntry row j) - v * (dp * eliminationEntry pivot j) := by
      rw [hentry, Int.mul_sub]
      dsimp [u, v]
      congr 1 <;> ac_rfl
    _ = _ := by
      rw [hrow, hpivot, Int.mul_add, Int.mul_add, Int.neg_mul, Int.mul_assoc u ar,
        Int.mul_assoc v ap]
      omega

private theorem restoreEliminationColumns_drop_zero (processed : Nat) (coeffs : List Int)
    (rhs : Int) :
    restoreEliminationColumns (processed + 1) (coeffs, rhs) =
      restoreEliminationColumns processed (0 :: coeffs, rhs) := by
  have h : List.replicate (processed + 1) (0 : Int) ++ coeffs =
      List.replicate processed 0 ++ 0 :: coeffs := by
    induction processed with
    | zero => rfl
    | succ n ih =>
      change 0 :: (List.replicate (n + 1) 0 ++ coeffs) =
        0 :: (List.replicate n 0 ++ 0 :: coeffs)
      rw [ih]
  exact congrArg (rhs :: ·) h

/-- One step of the executable list solver preserves the original-row
representation and decreases the common coefficient width. The optional
row is the original source of the pivot chosen at this step. -/
theorem eliminateRelationColumn_sources (original selected : List (List Int))
    (processed width : Nat) (rows : List RelationEquation)
    (hwidth : ∀ r ∈ rows, r.1.length = width + 1)
    (hrows : ∀ r ∈ rows, HasEliminationSource original selected (restoreEliminationColumns processed r)) :
    ∃ pivotSource : Option (List Int),
      (∀ source, pivotSource = some source → source ∈ original ∧
        ∃ pivot, (eliminateRelationColumn rows).1 = some pivot ∧ equationLead pivot ≠ 0 ∧
          HasEliminationSourceFrom selected source (restoreEliminationColumns processed pivot)) ∧
      (∀ r ∈ (eliminateRelationColumn rows).2, r.1.length = width ∧
        HasEliminationSource original (pivotSource.toList ++ selected)
          (restoreEliminationColumns (processed + 1) r)) := by
  cases hs : pickRelationPivot rows with
  | none =>
    refine ⟨none, by simp, ?_⟩
    intro r hr
    change r ∈ (eliminateRelationColumn rows).2 at hr
    rw [eliminateRelationColumn, hs] at hr
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hr
    have hz := pickRelationPivot_none hs row hrow
    have hw := hwidth row hrow
    have hsrc := hrows row hrow
    obtain ⟨coeffs, rhs⟩ := row
    cases coeffs with
    | nil => simp at hw
    | cons h cs =>
      change h = 0 at hz
      subst h
      have hl : cs.length = width := by simpa using hw
      refine ⟨hl, ?_⟩
      change HasEliminationSource original selected (restoreEliminationColumns (processed + 1) (cs, rhs))
      rw [restoreEliminationColumns_drop_zero]
      exact hsrc
  | some found =>
    obtain ⟨pivot, rest⟩ := found
    obtain ⟨hnz, _, hall⟩ := pickRelationPivot_some hs
    have hw := (hall (fun r => r.1.length = width + 1)).mp hwidth
    have hwRows := (hall (fun r => HasEliminationSource original selected
      (restoreEliminationColumns processed r))).mp hrows
    obtain ⟨pivotSource, horiginal, hp⟩ := hwRows.1
    refine ⟨some pivotSource, ?_, ?_⟩
    · intro s hs
      cases hs
      exact ⟨horiginal, pivot, by simp [eliminateRelationColumn, hs], hnz, hp⟩
    · intro r hr
      rw [eliminateRelationColumn, hs] at hr
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hr
      have rowWidth := hw.2 row hrow
      have pivotWidth := hw.1
      have hsrc := hwRows.2 row hrow
      obtain ⟨pivotCoeffs, pivotRhs⟩ := pivot
      obtain ⟨rowCoeffs, rowRhs⟩ := row
      cases pivotCoeffs with
      | nil => simp at pivotWidth
      | cons p ps =>
        cases rowCoeffs with
        | nil => simp at rowWidth
        | cons a as =>
          have hps : ps.length = width := by simpa using pivotWidth
          have has : as.length = width := by simpa using rowWidth
          refine ⟨?_, ?_⟩
          · rw [normalizeEquation_width]
            change (crossCoefficients p a as ps).length = width
            rw [crossCoefficients_length_of_same _ _ _ _ (has.trans hps.symm), has]
          · have hc : Int.ofNat (equationDivisor (crossEquation (p :: ps, pivotRhs) (a :: as, rowRhs))) ≠ 0 := by
              have hpos := equationDivisor_pos (crossEquation (p :: ps, pivotRhs) (a :: as, rowRhs))
              exact fun h => (Nat.ne_of_gt hpos) (Int.ofNat.inj h)
            exact HasEliminationSource.cross hnz hc hsrc hp
              (restoreEliminationColumns_cross processed p a pivotRhs rowRhs ps as)

private theorem forwardEliminate_sources_aux (original : List (List Int))
    (steps remaining processed : Nat) (rows : List RelationEquation) (selected : List (List Int))
    (hselected : ∀ source ∈ selected, source ∈ original)
    (hwidth : ∀ row ∈ rows, row.1.length = steps + remaining)
    (hrows : ∀ row ∈ rows, HasEliminationSource original selected (restoreEliminationColumns processed row)) :
    ∃ selected' : List (List Int), selected'.length ≤ steps + selected.length ∧
      (∀ source ∈ selected', source ∈ original) ∧
      (∀ row ∈ (forwardEliminate steps rows).2, row.1.length = remaining ∧
        HasEliminationSource original selected' (restoreEliminationColumns (processed + steps) row)) := by
  induction steps generalizing processed rows selected with
  | zero =>
    refine ⟨selected, by simp, hselected, ?_⟩
    intro row hr
    exact ⟨by simpa using hwidth row hr, hrows row hr⟩
  | succ steps ih =>
    let next := (eliminateRelationColumn rows).2
    have hw : ∀ row ∈ rows, row.1.length = steps + remaining + 1 := by
      intro row hr
      rw [hwidth row hr]
      omega
    obtain ⟨pivot, hpivot, hnext⟩ :=
      eliminateRelationColumn_sources original selected processed (steps + remaining) rows hw hrows
    let pivots := pivot.toList ++ selected
    have hpivots : ∀ source ∈ pivots, source ∈ original := by
      intro source hs
      rcases List.mem_append.mp hs with hel | htail
      · cases hp : pivot with
        | none => simp [hp] at hel
        | some row =>
          have hsr : source = row := by simpa [hp] using hel
          subst source
          exact (hpivot row hp).1
      · exact hselected source htail
    obtain ⟨out, hlen, horiginal, hout⟩ :=
      ih (processed + 1) next pivots hpivots (fun row hr => (hnext row hr).1)
        (fun row hr => (hnext row hr).2)
    have hpl : pivots.length ≤ selected.length + 1 := by
      cases hp : pivot <;> simp [pivots, hp] <;> omega
    refine ⟨out, by omega, horiginal, ?_⟩
    intro row hr
    have hh := hout row hr
    rw [show processed + (steps + 1) = processed + 1 + steps by omega]
    exact hh

/-- All remaining rows after an actual prefix of the list solver have
integer source representations using at most one original row per step. -/
theorem forwardEliminate_sources (steps remaining : Nat) (rows : List RelationEquation)
    (hwidth : ∀ row ∈ rows, row.1.length = steps + remaining) :
    ∃ selected : List (List Int), selected.length ≤ steps ∧
      (∀ source ∈ selected, source ∈ rows.map augmentedCoefficients) ∧
      (∀ row ∈ (forwardEliminate steps rows).2, row.1.length = remaining ∧
        HasEliminationSource (rows.map augmentedCoefficients) selected (restoreEliminationColumns steps row)) := by
  have hstart : ∀ row ∈ rows,
      HasEliminationSource (rows.map augmentedCoefficients) [] (restoreEliminationColumns 0 row) := by
    intro row hr
    exact hasEliminationSource_initial _ (List.mem_map.mpr ⟨row, hr, rfl⟩)
  simpa only [List.length_nil, Nat.add_zero, Nat.zero_add] using
    forwardEliminate_sources_aux (rows.map augmentedCoefficients) steps remaining 0 rows []
      (by simp) hwidth hstart

/-- A stored pivot was present in the active rows immediately before its
column was processed. -/
theorem forwardEliminate_pivot_mem_prefix {steps : Nat} {rows : List RelationEquation}
    {pivot : RelationEquation} (hp : some pivot ∈ (forwardEliminate steps rows).1) :
    ∃ k < steps, pivot ∈ (forwardEliminate k rows).2 := by
  induction steps generalizing rows with
  | zero => cases hp
  | succ steps ih =>
    change some pivot ∈ (eliminateRelationColumn rows).1 :: _ at hp
    rcases List.mem_cons.mp hp with hh | ht
    · refine ⟨0, Nat.zero_lt_succ _, ?_⟩
      change pivot ∈ rows
      cases hs : pickRelationPivot rows with
      | none => simp [eliminateRelationColumn, hs] at hh
      | some found =>
        obtain ⟨row, rest⟩ := found
        have he : pivot = row := by simpa [eliminateRelationColumn, hs] using hh
        subst pivot
        exact (((pickRelationPivot_some hs).2.2 fun r => r ∈ rows).mp fun _ hm => hm).1
    · obtain ⟨k, hk, hm⟩ := ih ht
      exact ⟨k + 1, Nat.succ_lt_succ hk, hm⟩

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

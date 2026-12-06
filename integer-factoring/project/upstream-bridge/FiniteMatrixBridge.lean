/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateAffineWitness
import IntegerFactoring.SquareRelationSolver
import MarkingBridge

namespace IntegerFactoring

open Cogentic
open scoped BigOperators Matrix

private def alignedEquation (rel : Marking.Relations) {width : Nat}
    (hwidth : width = rel.marks.length) (i : Fin (rel.rows.length + 1)) : RelationEquation :=
  (List.ofFn (fun j : Fin width => rel.matrix i (Fin.cast hwidth j)), rel.rhs i)

private def markedIncidenceEquation (target : Nat) (marks : List RelationColumn)
    (side : Bool) (key : IncidenceKey) : RelationEquation :=
  incidenceEquation key (if side then 0 else if key.1 = target then 1 else 0)
    (marks.map fun c => if side then c.2.2 else c.2.1)

private theorem mem_markedIncidence_equations {target : Nat} {marks : List RelationColumn}
    {left right : List IncidenceKey} {row : RelationEquation} :
    row ∈ finiteRelationEquations marks (left.map fun key => (key, if key.1 = target then 1 else 0))
      (right.map fun key => (key, 0)) ↔
        ∃ side : Bool, ∃ key ∈ (if side then right else left),
          row = markedIncidenceEquation target marks side key := by
  unfold finiteRelationEquations
  constructor
  · intro h
    rcases List.mem_append.mp h with hl | hr
    · obtain ⟨tag, htag, he⟩ := List.mem_map.mp hl
      obtain ⟨key, hkey, rfl⟩ := List.mem_map.mp htag
      exact ⟨false, key, hkey, he.symm⟩
    · obtain ⟨tag, htag, he⟩ := List.mem_map.mp hr
      obtain ⟨key, hkey, rfl⟩ := List.mem_map.mp htag
      exact ⟨true, key, hkey, he.symm⟩
  · rintro ⟨side, key, hkey, rfl⟩
    cases side
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr
        ⟨_, List.mem_map.mpr ⟨key, hkey, rfl⟩, rfl⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
        ⟨_, List.mem_map.mpr ⟨key, hkey, rfl⟩, rfl⟩))

private theorem alignedEquation_zero {rel : Marking.Relations} {width : Nat}
    (hwidth : width = rel.marks.length) :
    alignedEquation rel hwidth 0 = (List.replicate width 1, 0) := by
  simp [alignedEquation, Marking.Relations.matrix, Marking.Relations.rhs, List.ofFn_const]

private theorem alignedEquation_succ {n sieve : Nat} {s : Marking.Input} {rel : Marking.Relations}
    {bases : List Nat} {marks : List RelationColumn}
    (hb : bases.Nodup) (hp : ∀ q ∈ bases, q.Prime) (hbase : ∀ q, q ∈ s.base ↔ q ∈ bases)
    (hm : marks = candidateRelationColumns n sieve (s.first, s.second) bases)
    (hpos : marks.map Prod.fst = rel.marks.map Int.ofNat) (hwidth : marks.length = rel.marks.length)
    (hrows : rel.rows = s.clean) (i : Fin rel.rows.length) :
    let row := rel.rows[i]
    markedIncidenceEquation rel.target marks row.second (row.q, Int.ofNat row.r) =
      alignedEquation rel hwidth i.succ := by
  let row := rel.rows[i]
  have hr : row ∈ s.clean := by
    rw [← hrows]
    exact List.getElem_mem i.isLt
  have hposition (j : Fin marks.length) :
      marks[j].1 = Int.ofNat (rel.marks[Fin.cast hwidth j]) := by
    have he := congrArg (fun l : List Int => l[j.val]?) hpos
    simp only [List.getElem?_map, List.getElem?_eq_getElem j.isLt,
      List.getElem?_eq_getElem (Fin.cast hwidth j).isLt, Option.map_some, Option.some.injEq] at he
    have hj : j.val < rel.marks.length := hwidth ▸ j.isLt
    rw [List.getElem?_eq_getElem hj] at he
    exact Option.some.inj he
  apply Prod.ext
  · apply List.ext_getElem (by simp [markedIncidenceEquation, alignedEquation, incidenceEquation])
    intro j hj₁ _
    have hj : j < marks.length := by simpa [markedIncidenceEquation, incidenceEquation] using hj₁
    let k : Fin marks.length := ⟨j, hj⟩
    have hc : marks[k] ∈ candidateRelationColumns n sieve (s.first, s.second) bases := by
      rw [← hm]
      exact List.getElem_mem k.isLt
    have he := upstreamIncidenceEntry_eq hb hp hbase hc (hposition k) hr
    change _ = _
    simp only [markedIncidenceEquation, incidenceEquation, alignedEquation, List.getElem_map,
      List.getElem_ofFn, Marking.Relations.matrix, Fin.cases_succ, List.get_eq_getElem]
    change (if incidenceEntry (if row.second then marks[k].2.2 else marks[k].2.1)
      (row.q, Int.ofNat row.r) then (1 : Int) else 0) =
      (if rel.marks[Fin.cast hwidth k] % row.q = row.r then 1 else 0)
    by_cases hs : rel.marks[Fin.cast hwidth k] % row.q = row.r
    · rw [if_pos (he.mpr hs), if_pos hs]
    · rw [if_neg (fun ht => hs (he.mp ht)), if_neg hs]
  · change (if row.second then (0 : Int) else if row.q = rel.target then 1 else 0) = rel.rhs i.succ
    simp only [Marking.Relations.rhs, Fin.cases_succ, List.get_eq_getElem]
    change _ = if !row.second && row.q == rel.target then (1 : Int) else 0
    cases row.second <;> by_cases he : row.q = rel.target <;> simp [he]

/-- Compare the exact finite systems by equation membership. Row order and
repeated equal equations have no effect on either solution set. -/
theorem upstreamMarkedEquations_iff {n target : Nat} {s : Marking.Input} {rel : Marking.Relations}
    {marks : List RelationColumn} {rows : List RelationEquation}
    (hm : candidateMarkedRows n target (s.first, s.second) = some (marks, rows))
    (ht : target = rel.target) (hr : rel.rows = s.clean)
    (hpos : marks.map Prod.fst = rel.marks.map Int.ofNat) (hw : marks.length = rel.marks.length)
    (hbase : ∀ q, q ∈ s.base ↔ q ∈ candidateFactorBase n (candidateSieveModulus n (s.first, s.second)))
    (row : RelationEquation) :
    row ∈ rows ↔ ∃ i, row = alignedEquation rel hw i := by
  let sieve := candidateSieveModulus n (s.first, s.second)
  let bases := candidateFactorBase n sieve
  obtain ⟨hmarks, hrows⟩ := candidateMarkedRows_data hm
  have hb : bases.Nodup := candidateFactorBase_nodup n sieve
  have hp (q : Nat) (hq : q ∈ bases) : q.Prime := (mem_candidateFactorBase.mp hq).1.2
  rw [hrows, List.mem_cons, mem_markedIncidence_equations]
  constructor
  · rintro (rfl | ⟨side, key, hk, rfl⟩)
    · exact ⟨0, (alignedEquation_zero hw).symm⟩
    · have hk' : ∃ r : Nat, key.2 = Int.ofNat r := by
        cases side
        · exact cleanIncidenceKeys_exists_residue hk
        · exact cleanIncidenceKeys_exists_residue hk
      obtain ⟨r, hq⟩ := hk'
      have hkey : key = (key.1, Int.ofNat r) := Prod.ext rfl hq
      rw [hkey] at hk ⊢
      have hmem := (upstreamCleanRow_iff hbase side key.1 r).mpr hk
      rw [← hr] at hmem
      obtain ⟨j, hj, hej⟩ := List.getElem_of_mem hmem
      refine ⟨(⟨j, hj⟩ : Fin rel.rows.length).succ, ?_⟩
      have he := alignedEquation_succ hb hp hbase hmarks hpos hw hr (⟨j, hj⟩ : Fin rel.rows.length)
      dsimp only at he
      have hrow : rel.rows[(⟨j, hj⟩ : Fin rel.rows.length)] = _ := hej
      rw [hrow] at he
      simpa only [ht] using he
  · rintro ⟨i, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Or.inl (alignedEquation_zero hw)
    · let r := rel.rows[j]
      have hmem : r ∈ s.clean := by rw [← hr]; exact List.getElem_mem j.isLt
      have hk := (upstreamCleanRow_iff hbase r.second r.q r.r).mp hmem
      refine Or.inr ⟨r.second, (r.q, Int.ofNat r.r), hk, ?_⟩
      simpa only [ht] using (alignedEquation_succ hb hp hbase hmarks hpos hw hr j).symm

theorem upstreamFiniteWitness_to_local {n target : Nat} {s : Marking.Input} {rel : Marking.Relations}
    {marks : List RelationColumn} {rows : List RelationEquation}
    (hm : candidateMarkedRows n target (s.first, s.second) = some (marks, rows))
    (ht : target = rel.target) (hr : rel.rows = s.clean)
    (hpos : marks.map Prod.fst = rel.marks.map Int.ofNat) (hw : marks.length = rel.marks.length)
    (hbase : ∀ q, q ∈ s.base ↔ q ∈ candidateFactorBase n (candidateSieveModulus n (s.first, s.second)))
    (x : Fin rel.marks.length → ℚ)
    (hx : ∀ i, ∑ j, (rel.matrix i j : ℚ) * x j = -(rel.rhs i : ℚ)) :
    ∃ family, candidateFiniteFamily n target (s.first, s.second) = some (marks, family) := by
  let e : Fin marks.length ≃ Fin rel.marks.length := finCongr hw
  apply candidateFiniteFamily_of_negative_rhs_solution hm (List.ofFn (x ∘ e)) List.length_ofFn
  intro row hrow
  obtain ⟨i, rfl⟩ := (upstreamMarkedEquations_iff hm ht hr hpos hw hbase row).mp hrow
  change rationalRelationDot (List.ofFn (fun j : Fin marks.length => rel.matrix i (e j)))
    (List.ofFn (x ∘ e)) = -(rel.rhs i : ℚ)
  rw [rationalRelationDot_ofFn]
  exact (e.sum_comp fun j => (rel.matrix i j : ℚ) * x j).trans (hx i)

theorem upstreamScaledRows_iff_local {n target : Nat} {s : Marking.Input} {rel : Marking.Relations}
    {marks : List RelationColumn} {rows : List RelationEquation}
    (hm : candidateMarkedRows n target (s.first, s.second) = some (marks, rows))
    (ht : target = rel.target) (hr : rel.rows = s.clean)
    (hpos : marks.map Prod.fst = rel.marks.map Int.ofNat) (hw : marks.length = rel.marks.length)
    (hbase : ∀ q, q ∈ s.base ↔ q ∈ candidateFactorBase n (candidateSieveModulus n (s.first, s.second)))
    (z : Fin rel.marks.length → Int) (scale : Int) :
    (∀ i, (∑ j, rel.matrix i j * z j) = rel.rhs i * scale) ↔
      satisfiesEquations rows (List.ofFn (z ∘ (finCongr hw))) scale := by
  let e : Fin marks.length ≃ Fin rel.marks.length := finCongr hw
  have hd (i : Fin (rel.rows.length + 1)) :
      equationDefect (alignedEquation rel hw i) (List.ofFn (z ∘ e)) scale =
        (∑ j, rel.matrix i j * z j) - rel.rhs i * scale := by
    simp only [equationDefect, alignedEquation, relationDot_ofFn]
    exact congrArg (fun v => v - rel.rhs i * scale) (e.sum_comp fun j => rel.matrix i j * z j)
  have he (row : RelationEquation) := upstreamMarkedEquations_iff hm ht hr hpos hw hbase row
  constructor
  · intro h row hm
    obtain ⟨i, rfl⟩ := (he row).mp hm
    exact (hd i).trans (Int.sub_eq_zero.mpr (h i))
  · intro h i
    apply Int.sub_eq_zero.mp
    rw [← hd i]
    exact h _ ((he _).mpr ⟨i, rfl⟩)

theorem upstreamKernel_to_local {n target : Nat} {s : Marking.Input} {rel : Marking.Relations}
    {marks : List RelationColumn} {rows : List RelationEquation}
    (hm : candidateMarkedRows n target (s.first, s.second) = some (marks, rows))
    (ht : target = rel.target) (hr : rel.rows = s.clean)
    (hpos : marks.map Prod.fst = rel.marks.map Int.ofNat) (hw : marks.length = rel.marks.length)
    (hbase : ∀ q, q ∈ s.base ↔ q ∈ candidateFactorBase n (candidateSieveModulus n (s.first, s.second)))
    (z : Fin rel.marks.length → Int) :
    (∀ i, ∑ j, rel.matrix i j * z j = 0) ↔
      satisfiesEquations rows (List.ofFn (z ∘ (finCongr hw))) 0 := by
  simpa only [Int.mul_zero] using upstreamScaledRows_iff_local hm ht hr hpos hw hbase z 0

theorem upstreamObservationSpan_to_local {n target dimension : Nat} {s : Marking.Input}
    {rel : Marking.Relations} {marks : List RelationColumn} {rows : List RelationEquation}
    (hm : candidateMarkedRows n target (s.first, s.second) = some (marks, rows))
    (ht : target = rel.target) (hr : rel.rows = s.clean)
    (hpos : marks.map Prod.fst = rel.marks.map Int.ofNat) (hw : marks.length = rel.marks.length)
    (hbase : ∀ q, q ∈ s.base ↔ q ∈ candidateFactorBase n (candidateSieveModulus n (s.first, s.second)))
    (M : Matrix (Fin dimension) (Fin rel.marks.length) ℝ)
    (hspan : Submodule.span ℝ {y | ∃ z : Fin rel.marks.length → Int,
      (∀ i, ∑ j, rel.matrix i j * z j = 0) ∧ y = M *ᵥ (fun j => (z j : ℝ))} = ⊤) :
    let obs (i : Fin dimension) := List.ofFn (fun j : Fin marks.length => M i (Fin.cast hw j))
    Submodule.span ℝ {y | ∃ z : List Int, z.length = marks.length ∧ satisfiesEquations rows z 0 ∧
      y = fun i => realObservationDot z (obs i)} = ⊤ := by
  let e : Fin marks.length ≃ Fin rel.marks.length := finCongr hw
  let obs (i : Fin dimension) := List.ofFn (fun j : Fin marks.length => M i (e j))
  change Submodule.span ℝ {y | ∃ z : List Int, z.length = marks.length ∧ satisfiesEquations rows z 0 ∧
    y = fun i => realObservationDot z (obs i)} = ⊤
  rw [← top_le_iff, ← hspan]
  apply Submodule.span_le.mpr
  rintro y ⟨z, hz, rfl⟩
  apply Submodule.subset_span
  refine ⟨List.ofFn (z ∘ e), List.length_ofFn,
    (upstreamKernel_to_local hm ht hr hpos hw hbase z).mp hz, ?_⟩
  funext i
  change ∑ j, M i j * (z j : ℝ) =
    realObservationDot (List.ofFn (z ∘ e)) (List.ofFn (fun j : Fin marks.length => M i (e j)))
  rw [realObservationDot_ofFn]
  simpa only [Function.comp_apply, mul_comm] using (e.sum_comp fun j => M i j * (z j : ℝ)).symm

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateMarkCorrespondence
import Cogentic.Marking
import Mathlib.Data.List.Sort
import Mathlib.Data.ZMod.Basic

namespace IntegerFactoring

open Cogentic

private theorem upstreamHorner_pair_cast {R : Type*} [CommRing R] (x : Int) (cs : List Int) :
    Marking.horner (x : R) cs =
      (((polynomialValueDerivative x cs).1 : R), ((polynomialValueDerivative x cs).2 : R)) := by
  induction cs with
  | nil => simp [Marking.horner, polynomialValueDerivative]
  | cons c cs ih =>
    simp only [Marking.horner, ih, polynomialValueDerivative, List.foldr_cons, valueDerivativeStep,
      Int.cast_add, Int.cast_mul]

private theorem upstreamNorm_eq (cs : List Int) (a : Nat) :
    Marking.value cs a = (polynomialValue (Int.ofNat a) cs).natAbs := by
  have h := congrArg Prod.fst (upstreamHorner_pair_cast (R := Int) (Int.ofNat a) cs)
  simpa only [Marking.value, Int.cast_id, Int.ofNat_eq_natCast, polynomialValueDerivative_value] using congrArg Int.natAbs h

private theorem upstreamBadAt_iff {s : Marking.Input} {q : Nat} (hb : q ∈ s.base)
    (hq : 0 < q) (a : Nat) (side : Bool) :
    Marking.Row.mk side q (a % q) ∈ s.badRows ↔
      q ∣ (polynomialValue (Int.ofNat a) (s.coeffs side)).natAbs ∧
        (q ∣ (polynomialValue (Int.ofNat a) (derivativeCoefficients (s.coeffs side))).natAbs ∨
          q ∣ (polynomialValue (Int.ofNat a) (s.coeffs (!side))).natAbs) := by
  let row : Marking.Row := ⟨side, q, a % q⟩
  have hroot (cs : List Int) : row.isRoot cs = true ↔
      q ∣ (polynomialValue (Int.ofNat a) cs).natAbs := by
    change decide ((Marking.horner (((a % q : Nat) : ZMod q)) cs).1 = 0) = true ↔ _
    rw [decide_eq_true_eq, ZMod.natCast_mod]
    have he : (a : ZMod q) = (Int.ofNat a : ZMod q) := by simp
    rw [he, upstreamHorner_pair_cast, polynomialValueDerivative_value,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
  have hderivative : (Marking.horner (row.r : ZMod q) (s.coeffs side)).2 = 0 ↔
      q ∣ (polynomialValue (Int.ofNat a) (derivativeCoefficients (s.coeffs side))).natAbs := by
    change (Marking.horner (((a % q : Nat) : ZMod q)) (s.coeffs side)).2 = 0 ↔ _
    rw [ZMod.natCast_mod]
    have he : (a : ZMod q) = (Int.ofNat a : ZMod q) := by simp
    rw [he, upstreamHorner_pair_cast, polynomialValueDerivative_derivative,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
  have hmem : row ∈ s.rows ↔ row.isRoot (s.coeffs side) = true := by
    rw [Marking.mem_rows]
    have he := congrArg Prod.fst (Marking.horner_correct (row.r : ZMod q) (s.coeffs side))
    change q ∈ s.base ∧ a % q < q ∧ _ ↔ _
    simp only [hb, Nat.mod_lt a hq, true_and]
    dsimp only [Prod.fst] at he
    rw [← he]
    simp only [Marking.Row.isRoot, decide_eq_true_eq, row]
  change row ∈ s.badRows ↔ _
  rw [Marking.Input.badRows, List.mem_filter, hmem, hroot, Marking.Row.bad, Bool.or_eq_true, decide_eq_true_eq]
  exact and_congr Iff.rfl (or_congr hderivative (hroot _))

private theorem upstreamRetainedNorms_iff {s : Marking.Input} {a : Nat} {bases : List Nat}
    (hbase : ∀ q, q ∈ s.base ↔ q ∈ bases) :
    let x := Int.ofNat a
    let fields := (s.first, s.second)
    candidateMarkNormSpec fields bases x ∧ candidateMarkNormSpec fields.swap bases x ↔
      Marking.SquarefreeSmooth s.base (Marking.value s.first a) ∧
      Marking.SquarefreeSmooth s.base (Marking.value s.second a) ∧
        ∀ row ∈ s.badRows, a % row.q ≠ row.r := by
  dsimp only
  simp only [upstreamNorm_eq]
  constructor
  · rintro ⟨⟨hsl, hl⟩, ⟨hsr, hr⟩⟩
    refine ⟨⟨hsl.ne_zero, hsl, fun q hp hq => (hbase q).mpr (hl q hp hq).1⟩,
      ⟨hsr.ne_zero, hsr, fun q hp hq => (hbase q).mpr (hr q hp hq).1⟩, ?_⟩
    rintro ⟨side, q, r⟩ hm he
    change a % q = r at he
    subst r
    have hrow := (List.mem_filter.mp hm).1
    have hq := (Marking.mem_rows.mp hrow).1
    have hp := (Marking.mem_base.mp hq).2.1
    have hv := (upstreamBadAt_iff hq hp.pos a side).mp hm
    cases side with
    | false =>
      obtain ⟨hv, hn⟩ := hv
      have hc := (cleanIncidenceKeys_canonicalResidue_iff hp.pos).mp (hl q hp hv).2
      exact hn.elim hc.2.2.1 hc.2.2.2
    | true =>
      obtain ⟨hv, hn⟩ := hv
      have hc := (cleanIncidenceKeys_canonicalResidue_iff hp.pos).mp (hr q hp hv).2
      exact hn.elim hc.2.2.1 hc.2.2.2
  · rintro ⟨⟨_, hsl, hl⟩, ⟨_, hsr, hr⟩, hbad⟩
    have hside (side : Bool) (q : Nat) (hp : q.Prime)
        (hq : q ∈ s.base) (hv : q ∣ (polynomialValue (Int.ofNat a) (s.coeffs side)).natAbs) :
        ¬ q ∣ (polynomialValue (Int.ofNat a) (derivativeCoefficients (s.coeffs side))).natAbs ∧
        ¬ q ∣ (polynomialValue (Int.ofNat a) (s.coeffs (!side))).natAbs := by
      constructor
      · intro hm
        exact hbad _ ((upstreamBadAt_iff hq hp.pos a side).mpr ⟨hv, Or.inl hm⟩) rfl
      · intro hm
        exact hbad _ ((upstreamBadAt_iff hq hp.pos a side).mpr ⟨hv, Or.inr hm⟩) rfl
    refine ⟨⟨hsl, fun q hp hv => ?_⟩, ⟨hsr, fun q hp hv => ?_⟩⟩
    · have hq := hl q hp hv
      have hb := (hbase q).mp hq
      exact ⟨hb, (cleanIncidenceKeys_canonicalResidue_iff hp.pos).mpr
        ⟨hb, hv, hside false q hp hq hv⟩⟩
    · have hq := hr q hp hv
      have hb := (hbase q).mp hq
      exact ⟨hb, (cleanIncidenceKeys_canonicalResidue_iff hp.pos).mpr
        ⟨hb, hv, hside true q hp hq hv⟩⟩

/-- The local solver retains the same marks in the same order as stage one. -/
theorem upstreamRetainedPositions_eq {n sieve : Nat} {s : Marking.Input} {rel : Marking.Relations}
    {bases : List Nat} (hb : bases.Nodup) (hp : ∀ q ∈ bases, q.Prime)
    (hbase : ∀ q, q ∈ s.base ↔ q ∈ bases)
    (hpoints : ∀ a, a ∈ s.eligibleMarks ↔ a ∈ candidateMarkPoints n sieve)
    (hcap : s.L₀ = factoringLog n) (hstage : Marking.stageOne s = some rel) :
    (candidateRelationColumns n sieve (s.first, s.second) bases).map Prod.fst = rel.marks.map Int.ofNat := by
  have hmarkForm : rel.marks = s.eligibleMarks.filter (Marking.survives s s.badRows) := by
    unfold Marking.stageOne at hstage
    dsimp only at hstage
    split at hstage <;> cases hstage
    rfl
  have hordered : rel.marks.Pairwise (· < ·) := by
    rw [hmarkForm]
    apply List.Pairwise.filter
    unfold Marking.Input.eligibleMarks
    exact ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  have hsorted : (rel.marks.map Int.ofNat).Pairwise (· < ·) :=
    List.pairwise_map.mpr (hordered.imp (fun h => Int.ofNat_lt.mpr h))
  apply List.Pairwise.eq_of_mem_iff (candidateRelationColumns_positions_sorted ..) hsorted
  have hmem (a : Nat) : Int.ofNat a ∈ (candidateRelationColumns n sieve (s.first, s.second) bases).map Prod.fst ↔
      a ∈ rel.marks := by
    have positions := candidateRelationColumns_positions_iff (n := n) (sieve := sieve) (a := a)
      (fields := (s.first, s.second)) hb hp
    dsimp only at positions
    rw [positions, Marking.retained_iff hstage a, hpoints a, hcap]
    have he := upstreamRetainedNorms_iff (a := a) hbase
    simp only [upstreamNorm_eq] at he ⊢
    constructor
    · rintro ⟨ha, hl, hr, hz⟩
      obtain ⟨hl', hr', hbad⟩ := he.mp ⟨hl, hr⟩
      exact ⟨ha, hl', hr', hz, hbad⟩
    · rintro ⟨ha, hl, hr, hz, hbad⟩
      obtain ⟨hl', hr'⟩ := he.mpr ⟨hl, hr, hbad⟩
      exact ⟨ha, hl', hr', hz⟩
  intro x
  constructor
  · intro hx
    obtain ⟨⟨a, l, r⟩, hc, rfl⟩ := List.mem_map.mp hx
    unfold candidateRelationColumns binaryRelationColumns at hc
    have hm := (mem_collectRelationColumns.mp (List.mem_filter.mp hc).1).1
    obtain ⟨b, hb', he⟩ := List.mem_map.mp hm
    have hb'' : Int.ofNat b ∈ (candidateRelationColumns n sieve (s.first, s.second) bases).map Prod.fst := by
      rw [he]
      exact hx
    exact List.mem_map.mpr ⟨b, (hmem b).mp hb'', he⟩
  · intro hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact (hmem a).mpr ha

/-- A row is clean on a given side precisely when its local label is retained. -/
theorem upstreamCleanRow_iff {s : Marking.Input} {bases : List Nat}
    (hbase : ∀ q, q ∈ s.base ↔ q ∈ bases) (side : Bool) (q r : Nat) :
    Marking.Row.mk side q r ∈ s.clean ↔
      (q, Int.ofNat r) ∈ (if side then cleanIncidenceKeys (s.second, s.first) bases
        else cleanIncidenceKeys (s.first, s.second) bases) := by
  let row : Marking.Row := ⟨side, q, r⟩
  let fields := (s.coeffs side, s.coeffs (!side))
  have hkeys : (if side then cleanIncidenceKeys (s.second, s.first) bases
      else cleanIncidenceKeys (s.first, s.second) bases) = cleanIncidenceKeys fields bases := by
    cases side <;> rfl
  rw [hkeys]
  by_cases hq : q ∈ s.base
  · by_cases hr : r < q
    · have hp := (Marking.mem_base.mp hq).2.1
      have hbad := upstreamBadAt_iff hq hp.pos r side
      rw [Nat.mod_eq_of_lt hr] at hbad
      have hmod : Int.ofNat r % Int.ofNat q = Int.ofNat r := by
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, ← Int.natCast_emod, Nat.mod_eq_of_lt hr]
      have hlocal := cleanIncidenceKeys_canonicalResidue_iff (fields := fields) (bases := bases)
        (x := Int.ofNat r) hp.pos
      rw [hmod] at hlocal
      have hrow : row ∈ s.rows ↔ q ∣ (polynomialValue (Int.ofNat r) fields.1).natAbs := by
        rw [Marking.mem_rows]
        have he := congrArg Prod.fst (Marking.horner_correct (r : ZMod q) fields.1)
        change q ∈ s.base ∧ r < q ∧ _ ↔ _
        dsimp only [Prod.fst] at he
        rw [← he]
        have hcast : (r : ZMod q) = (Int.ofNat r : ZMod q) := by simp
        rw [hcast, upstreamHorner_pair_cast, polynomialValueDerivative_value,
          ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
        simp only [hq, hr, true_and]
      have hclean : row ∈ s.clean ↔ row ∈ s.rows ∧ row ∉ s.badRows := by
        unfold Marking.Input.clean Marking.Input.badRows
        cases h : row.bad s <;> simp [List.mem_filter, h]
      change row ∈ s.clean ↔ _
      rw [hclean, hrow, hbad, hlocal]
      simp only [fields, (hbase q).mp hq, true_and]
      tauto
    · constructor
      · intro hm
        exact False.elim (hr (Marking.mem_rows.mp (List.mem_filter.mp hm).1).2.1)
      · intro hm
        exact False.elim (hr (mem_cleanIncidenceKeys.mp hm).2.1)
  · constructor
    · intro hm
      exact False.elim (hq (Marking.mem_rows.mp (List.mem_filter.mp hm).1).1)
    · intro hm
      exact False.elim (hq ((hbase q).mpr (mem_cleanIncidenceKeys.mp hm).1))

theorem upstreamIncidenceEntry_eq {n sieve a : Nat} {s : Marking.Input}
    {bases : List Nat} {column : RelationColumn} {row : Marking.Row}
    (hb : bases.Nodup) (hp : ∀ q ∈ bases, q.Prime) (hbase : ∀ q, q ∈ s.base ↔ q ∈ bases)
    (hcol : column ∈ candidateRelationColumns n sieve (s.first, s.second) bases)
    (hmark : column.1 = Int.ofNat a) (hrow : row ∈ s.clean) :
    (incidenceEntry (if row.second then column.2.2 else column.2.1) (row.q, Int.ofNat row.r) = true) ↔
      a % row.q = row.r := by
  rcases row with ⟨side, q, r⟩
  have hk := (upstreamCleanRow_iff hbase side q r).mp hrow
  have he := candidateRelationColumn_matches_clean_rows hb hp hcol
  have hres : column.1 % Int.ofNat q = Int.ofNat r ↔ a % q = r := by
    simp only [hmark, Int.ofNat_eq_natCast, ← Int.natCast_emod, Int.natCast_inj]

  cases side
  · exact (he.1 q r hk).trans hres
  · exact (he.2 q r hk).trans hres

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

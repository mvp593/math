/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.MarkEvaluation

namespace IntegerFactoring

abbrev IncidenceKey := Nat × Int

abbrev RelationColumn := Int × List IncidenceKey × List IncidenceKey

/-- Compute a signed remainder using a natural-number division. -/
def markResidue (x : Int) (p : Nat) : Int :=
  if p = 0 then x else
    let r := x.natAbs % p
    if x < 0 then
      if r = 0 then 0 else Int.ofNat p - Int.ofNat r
    else Int.ofNat r

theorem markResidue_eq_emod (x : Int) (p : Nat) : markResidue x p = x % Int.ofNat p := by
  unfold markResidue
  by_cases hp : p = 0
  · subst p
    simp
  rw [if_neg hp]
  dsimp only
  have hc : Int.ofNat (x.natAbs % p) = Int.ofNat x.natAbs % Int.ofNat p :=
    Int.natCast_emod x.natAbs p
  by_cases hx : x < 0
  · rw [if_pos hx]
    have hsign : x = -Int.ofNat x.natAbs := by
      cases x with
      | ofNat n => exact (Int.not_lt.mpr (Int.ofNat_nonneg n) hx).elim
      | negSucc n => rfl
    have he : x % Int.ofNat p =
        (Int.ofNat p - Int.ofNat (x.natAbs % p)) % Int.ofNat p := by
      calc
        _ = (-Int.ofNat x.natAbs) % Int.ofNat p := congrArg (fun z : Int => z % Int.ofNat p) hsign
        _ = (Int.ofNat p - Int.ofNat x.natAbs) % Int.ofNat p := Int.neg_emod_eq_sub_emod
        _ = _ := by
          rw [Int.sub_emod (Int.ofNat p) (Int.ofNat x.natAbs),
            Int.sub_emod (Int.ofNat p) (Int.ofNat (x.natAbs % p)), hc, Int.emod_emod]
    rw [he]
    split
    · rename_i hzero
      simp [hzero, Int.emod_self]
    · rename_i hnonzero
      have hr := Nat.mod_lt x.natAbs (Nat.pos_of_ne_zero hp)
      have hle : (0 : Int) ≤ Int.ofNat p - Int.ofNat (x.natAbs % p) := by
        change (0 : Int) ≤ (p : Int) - ((x.natAbs % p : Nat) : Int)
        omega
      have hlt : Int.ofNat p - Int.ofNat (x.natAbs % p) < Int.ofNat p := by
        change (p : Int) - ((x.natAbs % p : Nat) : Int) < (p : Int)
        omega
      exact (Int.emod_eq_of_lt hle hlt).symm
  · have hn : Int.ofNat x.natAbs = x := Int.natAbs_of_nonneg (Int.not_lt.mp hx)
    rw [if_neg hx, hc, hn]

/-- A nonzero valuation at a simple root identifies the row by the prime and
the mark reduced modulo that prime. Each field has its own row namespace. -/
def incidenceSupport (x : Int) (row : List (Nat × Nat)) : List IncidenceKey :=
  row.filterMap fun e => if e.2 = 1 then some (e.1, markResidue x e.1) else none

theorem mem_incidenceSupport {x : Int} {row : List (Nat × Nat)} {p : Nat} {r : Int} :
    (p, r) ∈ incidenceSupport x row ↔ (p, 1) ∈ row ∧ x % Int.ofNat p = r := by
  rw [incidenceSupport, List.mem_filterMap]
  constructor
  · rintro ⟨⟨q, k⟩, hmem, hk⟩
    by_cases h : k = 1
    · have he : q = p ∧ x % Int.ofNat q = r := by simpa [h, markResidue_eq_emod] using hk
      obtain ⟨rfl, hr⟩ := he
      exact ⟨h ▸ hmem, hr⟩
    · simp [h] at hk
  · rintro ⟨hmem, rfl⟩
    exact ⟨(p, 1), hmem, by simp [markResidue_eq_emod]⟩

theorem dvd_markDifference_of_same_key {x y : Int} {left right : List (Nat × Nat)}
    {p : Nat} {r : Int} (hx : (p, r) ∈ incidenceSupport x left)
    (hy : (p, r) ∈ incidenceSupport y right) : p ∣ (x - y).natAbs := by
  have h := (mem_incidenceSupport.mp hx).2.trans (mem_incidenceSupport.mp hy).2.symm
  have hd : Int.ofNat p ∣ x - y := Int.dvd_iff_emod_eq_zero.mpr
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
  exact Int.natAbs_dvd_natAbs.mpr hd

/-- Multiplying the active prime labels recovers the value represented by
an incidence column. Zero multiplicities contribute no entries. -/
theorem incidenceSupport_product (x : Int) (row : List (Nat × Nat))
    (hs : row.all (fun e => decide (e.2 ≤ 1)) = true) :
    (incidenceSupport x row).foldr (fun key n => key.1 * n) 1 = factorProduct row := by
  induction row with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨p, k⟩ := e
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
    specialize ih hs.2
    obtain hk | hk : k = 0 ∨ k = 1 := by omega
    · simp [incidenceSupport, List.filterMap_cons, factorProduct, hk] at ih ⊢
      exact ih
    · simp [incidenceSupport, List.filterMap_cons, factorProduct, hk] at ih ⊢
      rw [ih]

def relationColumn (x : Int) (mark : Option PairedRows) : Option RelationColumn :=
  mark.map fun rows => (x, incidenceSupport x rows.1, incidenceSupport x rows.2)

/-- Keep the order of the supplied marking points and skip rejected marks. -/
def collectRelationColumns (points : List Int) (visit : Int → Option PairedRows) :
    List RelationColumn :=
  points.filterMap fun x => relationColumn x (visit x)

abbrev MarkingParameters := List Int × List Int × List Nat × List Nat

def binaryRelationColumns (parameters : MarkingParameters) (points : List Int) : List RelationColumn :=
  collectRelationColumns points fun x =>
    evaluateBinaryMark x parameters.1 parameters.2.1 parameters.2.2.1 parameters.2.2.2

theorem mem_collectRelationColumns {points : List Int} {visit : Int → Option PairedRows}
    {x : Int} {left right : List IncidenceKey} :
    (x, left, right) ∈ collectRelationColumns points visit ↔
      x ∈ points ∧ ∃ rows, visit x = some rows ∧
        incidenceSupport x rows.1 = left ∧ incidenceSupport x rows.2 = right := by
  rw [collectRelationColumns, List.mem_filterMap]
  constructor
  · rintro ⟨y, hy, hc⟩
    cases hv : visit y with
    | none => simp [relationColumn, hv] at hc
    | some rows =>
      have he : y = x ∧ incidenceSupport y rows.1 = left ∧ incidenceSupport y rows.2 = right := by
        simpa [relationColumn, hv] using hc
      obtain ⟨rfl, hl, hr⟩ := he
      exact ⟨hy, rows, hv, hl, hr⟩
  · rintro ⟨hx, rows, hv, hl, hr⟩
    refine ⟨x, hx, ?_⟩
    simp [relationColumn, hv, hl, hr]

theorem collectRelationColumns_length (points : List Int) (visit : Int → Option PairedRows) :
    (collectRelationColumns points visit).length ≤ points.length :=
  List.length_filterMap_le _ _

/-- Materialize a column in the solver's row order. Row labels are local to
their field, including when both fields have a root at the same prime. -/
def incidenceEntry (support : List IncidenceKey) (key : IncidenceKey) : Bool :=
  support.any fun member => decide (member = key)

theorem incidenceEntry_eq_true {support : List IncidenceKey} {key : IncidenceKey} :
    incidenceEntry support key = true ↔ key ∈ support := by
  simp [incidenceEntry, List.any_eq_true]

def finiteIncidenceColumns (leftRows rightRows : List IncidenceKey) (columns : List RelationColumn) :
    List (List Bool) :=
  columns.map fun c => leftRows.map (incidenceEntry c.2.1) ++ rightRows.map (incidenceEntry c.2.2)

theorem finiteIncidenceColumns_width (leftRows rightRows : List IncidenceKey) (columns : List RelationColumn)
    {c : List Bool} (hc : c ∈ finiteIncidenceColumns leftRows rightRows columns) :
    c.length = leftRows.length + rightRows.length := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
  simp

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

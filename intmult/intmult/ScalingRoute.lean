/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ScalingRuns

/-! Canonical route for loading modular scaling runs from source order. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

variable {A : Type*}

private def runBoundary (M a q : ℕ) : ℕ := runStart M a (min q a)

private noncomputable def runPositions {M a : ℕ} (cop : M.Coprime a) (q : ℕ) : List ℕ :=
  if present : q < a then List.range' (runStart M a q) (runLength M a (runRow cop ⟨q, present⟩).val)
  else []

private theorem runBoundary_eq {M a : ℕ} (cop : M.Coprime a) (q : ℕ) :
    runBoundary M a q + (runPositions cop q).length = runBoundary M a (q + 1) := by
  by_cases present : q < a
  · have next : q + 1 ≤ a := present
    rw [runBoundary, runBoundary, Nat.min_eq_left present.le, Nat.min_eq_left next, runPositions,
      dite_eq_left present, List.length_range']
    exact runStart_add_length cop ⟨q, present⟩
  · have beyond : a ≤ q := by omega
    simp [runBoundary, Nat.min_eq_right beyond, Nat.min_eq_right (beyond.trans (Nat.le_succ q)),
      runPositions, present]

private theorem runPositions_range {M a : ℕ} (cop : M.Coprime a) (q : ℕ) :
    runPositions cop q = List.range' (runBoundary M a q) (runPositions cop q).length := by
  by_cases present : q < a
  · simp [runPositions, present, runBoundary, Nat.min_eq_left present.le]
  · simp [runPositions, present]

private theorem flattenRunPositions {M a : ℕ} (cop : M.Coprime a) (q count : ℕ) :
    (List.range' q count |>.map (runPositions cop)).flatten =
      List.range' (runBoundary M a q) (runBoundary M a (q + count) - runBoundary M a q) ∧
    runBoundary M a q ≤ runBoundary M a (q + count) := by
  induction count generalizing q with
  | zero => simp
  | succ count ih =>
    obtain ⟨tail, monotone⟩ := ih (q + 1)
    let len := (runPositions cop q).length
    have next : runBoundary M a q + len = runBoundary M a (q + 1) := runBoundary_eq cop q
    have index : q + 1 + count = q + (count + 1) := by omega
    rw [index] at tail monotone
    refine ⟨?_, by omega⟩
    rw [List.range'_succ, List.map_cons, List.flatten_cons, tail, ← next]
    conv_lhs => arg 1; rw [runPositions_range cop q]
    change List.range' (runBoundary M a q) len ++ List.range' (runBoundary M a q + len) _ = _
    rw [List.range'_append_1]
    congr 1
    omega

private theorem allRunPositions {M a R : ℕ} (positive : 0 < a) (fits : a ≤ R)
    (cop : M.Coprime a) : (List.range R |>.map (runPositions cop)).flatten = List.range M := by
  simpa only [List.range_eq_range', runBoundary, Nat.zero_add, Nat.zero_min, runStart_zero,
    Nat.min_eq_right fits, runStart_last M a positive, Nat.sub_zero] using (flattenRunPositions cop 0 R).1

private noncomputable def orderedRow {M a R : ℕ} (fits : a ≤ R) (cop : M.Coprime a) (q : Fin R) : Fin R :=
  if present : q.val < a then ⟨(runRow cop ⟨q.val, present⟩).val, ((runRow cop ⟨q.val, present⟩).isLt).trans_le fits⟩
  else q

private theorem orderedRow_injective {M a R : ℕ} (fits : a ≤ R) (cop : M.Coprime a) :
    Function.Injective (orderedRow fits cop) := by
  intro i j eq
  by_cases left : i.val < a <;> by_cases right : j.val < a
  · rw [orderedRow, orderedRow, dite_eq_left left, dite_eq_left right] at eq
    have addresses : runRow cop ⟨i.val, left⟩ = runRow cop ⟨j.val, right⟩ :=
      Fin.ext (congrArg (fun r : Fin R => r.val) eq)
    exact Fin.ext (congrArg (fun r : Fin a => r.val) ((runRow cop).injective addresses))
  · rw [orderedRow, orderedRow, dite_eq_left left, dite_eq_right right] at eq
    exact False.elim (right (congrArg Fin.val eq ▸ (runRow cop ⟨i.val, left⟩).isLt))
  · rw [orderedRow, orderedRow, dite_eq_right left, dite_eq_left right] at eq
    exact False.elim (left (congrArg Fin.val eq.symm ▸ (runRow cop ⟨j.val, right⟩).isLt))
  · simpa only [orderedRow, dite_eq_right left, dite_eq_right right] using eq

/-- Extend the run-to-residue permutation by fixing any extra padding rows. -/
noncomputable def scalingRunOrder {M a R : ℕ} (fits : a ≤ R) (cop : M.Coprime a) :
    Equiv.Perm (Fin R) :=
  Equiv.ofBijective (orderedRow fits cop)
    ⟨orderedRow_injective fits cop, Finite.surjective_of_injective (orderedRow_injective fits cop)⟩

theorem scalingRunOrder_val {M a R : ℕ} (fits : a ≤ R) (cop : M.Coprime a) (q : Fin R) :
    (scalingRunOrder fits cop q).val = if q.val < a then runResidue M a q.val else q.val := by
  change (orderedRow fits cop q).val = _
  by_cases present : q.val < a <;> simp [orderedRow, present, runRow_val]

private def recordsInOrder {M : ℕ} (records : Fin M → A) : List A :=
  (List.finRange M).map records

private def recordAt {M : ℕ} (records : Fin M → A) (dummy : A) (k : ℕ) : A :=
  if present : k < M then records ⟨k, present⟩ else dummy

private theorem map_recordAt {M : ℕ} (records : Fin M → A) (dummy : A) :
    (List.range M).map (recordAt records dummy) = recordsInOrder records := by
  apply List.ext_getElem
  · simp [recordsInOrder]
  · intro i hi _
    have valid : i < M := by simpa only [List.length_map, List.length_range] using hi
    simp [recordsInOrder, recordAt, valid]

private noncomputable def routeSpec {M a h : ℕ} (fits : a ≤ 2 ^ h) (cop : M.Coprime a)
    (records : Fin M → A) (dummy : A) (q : Fin (2 ^ h)) : List Bool × List A × List A :=
  let raw := (runPositions cop q.val).map (recordAt records dummy)
  (reversedRowTag h (orderedRow fits cop q).val, raw, List.replicate (M / a + 1 - raw.length) dummy)

private theorem routeSpec_raw {M a h : ℕ} (positive : 0 < a) (fits : a ≤ 2 ^ h) (cop : M.Coprime a)
    (records : Fin M → A) (dummy : A) :
    ((List.ofFn (routeSpec fits cop records dummy)).map (fun run => run.2.1)).flatten =
      recordsInOrder records := by
  have val : (List.finRange (2 ^ h)).map Fin.val = List.range (2 ^ h) := by simp
  simp only [List.ofFn_eq_map, List.map_map, Function.comp_def, routeSpec]
  have eq :
      List.map (fun i : Fin (2 ^ h) => List.map (recordAt records dummy) (runPositions cop i.val))
        (List.finRange (2 ^ h)) =
      (List.map (runPositions cop) (List.range (2 ^ h))).map (List.map (recordAt records dummy)) := by
    rw [← val]
    simp only [List.map_map, Function.comp_def]
  rw [eq, ← List.map_flatten, allRunPositions positive fits cop, map_recordAt]

private theorem runPositions_le {M a : ℕ} (cop : M.Coprime a) (q : ℕ) :
    (runPositions cop q).length ≤ M / a + 1 := by
  by_cases present : q < a
  · rw [runPositions, dite_eq_left present, List.length_range']
    exact runLength_le _ _ _
  · simp [runPositions, present]

private theorem routeSpec_row {M a h : ℕ} (positive : 0 < a) (fits : a ≤ 2 ^ h) (cop : M.Coprime a)
    (records : Fin M → A) (dummy : A) (q : Fin (2 ^ h)) :
    let run := routeSpec fits cop records dummy q
    run.2.1.map (fun a => (true, a)) ++ run.2.2.map (fun a => (false, a)) =
      paddedScaleRows M a h (records ∘ (scaledAddressEquiv cop).symm) dummy (orderedRow fits cop q) := by
  let encoded := routeSpec fits cop records dummy q
  let raw := encoded.2.1
  let row := orderedRow fits cop q
  let dest := records ∘ (scaledAddressEquiv cop).symm
  let len := (runPositions cop q.val).length
  let width := M / a + 1
  have rawLength : raw.length = len := List.length_map _
  have short : len ≤ width := runPositions_le cop q.val
  have tail : encoded.2.2 = List.replicate (width - len) dummy := by
    change List.replicate (width - raw.length) dummy = _
    rw [rawLength]
  change raw.map (fun x => (true, x)) ++ encoded.2.2.map (fun x => (false, x)) =
    paddedScaleRows M a h dest dummy row
  rw [tail]
  apply List.ext_getElem?
  intro i
  by_cases within : i < width
  · let col : Fin width := ⟨i, within⟩
    by_cases live : i < len
    · have present : q.val < a := by
        by_contra out
        have : len = 0 := by simp [len, runPositions, out]
        omega
      let index : Fin a := ⟨q.val, present⟩
      let residue := runRow cop index
      have rowEq : row = ⟨residue.val, residue.isLt.trans_le fits⟩ := by
        simp only [row, orderedRow, dite_eq_left present, index, residue]
      have count : len = runLength M a residue.val := by simp [len, runPositions, present, index, residue]
      have inCell : a * i + residue.val < M :=
        (runLength_live positive residue.isLt).mp (count ▸ live)
      let cell : ScalingCell M a := ⟨(residue, i), inCell⟩
      have posEq : (scalingCellSource cop cell).val = runStart M a q.val + i := by
        change runStart M a ((runRow cop).symm residue).val + i = _
        rw [show (runRow cop).symm residue = index from (runRow cop).symm_apply_apply index]
      have occupied : raw[i]? = some (records (scalingCellSource cop cell)) := by
        change ((runPositions cop q.val).map (recordAt records dummy))[i]? = _
        rw [runPositions, dite_eq_left present, List.getElem?_map]
        have idx : i < runLength M a residue.val := count ▸ live
        rw [List.getElem?_range' idx, Nat.one_mul, Option.map_some]
        rw [← posEq, recordAt, dite_eq_left (scalingCellSource cop cell).isLt]
      rw [List.getElem?_append_left (by simpa only [List.length_map, rawLength] using live),
        List.getElem?_map, occupied, rowEq]
      exact (paddedScaleRows_source positive fits cop records dummy residue col inCell).symm
    · have dead : ¬ (row.val < a ∧ a * i + row.val < M) := by
        intro keep
        by_cases present : q.val < a
        · let residue := runRow cop ⟨q.val, present⟩
          have addr : row.val = residue.val := by simp [row, orderedRow, present, residue]
          have count : len = runLength M a residue.val := by simp [len, runPositions, present, residue]
          apply live
          rw [count]
          apply (runLength_live positive residue.isLt).mpr
          simpa only [addr] using keep.2
        · have addr : row = q := by simp [row, orderedRow, present]
          exact present (addr ▸ keep.1)
      rw [paddedScaleRows_dummy dest dummy row col dead,
        List.getElem?_append_right (by simpa only [List.length_map, rawLength] using Nat.le_of_not_gt live)]
      simp only [List.length_map, rawLength, List.map_replicate]
      rw [List.getElem?_replicate]
      have index : i - len < width - len := by omega
      simp [index]
  · have total : (raw.map (fun x => (true, x)) ++
        (List.replicate (width - len) dummy).map (fun x => (false, x))).length = width := by
      simp only [List.length_append, List.length_map, List.length_replicate, rawLength]
      omega
    rw [List.getElem?_eq_none (by simpa only [total] using Nat.le_of_not_gt within),
      List.getElem?_eq_none (by simpa only [paddedScaleRows_length] using Nat.le_of_not_gt within)]

private theorem readLiveAppendDummy (live dummy : List A) :
    Ribbon.read true (live.map (fun x => (true, x)) ++ dummy.map (fun x => (false, x))) = live := by
  induction live with
  | nil =>
    induction dummy with
    | nil => rfl
    | cons x xs ih =>
      simp [Ribbon.read, Ribbon.keep] at ih ⊢
  | cons x xs ih =>
    simpa [Ribbon.read, Ribbon.keep] using congrArg (List.cons x) ih

/-- Once the padded rows are in original run order, dropping dummy cells
and concatenating the rows recovers all source records. -/
theorem readScalingRuns {M a h : ℕ} (positive : 0 < a) (fits : a ≤ 2 ^ h) (cop : M.Coprime a)
    (dest : Fin M → A) (dummy : A) :
    ((List.ofFn (paddedScaleRows M a h dest dummy ∘ scalingRunOrder fits cop)).map
      (Ribbon.read true)).flatten = (List.finRange M).map (dest ∘ scaledAddressEquiv cop) := by
  let source := dest ∘ scaledAddressEquiv cop
  have back : source ∘ (scaledAddressEquiv cop).symm = dest := by
    funext x
    simp [source]
  have live (q : Fin (2 ^ h)) :
      Ribbon.read true (paddedScaleRows M a h dest dummy (scalingRunOrder fits cop q)) =
        (routeSpec fits cop source dummy q).2.1 := by
    have eq := routeSpec_row positive fits cop source dummy q
    rw [back] at eq
    change _ = paddedScaleRows M a h dest dummy (scalingRunOrder fits cop q) at eq
    rw [← eq, readLiveAppendDummy]
  simp only [List.map_ofFn]
  simpa only [List.map_ofFn, Function.comp_def, live, recordsInOrder, source] using
    routeSpec_raw positive fits cop source dummy

/-- The route can be computed from the three numerical parameters and the dummy.
No records from the source are needed to compute the tags or cut lengths. -/
def scalingRoute (M a h : ℕ) (dummy : A) : List (ScalingRun A) :=
  (List.range (2 ^ h)).map fun q =>
    let row := if q < a then runResidue M a q else q
    let count := if q < a then runLength M a row else 0
    (reversedRowTag h row, tally count, List.replicate (M / a + 1 - count) dummy)

private theorem replicate_size [Codec A] (dummy : A) (n : ℕ) :
    size (List.replicate n dummy) = n * (size dummy + 1) + 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega

private theorem boolList_size (l : List Bool) : size l = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [ih]; omega

private theorem list_size_of_bound [Codec A] (l : List A) (w : ℕ) (bound : ∀ x ∈ l, size x ≤ w) :
    size l ≤ l.length * (w + 1) + 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have first := bound x (by simp)
    have rest := ih (fun y hy => bound y (by simp [hy]))
    simp only [size_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The route pays for its tags and at most one row-width budget of
marks and padding for every row. -/
theorem scalingRoute_size [Codec A] (M a h : ℕ) (dummy : A) :
    size (scalingRoute M a h dummy) ≤
      2 ^ h * (2 * h + 6 + (M / a + 1) * (size dummy + 3)) + 1 := by
  let width := M / a + 1
  let rowSize := 2 * h + 5 + width * (size dummy + 3)
  have entry (r : ScalingRun A) (hr : r ∈ scalingRoute M a h dummy) : size r ≤ rowSize := by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
    let row := if q < a then runResidue M a q else q
    let count := if q < a then runLength M a row else 0
    have countBound : count ≤ width := by
      dsimp only [count]
      split
      · exact runLength_le _ _ _
      · exact Nat.zero_le _
    change size (reversedRowTag h row, tally count, List.replicate (width - count) dummy) ≤ _
    simp only [rowSize, size_prod, boolList_size, reversedRowTag_length, size_tally, tally_length,
      replicate_size]
    have pad := Nat.mul_le_mul_right (size dummy + 1) (Nat.sub_le width count)
    rw [show size dummy + 3 = (size dummy + 1) + 2 by omega]
    simp only [Nat.mul_add, Nat.mul_one] at pad ⊢
    omega
  have total := list_size_of_bound _ rowSize entry
  have rowSizeEq : rowSize + 1 = 2 * h + 6 + (M / a + 1) * (size dummy + 3) := by
    dsimp only [rowSize, width]
    omega
  rw [rowSizeEq] at total
  simpa only [scalingRoute, List.length_map, List.length_range] using total

private theorem scalingRoute_eq {M a h : ℕ} (fits : a ≤ 2 ^ h) (cop : M.Coprime a)
    (records : Fin M → A) (dummy : A) :
    scalingRoute M a h dummy =
      (List.ofFn (routeSpec fits cop records dummy)).map (fun run => (run.1, tally run.2.1.length, run.2.2)) := by
  have val : (List.finRange (2 ^ h)).map Fin.val = List.range (2 ^ h) := by simp
  rw [scalingRoute, ← val, List.ofFn_eq_map]
  simp only [List.map_map]
  congr 1
  funext q
  by_cases present : q.val < a
  · simp [routeSpec, orderedRow, runPositions, present, runRow_val]
  · simp [routeSpec, orderedRow, runPositions, present]

/-- Exact canonical routing data for records initially stored in source order. -/
private noncomputable def canonicalScalingInput {M a h : ℕ} (positive : 0 < a) (fits : a ≤ 2 ^ h)
    (cop : M.Coprime a) (records : Fin M → A) (dummy : A) : RoutedScalingInput A where
  modulus := M
  multiplier := a
  height := h
  positive := positive
  fits := fits
  coprime := cop
  records := records
  dummy := dummy
  plan := scalingRoute M a h dummy
  layout := by
    let runs := List.ofFn (routeSpec fits cop records dummy)
    let rows := paddedScaleRows M a h (records ∘ (scaledAddressEquiv cop).symm) dummy
    let order := scalingRunOrder fits cop
    rw [scalingRoute_eq fits cop records dummy]
    change List.Perm (prepareScalingRuns
      (runs.map (fun r => (r.1, tally r.2.1.length, r.2.2)), recordsInOrder records)) (tagRows h rows)
    rw [← routeSpec_raw positive fits cop records dummy, prepareScalingRuns_prescribed]
    have eq : runs.map (fun r => (r.1, r.2.1.map (fun x => (true, x)) ++ r.2.2.map (fun x => (false, x)))) =
        List.ofFn ((fun r : Fin (2 ^ h) => (reversedRowTag h r.val, rows r)) ∘ order) := by
      simp only [runs, List.map_ofFn]
      congr 1
      funext q
      exact congrArg (Prod.mk (reversedRowTag h (orderedRow fits cop q).val))
        (routeSpec_row positive fits cop records dummy q)
    rw [eq]
    exact Equiv.Perm.ofFn_comp_perm order _

structure ScalingSource (A : Type*) where
  modulus : ℕ
  multiplier : ℕ
  height : ℕ
  positive : 0 < multiplier
  fits : multiplier ≤ 2 ^ height
  coprime : modulus.Coprime multiplier
  records : Fin modulus → A
  dummy : A

def ScalingSource.encoded (p : ScalingSource A) : Tally × List (ScalingRun A) × List A :=
  (tally p.height, scalingRoute p.modulus p.multiplier p.height p.dummy, recordsInOrder p.records)

/-- The scaling command is correct for the numerical route on every coprime
multiplier that fits the specified height. -/
theorem canonicalScaling_bounded [Codec A] :
    BoundedTask
      (fun p : ScalingSource A => (p.height + 1) * (size p.encoded + 1))
      (fun p => size p.encoded) (fun p => send p.encoded)
      (fun p => send ((List.finRange p.modulus).map (p.records ∘ (scaledAddressEquiv p.coprime).symm))) :=
  routedScaling_bounded.on (fun p : ScalingSource A =>
    canonicalScalingInput p.positive p.fits p.coprime p.records p.dummy)

#print axioms canonicalScaling_bounded
#print axioms scalingRoute_size
#print axioms readScalingRuns

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
